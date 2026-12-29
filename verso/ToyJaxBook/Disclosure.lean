import Lean
import VersoManual
import ToyJaxBook.Diagrams

open Lean
open Verso Doc Elab Genre.Manual
open Verso.ArgParse

namespace Verso.Genre.Manual

structure SummaryConfig where
  summary : StrLit

instance : FromArgs SummaryConfig DocElabM where
  fromArgs := SummaryConfig.mk <$> .positional `summary .strLit

private def splitHtmlCells (s : String) : Array String :=
  (s.splitOn " :: ").toArray.map (fun part => part.trimAscii.toString)

private def stripOuterP (htmlStr : String) : String :=
  let t := htmlStr.trimAscii.toString
  if t.startsWith "<p>" && t.endsWith "</p>" then
    ((t.drop 3).dropEnd 4).toString
  else
    t

private def hasHangulHtml (s : String) : Bool :=
  s.any fun c => decide (0xAC00 ≤ c.toNat ∧ c.toNat ≤ 0xD7A3)

private def circledBadge (n : Nat) : String :=
  let badges := #["①", "②", "③", "④", "⑤", "⑥", "⑦", "⑧", "⑨", "⑩"]
  if n < badges.size then badges[n]! else s!"({n + 1})"

/- Collapsible `<details>` block with a literal summary string. -/
block_extension Block.disclosure (summary : String) where
  data := summary
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id data blocks => open Verso.Output.Html in do
    let .str summary := data
      | Verso.reportError s!"Expected disclosure summary string, got {data.compress}"
        return .empty
    let body ← blocks.mapM goB
    pure html%{
      <details class="reading-detail">
        <summary>{summary}</summary>
        {body}
      </details>
    }

@[directive]
meta def disclosure : DirectiveExpanderOf SummaryConfig
  | {summary}, blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.disclosure $(quote summary.getString)) #[$[$args],*])

/- Collapsible board-synthesis exercise block (`::::proofExercise "..."`). -/
block_extension Block.proofExercise (summary : String) where
  data := summary
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id data blocks => open Verso.Output.Html in do
    let .str summary := data
      | Verso.reportError s!"Expected proofExercise summary string, got {data.compress}"
        return .empty
    if h : 0 < blocks.size then
      let prompt ← goB blocks[0]
      let rest ← (blocks.extract 1 blocks.size).mapM goB
      let answerLabel :=
        if hasHangulHtml (Html.render prompt) then
          "풀이 및 해설 보기"
        else
          "Show worked solution"
      pure html%{
        <div class="proof-exercise" role="region" aria-label={summary}>
          <div class="proof-exercise-title">{summary}</div>
          <div class="proof-exercise-prompt">{prompt}</div>
          <details class="reading-detail proof-exercise-solution">
            <summary>{answerLabel}</summary>
            {rest}
          </details>
        </div>
      }
    else
      pure .empty

@[directive]
meta def proofExercise : DirectiveExpanderOf SummaryConfig
  | {summary}, blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.proofExercise $(quote summary.getString)) #[$[$args],*])

/- Chapter opening box: what the chapter builds, prerequisites or prior limit, and what follows. -/
block_extension Block.chapterGuide where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id _data blocks => open Verso.Output.Html in do
    let body ← blocks.mapM goB
    pure html%{
      <aside class="chapter-guide">
        {body}
      </aside>
    }

@[directive]
meta def chapterGuide : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.chapterGuide #[$[$args],*])

/- Key-terms 4-column summary card placed below `:::chapterGuide`. -/
block_extension Block.keyTerms where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id _data blocks => open Verso.Output.Html in do
    let rendered ← blocks.mapM goB
    let mut allLines : Array String := #[]
    for blk in rendered do
      let raw := stripOuterP (Html.render blk)
      for line in raw.splitOn "\n" do
        let trimmed := line.trimAscii.toString
        if !trimmed.isEmpty then
          allLines := allLines.push trimmed
    let mut headerCells : Array String := #["Term", "Symbol", "Meaning", "First use"]
    let mut rowsHtml : String := ""
    for idx in [:allLines.size] do
      let cells := splitHtmlCells allLines[idx]!
      if idx == 0 && cells.size >= 3 then
        headerCells := cells
      else if cells.size >= 2 then
        let mut tr := "<tr>"
        for cIdx in [:headerCells.size] do
          let cellVal := if cIdx < cells.size then cells[cIdx]! else ""
          let cls := if cIdx == 0 then " class=\"kt-term\"" else if cIdx == 1 then " class=\"kt-sym\"" else ""
          tr := tr ++ s!"<td{cls}>{cellVal}</td>"
        tr := tr ++ "</tr>"
        rowsHtml := rowsHtml ++ tr
    let mut ths := ""
    for h in headerCells do
      ths := ths ++ s!"<th scope=\"col\">{h}</th>"
    let isKo := hasHangulHtml (headerCells[0]!)
    let label := if isKo then "새 용어와 기호" else "New terms &amp; notation"
    let linkLabel := if isKo then "전체 용어집" else "Full glossary"
    let linkHref := if isKo then "ko/glossary/index.html" else "glossary/index.html"
    pure (Html.raw s!"<aside class=\"key-terms key-terms-card\" aria-label=\"{label}\"><div class=\"key-terms-head key-terms-header\"><span class=\"key-terms-title\">{label}</span><a class=\"key-terms-glossary-link\" href=\"{linkHref}\">{linkLabel}</a></div><div class=\"table-scroll key-terms-scroll\"><table class=\"key-terms-table\"><thead><tr>{ths}</tr></thead><tbody>{rowsHtml}</tbody></table></div></aside>")

@[directive]
meta def keyTerms : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.keyTerms #[$[$args],*])

/- Annotated equation or inference judgment with numbered callout lines. -/
block_extension Block.annotatedFormula where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id _data blocks => open Verso.Output.Html in do
    if h : 0 < blocks.size then
      let formulaHtml ← goB blocks[0]
      let notes := blocks.extract 1 blocks.size
      let mut itemsHtml := ""
      for i in [:notes.size] do
        let item ← goB notes[i]!
        let raw := stripOuterP (Html.render item)
        let badge := circledBadge i
        itemsHtml := itemsHtml ++ s!"<li class=\"annotated-formula-item\"><span class=\"af-badge\" aria-hidden=\"true\">{badge}</span><div class=\"af-body\">{raw}</div></li>"
      let eqRaw := stripOuterP (Html.render formulaHtml)
      pure (Html.raw s!"<div class=\"annotated-formula\" role=\"group\"><div class=\"af-math annotated-formula-eq\">{eqRaw}</div><ol class=\"af-callouts annotated-formula-notes\">{itemsHtml}</ol></div>")
    else
      pure .empty

@[directive]
meta def annotatedFormula : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.annotatedFormula #[$[$args],*])

/- Pure-Lean accessible SVG figure referenced by diagram ID, with body blocks as `<figcaption>`. -/
block_extension Block.figureDiagram (diagramId : String) where
  data := diagramId
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml := some fun _goI goB _id data blocks => open Verso.Output.Html in do
    let .str diagramId := data
      | Verso.reportError s!"Expected figureDiagram ID string, got {data.compress}"
        return .empty
    let captionBlocks ← blocks.mapM goB
    let captionHtml := Html.seq captionBlocks
    let captionRaw := stripOuterP (Html.render captionHtml)
    let ko := hasHangulHtml captionRaw
    match ToyJaxBook.Diagrams.renderDiagram diagramId ko with
    | some svgRaw =>
      pure (Html.raw
        s!"<figure class=\"book-diagram\" id=\"fig-{diagramId}\"><div class=\"book-diagram-canvas\">{svgRaw}</div><figcaption class=\"book-diagram-caption\">{captionRaw}</figcaption></figure>")
    | none =>
      Verso.reportError s!"Unknown diagram id '{diagramId}'"
      pure .empty

@[directive]
meta def figureDiagram : DirectiveExpanderOf SummaryConfig
  | {summary}, blocks => do
    let diagramId := summary.getString
    match ToyJaxBook.Diagrams.renderDiagram diagramId with
    | some _ => pure ()
    | none => Lean.throwErrorAt summary s!"Unknown diagram id '{diagramId}'. Known ids: {ToyJaxBook.Diagrams.allDiagramIds}"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other (Block.figureDiagram $(quote diagramId)) #[$[$args],*])

end Verso.Genre.Manual
