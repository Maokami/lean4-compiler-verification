import VersoManual

set_option linter.deprecated.syntax false

open Verso Doc Elab Genre.Manual

namespace Verso.Genre.Manual

/- The first paragraph names the disclosure; the remaining blocks are its contents. -/
block_extension Block.disclosure where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun inlineHtml blockHtml _ _ blocks => do
      let some (Lean.Doc.Block.para title) := blocks[0]? | pure .empty
      pure {{<details class="reading-detail"><summary>{{← title.mapM inlineHtml}}</summary>{{← (blocks.extract 1 blocks.size).mapM blockHtml}}</details>}}

@[directive]
meta def disclosure : DirectiveExpanderOf Unit
  | (), blocks => do
    unless blocks.size >= 2 do
      Lean.throwError "Expected a title paragraph followed by disclosure content"
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.disclosure #[$[$args],*])

block_extension Block.proofExercise where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<div id="board-exercise">{{← blocks.mapM render}}</div>}}

@[directive]
meta def proofExercise : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.proofExercise #[$[$args],*])

block_extension Block.chapterGuide where
  traverse _ _ _ := pure none
  toTeX := some fun _ render _ _ blocks => blocks.mapM render
  toHtml :=
    open Verso.Output.Html in
    some fun _ render _ _ blocks => do
      pure {{<aside class="chapter-guide">{{← blocks.mapM render}}</aside>}}

@[directive]
meta def chapterGuide : DirectiveExpanderOf Unit
  | (), blocks => do
    let args ← blocks.mapM elabBlock
    ``(Verso.Doc.Block.other Block.chapterGuide #[$[$args],*])

end Verso.Genre.Manual
