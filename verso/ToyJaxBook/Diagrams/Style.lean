namespace ToyJaxBook.Diagrams

/-- Escape XML character data and attribute values. -/
def xmlEscape (s : String) : String :=
  s.foldl (init := "") fun acc c =>
    match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '"' => acc ++ "&quot;"
    | _   => acc.push c

/-- Select English or Korean copy from the edition flag. -/
def pickLang (ko : Bool) (en kr : String) : String :=
  if ko then kr else en

/-- Semantic color ramp tokens backed by CSS custom properties for light, 3-mode dark, print, and forced-colors. -/
inductive Ramp where
  | slate
  | blue
  | teal
  | amber
  | coral
  deriving Repr, BEq

def Ramp.cls : Ramp → String
  | .slate => "dv2-slate"
  | .blue  => "dv2-blue"
  | .teal  => "dv2-teal"
  | .amber => "dv2-amber"
  | .coral => "dv2-coral"

/-- Embedded stylesheet for every v2 SVG figure:
    - single 680-unit coordinate system so text renders near 1:1 on the 52–55rem textbook column
    - bundled PretendardVariable + JuliaMono @font-face rules for deterministic glyph metrics & math symbols
    - semantic light, 3-mode OS-independent dark (`html[data-textbook-dark]`), print, and forced-colors tokens -/
def svgThemeCss : String :=
  String.intercalate "\n" [
    "<style>",
    "@font-face{font-family:'Pretendard';src:url('static/fonts/PretendardVariable.woff2') format('woff2');font-weight:400 700;font-display:swap}",
    "@font-face{font-family:'JuliaMono';src:url('static/fonts/JuliaMono-Regular.woff2') format('woff2');font-weight:400;font-display:swap}",
    "@font-face{font-family:'JuliaMono';src:url('static/fonts/JuliaMono-Bold.woff2') format('woff2');font-weight:600 700;font-display:swap}",
    "svg.dv2{",
    "  --dv2-bg:#fbfcfe;--dv2-surface:#ffffff;--dv2-grid:#e6ecf5;",
    "  --dv2-ink:#0f172a;--dv2-muted:#475569;--dv2-edge:#475569;--dv2-accent:#1d4ed8;",
    "  --dv2-slate-fill:#f1f5f9;--dv2-slate-stroke:#64748b;--dv2-slate-title:#0f172a;--dv2-slate-sub:#334155;",
    "  --dv2-blue-fill:#eff6ff;--dv2-blue-stroke:#2563eb;--dv2-blue-title:#1e3a8a;--dv2-blue-sub:#1d4ed8;",
    "  --dv2-teal-fill:#ecfdf5;--dv2-teal-stroke:#0d9488;--dv2-teal-title:#134e4a;--dv2-teal-sub:#0f766e;",
    "  --dv2-amber-fill:#fffbeb;--dv2-amber-stroke:#d97706;--dv2-amber-title:#78350f;--dv2-amber-sub:#b45309;",
    "  --dv2-coral-fill:#fff1f2;--dv2-coral-stroke:#e11d48;--dv2-coral-title:#881337;--dv2-coral-sub:#be123c;",
    "  font-family:'Pretendard',-apple-system,BlinkMacSystemFont,'Segoe UI','Noto Sans KR',sans-serif;",
    "  font-kerning:normal;",
    "}",
    "@media screen and (forced-colors: none){",
    "  html[data-textbook-dark] svg.dv2{",
    "    --dv2-bg:#0f172a;--dv2-surface:#131c31;--dv2-grid:#1e293b;",
    "    --dv2-ink:#f1f5f9;--dv2-muted:#94a3b8;--dv2-edge:#94a3b8;--dv2-accent:#60a5fa;",
    "    --dv2-slate-fill:#1e293b;--dv2-slate-stroke:#94a3b8;--dv2-slate-title:#f1f5f9;--dv2-slate-sub:#cbd5e1;",
    "    --dv2-blue-fill:#172554;--dv2-blue-stroke:#60a5fa;--dv2-blue-title:#dbeafe;--dv2-blue-sub:#93c5fd;",
    "    --dv2-teal-fill:#042f2e;--dv2-teal-stroke:#2dd4bf;--dv2-teal-title:#ccfbf1;--dv2-teal-sub:#5eead4;",
    "    --dv2-amber-fill:#451a03;--dv2-amber-stroke:#fbbf24;--dv2-amber-title:#fef3c7;--dv2-amber-sub:#fcd34d;",
    "    --dv2-coral-fill:#4c0519;--dv2-coral-stroke:#fb7185;--dv2-coral-title:#ffe4e6;--dv2-coral-sub:#fda4af;",
    "  }",
    "}",
    "@media print{",
    "  svg.dv2{",
    "    --dv2-bg:#ffffff;--dv2-surface:#ffffff;--dv2-grid:#cbd5e1;",
    "    --dv2-ink:#000000;--dv2-muted:#334155;--dv2-edge:#1e293b;",
    "  }",
    "}",
    "@media (forced-colors: active){",
    "  svg.dv2 rect,svg.dv2 path,svg.dv2 line,svg.dv2 circle{forced-color-adjust:auto}",
    "}",
    ".dv2-canvas{fill:var(--dv2-bg);stroke:var(--dv2-grid);stroke-width:1}",
    ".dv2-group{fill:var(--dv2-surface);stroke:var(--dv2-grid);stroke-width:1.2;stroke-dasharray:5 4}",
    ".dv2-h{font-size:13.5px;font-weight:650;fill:var(--dv2-ink)}",
    ".dv2-t{font-size:12.5px;font-weight:450;fill:var(--dv2-ink)}",
    ".dv2-sub{font-size:11.5px;font-weight:450;fill:var(--dv2-muted)}",
    ".dv2-cap{font-size:11px;font-weight:600;letter-spacing:0.04em;fill:var(--dv2-muted)}",
    ".dv2-code{font-family:'JuliaMono','JetBrains Mono','SFMono-Regular',Consolas,monospace;font-size:12px;font-weight:500;fill:var(--dv2-ink)}",
    ".dv2-code-sm{font-family:'JuliaMono','JetBrains Mono','SFMono-Regular',Consolas,monospace;font-size:11px;font-weight:500;fill:var(--dv2-ink)}",
    ".dv2-edge{stroke:var(--dv2-edge);stroke-width:1.65;fill:none;stroke-linecap:round;stroke-linejoin:round}",
    ".dv2-edge-accent{stroke:var(--dv2-accent);stroke-width:1.9;fill:none;stroke-linecap:round;stroke-linejoin:round}",
    ".dv2-edge-dash{stroke:var(--dv2-edge);stroke-width:1.45;stroke-dasharray:5 4;fill:none;stroke-linecap:round}",
    ".dv2-halo{font-size:11.5px;font-weight:550;fill:var(--dv2-ink);paint-order:stroke;stroke:var(--dv2-bg);stroke-width:4px;stroke-linejoin:round}",
    ".dv2-halo-code{font-family:'JuliaMono','JetBrains Mono',Consolas,monospace;font-size:11.5px;font-weight:600;fill:var(--dv2-ink);paint-order:stroke;stroke:var(--dv2-bg);stroke-width:4px;stroke-linejoin:round}",
    ".dv2-slate .dv2-box{fill:var(--dv2-slate-fill);stroke:var(--dv2-slate-stroke);stroke-width:1.35}",
    ".dv2-slate .dv2-title{fill:var(--dv2-slate-title)}",
    ".dv2-slate .dv2-detail{fill:var(--dv2-slate-sub)}",
    ".dv2-blue .dv2-box{fill:var(--dv2-blue-fill);stroke:var(--dv2-blue-stroke);stroke-width:1.45}",
    ".dv2-blue .dv2-title{fill:var(--dv2-blue-title)}",
    ".dv2-blue .dv2-detail{fill:var(--dv2-blue-sub)}",
    ".dv2-teal .dv2-box{fill:var(--dv2-teal-fill);stroke:var(--dv2-teal-stroke);stroke-width:1.45}",
    ".dv2-teal .dv2-title{fill:var(--dv2-teal-title)}",
    ".dv2-teal .dv2-detail{fill:var(--dv2-teal-sub)}",
    ".dv2-amber .dv2-box{fill:var(--dv2-amber-fill);stroke:var(--dv2-amber-stroke);stroke-width:1.45}",
    ".dv2-amber .dv2-title{fill:var(--dv2-amber-title)}",
    ".dv2-amber .dv2-detail{fill:var(--dv2-amber-sub)}",
    ".dv2-coral .dv2-box{fill:var(--dv2-coral-fill);stroke:var(--dv2-coral-stroke);stroke-width:1.5}",
    ".dv2-coral .dv2-title{fill:var(--dv2-coral-title)}",
    ".dv2-coral .dv2-detail{fill:var(--dv2-coral-sub)}",
    "</style>"
  ]

def svgDefs (uid : String) : String :=
  s!"<defs><marker id=\"dv2-arr-{uid}\" viewBox=\"0 0 10 10\" refX=\"8.5\" refY=\"5\" markerWidth=\"6.5\" markerHeight=\"6.5\" orient=\"auto-start-reverse\"><path d=\"M 1 1.5 L 8.5 5 L 1 8.5 z\" fill=\"context-stroke\"/></marker></defs>"

/-- Open a 680-unit accessible SVG figure with `<title>`, `<desc>`, theme variables, and subtle canvas frame. -/
def svgCanvas (uid : String) (height : Nat) (title desc body : String) : String :=
  let t := xmlEscape title
  let d := xmlEscape desc
  s!"<svg xmlns=\"http://www.w3.org/2000/svg\" class=\"dv2\" viewBox=\"0 0 680 {height}\" role=\"img\" aria-labelledby=\"title-{uid} desc-{uid}\"><title id=\"title-{uid}\">{t}</title><desc id=\"desc-{uid}\">{d}</desc>{svgThemeCss}{svgDefs uid}<rect class=\"dv2-canvas\" x=\"1\" y=\"1\" width=\"678\" height=\"{height - 2}\" rx=\"12\"/>{body}</svg>"

/-- Dashed container zone with an uppercase/bold corner caption. -/
def zoneBox (x y w h : Nat) (caption : String) : String :=
  s!"<g><rect class=\"dv2-group\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"10\"/><text class=\"dv2-cap\" x=\"{x + 14}\" y=\"{y + 20}\">{xmlEscape caption}</text></g>"

/-- Semantic node card with primary title and optional secondary detail line (centered). -/
def card (x y w h : Nat) (ramp : Ramp) (title : String) (detail : String := "")
    (codeTitle : Bool := false) (codeDetail : Bool := false) : String :=
  let cx := x + w / 2
  let tCls := if codeTitle then "dv2-code dv2-title" else "dv2-h dv2-title"
  let dCls := if codeDetail then "dv2-code-sm dv2-detail" else "dv2-sub dv2-detail"
  if detail.isEmpty then
    let ty := y + h / 2 + 5
    s!"<g class=\"{ramp.cls}\"><rect class=\"dv2-box\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"8\"/><text class=\"{tCls}\" x=\"{cx}\" y=\"{ty}\" text-anchor=\"middle\">{xmlEscape title}</text></g>"
  else
    let ty := y + h / 2 - 4
    let dy := y + h / 2 + 15
    s!"<g class=\"{ramp.cls}\"><rect class=\"dv2-box\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"8\"/><text class=\"{tCls}\" x=\"{cx}\" y=\"{ty}\" text-anchor=\"middle\">{xmlEscape title}</text><text class=\"{dCls}\" x=\"{cx}\" y=\"{dy}\" text-anchor=\"middle\">{xmlEscape detail}</text></g>"

/-- Multi-line semantic card with a left-aligned header and up to 4 body lines. -/
def listCard (x y w h : Nat) (ramp : Ramp) (heading : String) (lines : List (String × Bool)) : String :=
  let headY := y + 22
  let sepY := y + 32
  let rec go (idx : Nat) (rem : List (String × Bool)) (acc : String) : String :=
    match rem with
    | [] => acc
    | (txt, isCode) :: rest =>
      let ly := y + 50 + idx * 19
      let cls := if isCode then "dv2-code-sm" else "dv2-t"
      go (idx + 1) rest (acc ++ s!"<text class=\"{cls}\" x=\"{x + 14}\" y=\"{ly}\">{xmlEscape txt}</text>")
  let items := go 0 lines ""
  s!"<g class=\"{ramp.cls}\"><rect class=\"dv2-box\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"8\"/><text class=\"dv2-h dv2-title\" x=\"{x + 14}\" y=\"{headY}\">{xmlEscape heading}</text><line x1=\"{x + 10}\" y1=\"{sepY}\" x2=\"{x + w - 10}\" y2=\"{sepY}\" stroke=\"var(--dv2-grid)\" stroke-width=\"1\"/>{items}</g>"

/-- Compact pill badge. -/
def pill (x y w h : Nat) (ramp : Ramp) (label : String) (isCode : Bool := false) : String :=
  let cx := x + w / 2
  let cy := y + h / 2 + 4
  let cls := if isCode then "dv2-code-sm dv2-title" else "dv2-sub dv2-title"
  s!"<g class=\"{ramp.cls}\"><rect class=\"dv2-box\" x=\"{x}\" y=\"{y}\" width=\"{w}\" height=\"{h}\" rx=\"{h / 2}\"/><text class=\"{cls}\" x=\"{cx}\" y=\"{cy}\" text-anchor=\"middle\" font-weight=\"600\">{xmlEscape label}</text></g>"

/-- Straight arrow from `(x1, y1)` to `(x2, y2)` using the figure's marker. -/
def arrow (uid : String) (x1 y1 x2 y2 : Int) (accent : Bool := false) (dashed : Bool := false) : String :=
  let cls := if dashed then "dv2-edge-dash" else if accent then "dv2-edge-accent" else "dv2-edge"
  s!"<line class=\"{cls}\" x1=\"{x1}\" y1=\"{y1}\" x2=\"{x2}\" y2=\"{y2}\" marker-end=\"url(#dv2-arr-{uid})\"/>"

/-- Orthogonal or curved SVG path with arrow marker at the end. -/
def pathArrow (uid : String) (d : String) (accent : Bool := false) (dashed : Bool := false) : String :=
  let cls := if dashed then "dv2-edge-dash" else if accent then "dv2-edge-accent" else "dv2-edge"
  s!"<path class=\"{cls}\" d=\"{d}\" marker-end=\"url(#dv2-arr-{uid})\"/>"

/-- Haloed edge label that stays legible even when crossing gridlines or connectors. -/
def edgeLabel (x y : Int) (txt : String) (anchor : String := "middle") (isCode : Bool := false) : String :=
  let cls := if isCode then "dv2-halo-code" else "dv2-halo"
  s!"<text class=\"{cls}\" x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\">{xmlEscape txt}</text>"

/-- Plain text helper. -/
def label (x y : Int) (txt : String) (cls : String := "dv2-t") (anchor : String := "start") : String :=
  s!"<text class=\"{cls}\" x=\"{x}\" y=\"{y}\" text-anchor=\"{anchor}\">{xmlEscape txt}</text>"

/-- Inference rule fraction bar with rule name to the right. -/
def inferBar (x1 x2 y : Int) (ruleName : String) : String :=
  s!"<g><line x1=\"{x1}\" y1=\"{y}\" x2=\"{x2}\" y2=\"{y}\" stroke=\"var(--dv2-ink)\" stroke-width=\"1.45\"/><text class=\"dv2-sub\" x=\"{x2 + 6}\" y=\"{y + 4}\" font-weight=\"600\">{xmlEscape ruleName}</text></g>"

/-- Accessible zero-JS CSS radio trace / comparison widget (`<fieldset>` + radio inputs + per-choice SVGs).
    Works without JavaScript, supports keyboard arrow navigation natively, and expands all panels in `@media print`. -/
def traceChoices (groupId legend : String) (choices : List (String × String)) : String :=
  let rec buildInputs (idx : Nat) (rem : List (String × String)) (acc : String) : String :=
    match rem with
    | [] => acc
    | (tabLabel, _) :: rest =>
      let checked := if idx == 0 then " checked" else ""
      let inputId := s!"{groupId}-opt-{idx}"
      let item :=
        s!"<input class=\"diagram-trace-radio\" type=\"radio\" name=\"{groupId}\" id=\"{inputId}\"{checked}/>" ++
        s!"<label class=\"diagram-trace-tab\" for=\"{inputId}\">{xmlEscape tabLabel}</label>"
      buildInputs (idx + 1) rest (acc ++ item)
  let rec buildPanels (idx : Nat) (rem : List (String × String)) (acc : String) : String :=
    match rem with
    | [] => acc
    | (tabLabel, svgBody) :: rest =>
      let panel :=
        s!"<div class=\"diagram-trace-panel\" data-panel=\"{idx}\" role=\"group\" aria-label=\"{xmlEscape tabLabel}\">{svgBody}</div>"
      buildPanels (idx + 1) rest (acc ++ panel)
  let inputs := buildInputs 0 choices ""
  let panels := buildPanels 0 choices ""
  s!"<fieldset class=\"diagram-trace\" data-trace-group=\"{groupId}\"><legend class=\"diagram-trace-legend\">{xmlEscape legend}</legend><div class=\"diagram-trace-tabs\">{inputs}<div class=\"diagram-trace-panels\">{panels}</div></div></fieldset>"

end ToyJaxBook.Diagrams
