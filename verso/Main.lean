import ToyJaxBook

open Verso Verso.Genre Verso.Genre.Manual
open Verso.Output.Html

/-! Render the English edition. `build_site.py` adds the Korean edition, the practice
pages and the reader tools to this output. -/

def main := manualMain (%doc ToyJaxBook) (config := {
  htmlDepth := 1
  emitHtmlMulti := .immediately
  extraFiles := [("static", "static")]
  extraHead := #[
    html%{<link rel="stylesheet" href="static/reader.css"/>},
    html%{<link rel="stylesheet" href="static/textbook-ui.css"/>},
    html%{<script defer="defer" src="static/reader.js"></script>}]
})
