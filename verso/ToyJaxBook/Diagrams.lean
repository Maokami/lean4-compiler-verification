import ToyJaxBook.Diagrams.Style
import ToyJaxBook.Diagrams.Chapters

namespace ToyJaxBook.Diagrams

/-- Look up a diagram SVG by string ID (`ko = true` renders Korean labels and `aria-label`). -/
def renderDiagram (diagramId : String) (ko : Bool := false) : Option String :=
  renderChapterDiagram diagramId ko

/-- List of all registered diagram IDs for diagnostics and tests. -/
def allDiagramIds : List String :=
  chapterDiagramIds

end ToyJaxBook.Diagrams
