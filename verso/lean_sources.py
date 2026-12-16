"""Publish ToyJaxBook's checked Lean 4 modules as grouped HTML pages."""
from pathlib import Path

from lean_sources_ui import discover_lean_modules, write_grouped_lean_sources

ROOT = Path(__file__).resolve().parent
BOOK_TITLE = "Lean 4 and Compiler Verification"

MODULE_GROUPS = (
    (
        "front",
        "Getting Started",
        "시작하기",
        (
            (
                "Ch00",
                0,
                "Ch. 0",
                "0장",
                "Shapes as pairs, lists of shapes, and the first proofs with rfl, rw, simp and omega",
                "쌍으로 쓴 모양·모양 리스트와 rfl·rw·simp·omega로 쓰는 첫 증명",
            ),
        ),
    ),
    (
        "part-1",
        "Part 1 · The Meaning of Expressions",
        "1부 · 식의 의미",
        (
            (
                "Ch01",
                1,
                "Ch. 1",
                "1장",
                "Matrices, shapes, transposition, and double-transpose elimination",
                "행렬·모양·전치와 두 번 전치 소거 정리",
            ),
            (
                "Ch02",
                2,
                "Ch. 2",
                "2장",
                "Addition, first-error evaluation rules, and equivalence with eval",
                "덧셈·첫 오류 평가 규칙과 eval 동치 정리",
            ),
            (
                "Ch03",
                3,
                "Ch. 3",
                "3장",
                "Semantic equivalence, pair-erasure rewrite rules, and optimizer soundness",
                "의미 동치·쌍 제거 규칙과 최적화기 건전성",
            ),
        ),
    ),
    (
        "part-2",
        "Part 2 · Translating to a Machine",
        "2부 · 기계로 옮기기",
        (
            (
                "Ch04",
                4,
                "Ch. 4",
                "4장",
                "Stack machine transitions, instruction sequences, and sequential execution",
                "스택 기계 전이·명령열과 순차 실행 정리",
            ),
            (
                "Ch05",
                5,
                "Ch. 5",
                "5장",
                "Code generation, stack preservation, and compiler correctness with continuations",
                "코드 생성·스택 보존과 후속 코드를 포함한 컴파일러 정확성",
            ),
        ),
    ),
)


def write_lean_sources(site, root=None):
    """Render grouped lean/index.html and lean/<Module>.html for ToyJaxBook."""
    book_dir = (Path(root) if root is not None else ROOT) / "ToyJaxBook"
    if not book_dir.is_dir():
        return set()
    modules, titles = discover_lean_modules(book_dir)
    if not modules:
        return set()
    return write_grouped_lean_sources(
        site,
        modules,
        titles,
        book_title=BOOK_TITLE,
        module_groups=MODULE_GROUPS,
    )
