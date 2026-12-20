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
                "Addition, first errors, the evaluator eval, and the values of earlier expressions",
                "덧셈·첫 오류·평가기 eval과 앞 장 식의 값",
            ),
            (
                "Ch03",
                3,
                "Ch. 3",
                "3장",
                "First-error evaluation rules, rule induction, and equivalence with eval",
                "첫 오류 평가 규칙·규칙 귀납과 eval 동치 정리",
            ),
            (
                "Ch04",
                4,
                "Ch. 4",
                "4장",
                "Semantic equivalence, pair-erasure rewrite rules, and their soundness",
                "의미 동치·쌍 제거 규칙과 규칙의 건전성",
            ),
            (
                "Ch05",
                5,
                "Ch. 5",
                "5장",
                "The optimizer opt, preservation by traversal, and normal forms",
                "최적화기 opt·순회의 보존과 정규형",
            ),
        ),
    ),
    (
        "part-2",
        "Part 2 · Translating to a Machine",
        "2부 · 기계로 옮기기",
        (
            (
                "Ch06",
                6,
                "Ch. 6",
                "6장",
                "Stack machine transitions, instruction sequences, and sequential execution",
                "스택 기계 전이·명령열과 순차 실행 정리",
            ),
            (
                "Ch07",
                7,
                "Ch. 7",
                "7장",
                "Code generation, stack preservation, and compiler correctness with continuations",
                "코드 생성·스택 보존과 후속 코드를 포함한 컴파일러 정확성",
            ),
        ),
    ),
    (
        "part-3",
        "Part 3 · Safety and Simulation",
        "3부 · 안전성과 시뮬레이션",
        (
            (
                "Ch08",
                8,
                "Ch. 8",
                "8장",
                "Shape inference, shape rules, safety and completeness, and shapes kept by the optimizer",
                "모양 추론·모양 규칙·안전성과 완전성, 최적화기가 지키는 모양",
            ),
            (
                "Ch09",
                9,
                "Ch. 9",
                "9장",
                "Small-step machine rules, determinism, and correspondence with the interpreter",
                "기계의 작은걸음 규칙, 결정성, 실행 함수와의 대응",
            ),
            (
                "Ch10",
                10,
                "Ch. 10",
                "10장",
                "Forward and backward simulation, progress without underflow, and the compiler chain",
                "앞·뒤 시뮬레이션, 스택 부족 없는 진행과 정리의 사슬",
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
