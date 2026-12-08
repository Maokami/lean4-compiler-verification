import Chapter05

open Chapter03 (B D ρA)
open Chapter04 (Stack run Observation observeStack)
open Chapter05 (compile compile_stack nested)

-- 오른쪽 코드가 시작하기 직전 · just before the right operand's code starts
def beforeRight : Observation := sorry

-- 최종 스택 · the final stack
def finalNested : Observation := sorry

theorem right_start : observeStack (run ρA [.push B] [D]) = beforeRight := sorry

theorem nested_final : observeStack (run ρA (compile nested) [D]) = finalNested := sorry

theorem nested_pushes_one (s : Stack) :
    ∃ m, run ρA (compile nested) s = .ok (m :: s) := sorry
