import ToyJaxBook.Diagrams.Style

namespace ToyJaxBook.Diagrams

/-!
  11 Custom Bilingual Accessible v2 SVG Figures for *Lean 4 and Compiler Verification*
  (Chapters 00–10), aligned 100% with the canonical Korean glossary (`모양`, `식 나무`,
  `생성자`, `전술`, `오류`, `귀납가정`, `명령`, `명령열`, `스택 기계`, `스택 부족`,
  `유도`, `규칙 귀납`, `구조적 귀납`, `정확성`, `작은걸음`, `큰걸음`, `앞으로 시뮬레이션`,
  `뒤로 시뮬레이션`, `정리의 사슬`), including 3 zero-JS CSS radio steppers (`traceChoices`).
-/

/-- Ch 00: `#eval` single-input computation vs `theorem` universal kernel proof & goal state `⊢`. -/
def figCh00EvalVsProof (ko : Bool) : String :=
  let uid := "ch00-eval-vs-proof"
  let body := String.intercalate "" [
    label 340 24
      (pickLang ko
        "Testing One Input (#eval) vs Proving Every Input (theorem)"
        "단일 입력 계산(#eval) vs 모든 입력에 대한 보편 증명(theorem)")
      "dv2-h" "middle",
    listCard 16 42 304 198 .blue
      (pickLang ko "1. Computation (#eval)" "1. 값 계산 (#eval)")
      [ ("#eval double 7   -- 14", true)
      , ("#eval shape.fst  -- 2", true)
      , (pickLang ko "• Evaluates one concrete input now" "• 구체적인 입력 하나를 즉시 계산", false)
      , (pickLang ko "• Fast sanity check & counterexample probe" "• 빠른 동작 확인 및 반례 탐색 도구", false)
      , (pickLang ko "• Cannot rule out bugs on unseen inputs" "• 시험하지 않은 입력의 버그는 막지 못함", false) ],
    arrow uid 322 141 358 141 true,
    edgeLabel 340 129 (pickLang ko "∀ inputs" "모든 입력") "middle" false,
    listCard 360 42 304 198 .teal
      (pickLang ko "2. Universal Proof (theorem)" "2. 기계가 검사한 증명 (theorem)")
      [ ("theorem (n : Nat) : double n = n + n", true)
      , ("n : Nat  ⊢  n + n = n + n   (rfl)", true)
      , (pickLang ko "• Context above ⊢, goal below ⊢" "• 문맥은 ⊢ 앞, 증명할 목표는 ⊢ 뒤", false)
      , (pickLang ko "• Tactics transform ⊢ until 0 goals remain" "• 전술(rfl, rw, simp, omega)로 목표 소거", false)
      , (pickLang ko "• Checked by Lean's kernel for ALL n" "• Lean 커널이 무한히 많은 모든 n을 보증", false) ]
  ]
  svgCanvas uid 256
    (pickLang ko "Computation with #eval versus universal proof with theorem" "#eval 단일 계산과 theorem 보편 증명의 대비")
    (pickLang ko
      "Left card shows #eval testing a single concrete value; right card shows a theorem proving a universal proposition across every input via Lean's tactic goal state."
      "왼쪽 카드는 #eval로 구체 입력 하나를 계산하는 과정을, 오른쪽 카드는 전술과 목표 상태 ⊢를 통해 모든 입력에 대한 명제를 Lean 커널이 증명 항으로 검증하는 과정을 보여 준다.")
    body

/-- Ch 01: Syntax tree `T(T(x))` vs semantic matrix transpose `τ(τ(A))` & coordinate round-trip `(i,j) ↦ (j,i) ↦ (i,j)`. -/
def figCh01SyntaxTranspose (ko : Bool) : String :=
  let uid := "ch01-syntax-transpose"
  let body := String.intercalate "" [
    label 340 24
      (pickLang ko
        "Expression Tree Expr vs Matrix Value & Coordinate Round-Trip"
        "구문 식 나무(Expr) vs 의미 행렬 값(Matrix)과 좌표 왕복")
      "dv2-h" "middle",
    listCard 16 42 200 162 .blue
      (pickLang ko "Expression Tree (Expr)" "식 나무 (Expr)")
      [ ("T (T (var \"x\"))", true)
      , (pickLang ko "• Three nodes of constructors" "• 생성자 마디 3개로 이루어진 식 나무", false)
      , (pickLang ko "• T(T(x)) ≠ x as syntax" "• 구문으로는 T(T(x)) ≠ x", false)
      , (pickLang ko "• Has no shape before ρ" "• 환경 ρ 없이는 모양이 정해지지 않음", false) ],
    arrow uid 218 123 242 123 true,
    edgeLabel 230 111 "value ρ" "middle" true,
    listCard 244 42 200 162 .teal
      (pickLang ko "Semantics (Matrix)" "의미 행렬 (Matrix)")
      [ ("A : 2×3  ↦  τ(A) : 3×2", true)
      , ("τ(τ(A)) : 2×3 = A", true)
      , ("entry (τ m) i j = m j i", true)
      , (pickLang ko "• Theorem 1.5: τ(τ(m)) = m" "• 정리 1.5: 모든 m에서 τ(τ(m)) = m", false) ],
    arrow uid 446 123 468 123 false,
    listCard 470 42 194 162 .amber
      (pickLang ko "Coordinates & Counterexample" "좌표 교환과 반례")
      [ ("(i, j) ↦ (j, i) ↦ (i, j)", true)
      , ("(2, 3) ↦ (3, 2) ↦ (2, 3)", true)
      , ("fakeTranspose: _ ↦ 0", true)
      , (pickLang ko "• Shape matches, entries lost!" "• 모양만 맞고 원소는 0으로 소실!", false) ],
    pill 36 218 608 32 .slate
      (pickLang ko
        "Key distinction: the optimizer rewrites syntax T(T(e)) → e; correctness means value ρ stays identical."
        "핵심 구분: 최적화기는 식 나무 T(T(e))를 e로 재작성하고, 정확성은 모든 환경 ρ에서 값(value ρ)이 같음을 증명한다.")
      false
  ]
  svgCanvas uid 264
    (pickLang ko "Expression tree versus semantic matrix transpose" "구문 식 나무와 의미 행렬 전치의 관계")
    (pickLang ko
      "Three panels connecting syntax Expr T(T(x)), semantic evaluation value ρ producing τ(τ(A)) = A, and coordinate swapping versus the broken fakeTranspose counterexample."
      "식 나무 T(T(x)), 환경 ρ에서의 행렬 값 τ(τ(A)) = A, 그리고 좌표 왕복 (i,j)→(j,i)→(i,j)과 원소를 잃어버리는 fakeTranspose 반례를 연결한 도식.")
    body

/-- Ch 02: Left-first `Except` error propagation on `competing = (x + y) + (T(x) + y)` vs right-first `evalRight`. -/
def figCh02LeftFirstError (ko : Bool) : String :=
  let uid := "ch02-left-first-error"
  let body := String.intercalate "" [
    card 104 16 472 50 .slate
      "competing = (x + y) + (T(x) + y)"
      (pickLang ko "In ρ_A:  x ↦ A (2×3),   y ↦ D (3×1)" "환경 ρ_A:  x ↦ A (2×3),   y ↦ D (3×1)")
      true false,
    pathArrow uid "M 250 66 L 166 102" true false,
    pathArrow uid "M 430 66 L 514 102" false true,
    edgeLabel 184 86 (pickLang ko "1st (eval)" "1순위 (eval)") "middle" false,
    edgeLabel 498 86 (pickLang ko "skipped by >>=" ">>= 단락 생략") "middle" false,
    listCard 18 104 296 96 .coral
      (pickLang ko "Left child: x + y  (Evaluated 1st)" "왼쪽 자식: x + y  (먼저 평가)")
      [ ("shape A = (2, 3) ≠ (3, 1) = shape D", true)
      , ("⟹ .error (mismatch (2,3) (3,1))", true)
      , (pickLang ko "• First error reported by eval" "• 왼쪽 우선 평가기 eval이 내는 첫 오류", false) ],
    listCard 366 104 296 96 .amber
      (pickLang ko "Right child: T(x) + y  (Competing error)" "오른쪽 자식: T(x) + y  (경쟁 오류)")
      [ ("shape τ(A) = (3, 2) ≠ (3, 1) = shape D", true)
      , ("⟹ .error (mismatch (3,2) (3,1))", true)
      , (pickLang ko "• Reported by right-first evalRight!" "• 오른쪽 우선 evalRight는 다른 오류 보고!", false) ],
    card 44 214 592 46 .blue
      "(Except.error d).bind k  =  Except.error d"
      (pickLang ko "Left-first commitment fixes which error wins when multiple subexpressions fail."
                   "여러 부분식이 동시에 모양 불일치를 일으킬 때 왼쪽 우선 Except.bind가 관찰되는 첫 오류를 유일하게 정한다.")
      true false
  ]
  svgCanvas uid 274
    (pickLang ko "Left-first error propagation on competing mismatched additions" "경쟁하는 모양 불일치 덧셈에서 왼쪽 우선 첫 오류 전파")
    (pickLang ko
      "Top node shows (x + y) + (T(x) + y) under ρ_A; left child fails first with mismatch(2×3, 3×1) and short-circuits Except.bind before right child's mismatch(3×2, 3×1)."
      "ρ_A 아래에서 (x+y)+(T(x)+y)의 왼쪽 자식이 mismatch(2×3, 3×1)로 먼저 실패하여 오른쪽 자식의 mismatch(3×2, 3×1)에 닿기 전에 Except.bind가 단락됨을 보여 준다.")
    body

/-- Ch 03: Recursive evaluator `eval` vs Big-step inductive derivation tree `ρ ⊢ e ⇓ R` (`evaluates_iff`). -/
def figCh03EvalVsDerivation (ko : Bool) : String :=
  let uid := "ch03-eval-vs-derivation"
  let body := String.intercalate "" [
    listCard 16 22 272 224 .blue
      (pickLang ko "Evaluator: eval ρ E" "재귀 평가기: eval ρ E")
      [ ("eval : Env → Expr → Result", true)
      , (pickLang ko "• Computes result directly (#eval)" "• 입력에서 결과를 직접 계산 (#eval)", false)
      , (pickLang ko "• Structural recursion on Expr" "• 식 나무 Expr에 대한 구조적 귀납", false)
      , (pickLang ko "• 1 result automatically unique" "• 함수이므로 결과 결정성이 자명", false)
      , ("Theorem 3.3 (⇐): ∀ e, ρ ⊢ e ⇓ eval ρ e", true) ],
    arrow uid 292 114 366 114 true,
    arrow uid 366 150 292 150 true,
    edgeLabel 329 103 (pickLang ko "Thm 3.3" "정리 3.3") "middle" false,
    edgeLabel 329 169 (pickLang ko "Thm 3.2" "정리 3.2") "middle" false,
    zoneBox 370 22 294 224 (pickLang ko "Derivation Tree: Evaluates (ρ_D ⊢ E ⇓ R)" "큰걸음 유도 나무: Evaluates (ρ_D ⊢ E ⇓ R)"),
    label 446 66 "ρ_D ⊢ x ⇓ ok D" "dv2-code-sm" "middle",
    inferBar 392 496 48 "Var",
    label 578 66 "ρ_D ⊢ ⟨B⟩ ⇓ ok B" "dv2-code-sm" "middle",
    inferBar 524 630 48 "Lit",
    inferBar 390 622 82 "A-dim (3×1 ≠ 2×3)",
    label 506 102 "ρ_D ⊢ x + ⟨B⟩ ⇓ error d_DB" "dv2-code-sm" "middle",
    inferBar 396 616 118 "T-err",
    label 506 138 "ρ_D ⊢ T(x + ⟨B⟩) ⇓ error d_DB" "dv2-code-sm" "middle",
    inferBar 396 616 154 "T-err",
    label 506 174 "ρ_D ⊢ T(T(x + ⟨B⟩)) ⇓ error d_DB" "dv2-code-sm" "middle",
    pill 386 196 262 34 .teal
      (pickLang ko "Rule induction + cases inversion!" "규칙 귀납과 cases 역전 사용 가능!")
      false
  ]
  svgCanvas uid 262
    (pickLang ko "Equivalence between recursive eval and big-step Evaluates derivations" "재귀 평가기 eval과 큰걸음 귀납 술어 Evaluates 유도의 동치")
    (pickLang ko
      "Left panel summarizes recursive function eval; right panel displays the big-step derivation tree for E in ρ_D using Var, Lit, A-dim, and two T-err rules, bridged by Theorems 3.2 and 3.3."
      "왼쪽은 재귀 평가기 eval, 오른쪽은 ρ_D에서 Var, Lit, A-dim, T-err 평가 규칙으로 쌓은 E의 큰걸음 유도이며 정리 3.2와 3.3이 두 정의의 동치를 잇는다.")
    body

/-- Ch 04: Context plugging `C[T(T(d))] ⟶ C[d]` & observational equivalence `u ≈ v` across all `ρ`. -/
def figCh04ContextCongruence (ko : Bool) : String :=
  let uid := "ch04-context-congruence"
  let body := String.intercalate "" [
    listCard 16 24 202 218 .amber
      (pickLang ko "Context Plugging C[□]" "문맥 채우기 C[□]")
      [ ("C = ⟨B⟩ + □", true)
      , ("plug C (T(T(x)))", true)
      , ("  = ⟨B⟩ + T(T(x))", true)
      , ("plug C x", true)
      , ("  = ⟨B⟩ + x", true) ],
    arrow uid 222 133 246 133 true,
    card 248 54 184 68 .blue
      "C[T(T(d))] ⟶ C[d]"
      (pickLang ko "InR + Pair (Rewrites)" "합동 규칙 InR + Pair")
      true false,
    arrow uid 340 124 340 152 true,
    card 248 154 184 68 .teal
      "u ≈ v  (∀ ρ)"
      (pickLang ko "Rewrites.sound (Thm 4.5)" "정리 4.5: 재작성 건전성")
      true false,
    arrow uid 436 133 460 133 true,
    listCard 462 24 202 218 .teal
      (pickLang ko "Preserved Observations" "보존되는 의미 동치")
      [ (pickLang ko "In ρ_A (x ↦ 2×3):" "환경 ρ_A (x ↦ 2×3):", false)
      , ("  ok (B + A) = ok (B + A)", true)
      , (pickLang ko "In ρ_D (x ↦ 3×1):" "환경 ρ_D (x ↦ 3×1):", false)
      , ("  error (2×3, 3×1) kept!", true)
      , (pickLang ko "• Counterexample: dupLeft" "• 반례: dupLeft는 모양 불일치 은폐!", false) ]
  ]
  svgCanvas uid 258
    (pickLang ko "Context congruence turning local transpose cancellation into semantic equivalence" "문맥 합동 규칙을 통한 부분식 전치 소거와 의미 동치 보존")
    (pickLang ko
      "Plugging T(T(x)) vs x into context C = ⟨B⟩ + □ yields a valid Rewrites step whose soundness theorem preserves both ok(B+A) in ρ_A and mismatch(2×3, 3×1) in ρ_D."
      "문맥 C = ⟨B⟩ + □의 구멍에 T(T(x))와 x를 넣은 한 걸음 재작성이 ρ_A에서의 성공 값과 ρ_D에서의 모양 불일치 첫 오류를 모두 보존함을 보여 준다.")
    body

/-- Ch 05: Bottom-up `opt = walk cancelPair` achieving `NoPair (opt e)` vs `badDrop` and `topOnce`. -/
def figCh05BottomUpOpt (ko : Bool) : String :=
  let uid := "ch05-bottom-up-opt"
  let body := String.intercalate "" [
    label 340 24
      (pickLang ko
        "Bottom-Up Traversal: opt = walk cancelPair (Equivalence + NoPair Normal Form)"
        "아래에서 위로의 순회: opt = walk cancelPair (의미 동치 + NoPair 정규형)")
      "dv2-h" "middle",
    listCard 16 40 198 152 .slate
      (pickLang ko "1. Input Expression Tree" "1. 입력 식 나무")
      [ ("T(T(T(x + T(T(⟨B⟩)))))", true)
      , (pickLang ko "• Outer triple T(T(T(·)))" "• 바깥 3중 전치 T(T(T(·)))", false)
      , (pickLang ko "• Inner pair T(T(⟨B⟩))" "• 안쪽 전치 쌍 T(T(⟨B⟩))", false)
      , ("NoPair = False", true) ],
    arrow uid 216 116 240 116 true,
    listCard 242 40 196 152 .blue
      (pickLang ko "2. Children Normalized 1st" "2. 자식 마디부터 먼저 순회")
      [ ("T(T(⟨B⟩)) ↦ ⟨B⟩", true)
      , ("x + ⟨B⟩   (NoPair)", true)
      , ("T(x + ⟨B⟩) → cancelPair", true)
      , ("cancelPair c ≈ T(c)", true) ],
    arrow uid 440 116 464 116 true,
    listCard 466 40 198 152 .teal
      (pickLang ko "3. Normal Form opt e" "3. 정규형 출력 opt e")
      [ ("T(x + ⟨B⟩)", true)
      , (pickLang ko "• Thm 5.3: opt e ≈ e" "• 정리 5.3: opt e ≈ e (의미 동치)", false)
      , (pickLang ko "• Thm 5.5: NoPair (opt e)" "• 정리 5.5: NoPair (opt e)", false)
      , (pickLang ko "• Idempotence: opt(opt e)=opt e" "• 멱등성: opt (opt e) = opt e", false) ],
    card 16 206 648 48 .coral
      (pickLang ko "Broken passes:  badDrop drops odd T (breaks ≈)  |  topOnce misses nested pairs  |  0·e → Z23 erases errors!"
                   "결함 반례 비교:  badDrop은 홀수 T를 지워 의미 파괴  |  topOnce는 안쪽 쌍 누락  |  0·e → Z23 리터럴 치환은 오류 은폐!")
      "" false false
  ]
  svgCanvas uid 268
    (pickLang ko "Bottom-up optimizer walk cancelPair reaching NoPair normal form" "순회 최적화기 walk cancelPair의 의미 동치 및 NoPair 정규형 달성")
    (pickLang ko
      "Three stages trace T(T(T(x + T(T(⟨B⟩))))) reducing bottom-up to T(x + ⟨B⟩) with both opt_equiv and opt_normal, contrasted against badDrop, topOnce, and zero-folding."
      "입력 식 나무의 안쪽 전치 쌍부터 순회하며 소거해 의미 동치(opt_equiv)와 정규형(opt_normal) 및 멱등성을 달성하는 과정을 결함 반례들과 대조한다.")
    body

/-- Ch 06: Interactive zero-JS `traceChoices` stepper for linear stack-machine execution on `[D]`. -/
private def stackStepSvg (ko : Bool) (stepIdx : Nat)
    (stepTitle remainingCode executedNote : String)
    (stackSlots : List (String × Ramp)) (ruleNote : String) : String :=
  let uid := s!"ch06-step-{stepIdx}"
  let rec renderSlots (idx : Nat) (rem : List (String × Ramp)) (acc : String) : String :=
    match rem with
    | [] => acc
    | (txt, ramp) :: rest =>
      let sy := 76 + idx * 38
      renderSlots (idx + 1) rest (acc ++ card 376 sy 264 32 ramp txt "" true false)
  let slotsSvg := renderSlots 0 stackSlots ""
  let body := String.intercalate "" [
    label 340 24 stepTitle "dv2-h" "middle",
    listCard 16 42 308 192 .blue
      (pickLang ko "Instruction Sequence (run_append)" "스택 기계 명령열 (run_append 분할)")
      [ (pickLang ko "Remaining suffix:" "남은 뒷부분 명령열:", false)
      , (remainingCode, true)
      , (executedNote, false)
      , (ruleNote, true) ],
    arrow uid 326 138 354 138 true,
    zoneBox 356 42 308 192 (pickLang ko "Stack (Top First, Initial Stack [D] Below)" "스택 (맨 위부터, 시작 스택 [D] 보존)"),
    slotsSvg
  ]
  svgCanvas uid 248 stepTitle stepTitle body

def figCh06StackTrace (ko : Bool) : String :=
  let legend := pickLang ko
    "Interactive trace — step through G(E) = [load x, push B, add, transpose, transpose] on initial stack [D] in ρ_A:"
    "단계별 스택 기계 추적 — 시작 스택 [D]와 환경 ρ_A에서 G(E) = [load x, push B, add, transpose, transpose] 한 명령씩 보기:"
  traceChoices "ch06-stack-stepper" legend [
    ( pickLang ko "0 · Start" "0 · 시작",
      stackStepSvg ko 0
        (pickLang ko "Step 0: Initial stack [D] before G(E) runs" "0단계: G(E) 실행 직전 시작 스택 [D]")
        "[load x, push B, add, trans, trans]"
        (pickLang ko "• 0 instructions consumed" "• 아직 실행한 명령 없음 (빈 앞부분 [])")
        [("D : 3×1  (initial stack)", .slate)]
        "run ρ_A ([] ++ G(E)) [D]" ),
    ( pickLang ko "1 · load x" "1 · load x",
      stackStepSvg ko 1
        (pickLang ko "Step 1: load x pushes ρ_A(x) = A above [D]" "1단계: load x 명령이 ρ_A(x) = A를 [D] 위에 적재")
        "[push B, add, trans, trans]"
        (pickLang ko "• Left operand A (2×3) pushed first" "• 왼쪽 피연산자 A(2×3)가 먼저 스택에 놓임")
        [("A : 2×3  (left operand)", .blue), ("D : 3×1  (untouched)", .slate)]
        "step ρ_A (load x) [D] = ok [A, D]" ),
    ( pickLang ko "2 · push B" "2 · push B",
      stackStepSvg ko 2
        (pickLang ko "Step 2: push B places right operand B on top of A" "2단계: push B 명령이 리터럴 B를 A 위에 적재")
        "[add, trans, trans]"
        (pickLang ko "• Pattern b :: a :: rest has B on top, A second!" "• 패턴 매칭 b :: a :: rest에서 위가 B(오른쪽), 아래가 A(왼쪽)!")
        [("B : 2×3  (top = right operand)", .amber), ("A : 2×3  (2nd = left operand)", .blue), ("D : 3×1  (untouched)", .slate)]
        "step ρ_A (push B) [A, D] = ok [B, A, D]" ),
    ( pickLang ko "3 · add" "3 · add",
      stackStepSvg ko 3
        (pickLang ko "Step 3: add pops B and A, checks 2×3 = 2×3, pushes S = A + B" "3단계: add 명령이 B와 A를 꺼내 모양 2×3 확인 후 S = A + B 적재")
        "[trans, trans]"
        (pickLang ko "• addMatrices A B (left A first!) = ok S" "• addMatrices A B (왼쪽 A 먼저!) = ok S")
        [("S = A + B : 2×3", .teal), ("D : 3×1  (untouched)", .slate)]
        "step ρ_A add [B, A, D] = ok [S, D]" ),
    ( pickLang ko "4 · transpose" "4 · transpose",
      stackStepSvg ko 4
        (pickLang ko "Step 4: first transpose replaces S (2×3) with τ(S) (3×2)" "4단계: 첫 transpose 명령이 S(2×3)를 τ(S)(3×2)로 전치")
        "[trans]"
        (pickLang ko "• Top element transposed in place; [D] untouched" "• 맨 위 행렬만 전치되고 시작 스택 [D]는 그대로 보존")
        [("τ(S) : 3×2", .blue), ("D : 3×1  (untouched)", .slate)]
        "step ρ_A transpose [S, D] = ok [τ(S), D]" ),
    ( pickLang ko "5 · transpose" "5 · transpose",
      stackStepSvg ko 5
        (pickLang ko "Step 5: second transpose restores τ(τ(S)) = S above [D]" "5단계: 두 번째 transpose 명령이 τ(τ(S)) = S를 복원하고 종료")
        "[]   (halted)"
        (pickLang ko "• Result ok (S :: [D]) matches optimized [load x, push B, add]!" "• 최종 결과 ok [S, D] — 최적화된 명령열 실행과 일치!")
        [("τ(τ(S)) = S : 2×3  (final value)", .teal), ("D : 3×1  (initial stack preserved!)", .slate)]
        "run ρ_A G(E) [D] = ok (S :: [D])" )
  ]

/-- Ch 07: Interactive zero-JS `traceChoices` stepper comparing naive `[]` IH vs `∀ s` initial-stack invariance, continuation `++ k`, and `rightFirst_wrong`. -/
def figCh07CompileContract (ko : Bool) : String :=
  let legend := pickLang ko
    "Compare code-generation contracts — see why generalizing the initial stack s and left-first emission are essential:"
    "코드 생성 정확성 비교 — 왜 임의 시작 스택 s에 대한 귀납가정 강화와 왼쪽 우선 방출이 필수인지 확인:"
  let p1 := svgCanvas "ch07-p1" 238
    (pickLang ko "Naive empty-stack induction gets stuck on add" "빈 스택 명제는 덧셈의 구조적 귀납 단계에서 막힘")
    (pickLang ko "When compiling l + r, G(r) executes on stack [a], not [], so an empty-stack IH cannot apply." "l + r을 컴파일할 때 G(r)은 빈 스택 []이 아니라 [a] 위에서 실행되므로 빈 스택 귀납가정을 적용할 수 없다.")
    (String.intercalate "" [
      label 340 24 (pickLang ko "Why the Naive Empty-Stack Statement Fails in Induction" "왜 빈 시작 스택([])에 고정한 진술은 구조적 귀납에서 막히는가?") "dv2-h" "middle",
      card 20 46 290 74 .blue "IH on []:  run ρ G(r) [] = ok [b]" (pickLang ko "Only promises behavior on []!" "오직 빈 스택 []에서의 실행만 약속함!") true false,
      arrow "ch07-p1" 314 83 356 83 false,
      card 360 46 300 74 .coral "Actual state after G(l):  stack = [a]" (pickLang ko "G(r) must run on [a] ≠ [] ⟹ IH unusable!" "G(r)은 [a] 위에서 시작 ⟹ 귀납가정 적용 불가!") true false,
      card 40 142 600 74 .amber
        "G(l + r) = G(l) ++ G(r) ++ [add]"
        (pickLang ko "Fix: quantify over EVERY initial stack  ∀ s,  so G(r) instantiates IH at s := a :: s!"
                     "해법: 모든 시작 스택 ∀ s에 대해 귀납가정을 강화하여 G(r)에 s := a :: s를 대입한다!")
        true false
    ])
  let p2 := svgCanvas "ch07-p2" 238
    (pickLang ko "Strengthened initial-stack invariant compile_stack" "강화된 임의 시작 스택 불변식 compile_stack")
    (pickLang ko "G(l) pushes a onto s, G(r) pushes b onto a :: s, and add combines a and b into (a+b) :: s." "G(l)이 s 위에 a를 쌓고, G(r)이 a :: s 위에 b를 쌓으며, add가 (a+b) :: s를 남긴다.")
    (String.intercalate "" [
      label 340 24 (pickLang ko "Theorem 7.2 (compile_stack): Initial Stack s Survives Every Subexpression" "정리 7.2 (compile_stack): 모든 부분식이 시작 스택 s를 보존") "dv2-h" "middle",
      card 16 56 142 66 .slate "s" (pickLang ko "initial stack" "시작 스택") true false,
      arrow "ch07-p2" 160 89 182 89 true,
      edgeLabel 171 77 "G(l)" "middle" true,
      card 184 56 146 66 .blue "a :: s" (pickLang ko "IHl at s" "IHl (스택 s)") true false,
      arrow "ch07-p2" 332 89 354 89 true,
      edgeLabel 343 77 "G(r)" "middle" true,
      card 356 56 148 66 .amber "b :: a :: s" (pickLang ko "IHr at a :: s" "IHr (스택 a::s)") true false,
      arrow "ch07-p2" 506 89 528 89 true,
      edgeLabel 517 77 "add" "middle" true,
      card 530 56 134 66 .teal "(a+b) :: s" (pickLang ko "s intact!" "s 보존!") true false,
      pill 44 150 592 42 .teal
        (pickLang ko "Corollary 7.3: generated code NEVER triggers stackUnderflow on any initial stack s!"
                     "따름정리 7.3: 생성 코드는 어떤 시작 스택 s에서도 절대 스택 부족(stackUnderflow)을 일으키지 않는다!")
        false
    ])
  let p3 := svgCanvas "ch07-p3" 238
    (pickLang ko "Optimized code before any continuation optimized_after" "후속 코드 k 앞에서의 최적화 코드 치환 (optimized_after)")
    (pickLang ko "Theorem 7.4 proves run ρ (compile (opt e) ++ k) s = run ρ (compile e ++ k) s." "정리 7.4는 후속 코드 k와 시작 스택 s가 무엇이든 최적화된 코드가 원래 코드와 같은 결과를 냄을 보장한다.")
    (String.intercalate "" [
      label 340 24 (pickLang ko "Theorem 7.4 (optimized_after): Compositional Drop-In Replacement" "정리 7.4 (optimized_after): 임의의 후속 코드 k 앞에서의 안전한 치환") "dv2-h" "middle",
      card 24 52 288 70 .blue "run ρ (G(opt e) ++ k) s" (pickLang ko "optimized + continuation k" "최적화 코드 + 후속 코드 k") true false,
      label 340 92 "=" "dv2-h" "middle",
      card 368 52 288 70 .teal "run ρ (G(e) ++ k) s" (pickLang ko "unoptimized + continuation k" "원본 코드 + 후속 코드 k") true false,
      card 44 146 592 66 .slate
        "run_append  +  compile_stack  +  opt_equiv"
        (pickLang ko "Both prefixes leave the same ok (m :: s) — or short-circuit with the exact same first error before k!"
                     "두 앞부분 모두 동일한 ok (m :: s)를 후속 코드 k에 넘기거나, k 실행 전에 똑같은 첫 오류로 멈춘다!")
        true false
    ])
  let p4 := svgCanvas "ch07-p4" 238
    (pickLang ko "Counterexample rightFirst_wrong when operand code order is reversed" "오른쪽 피연산자 명령열을 먼저 놓을 때의 반례 (rightFirst_wrong)")
    (pickLang ko "Emitting G(r) before G(l) fails earlier on G(r) in competing, disagreeing with source eval." "G(r)을 먼저 놓으면 competing 식에서 오른쪽 오류가 먼저 발생해 소스 평가기 eval과 어긋난다.")
    (String.intercalate "" [
      label 340 24 (pickLang ko "Proposition 7.5 (rightFirst_wrong): Operand Order Counterexample" "명제 7.5 (rightFirst_wrong): 피연산자 코드 순서 역전 반례") "dv2-h" "middle",
      listCard 20 48 304 166 .teal
        (pickLang ko "Canonical compile (G(l) ++ G(r) ++ [add])" "정본 compile (G(l) ++ G(r) ++ [add])")
        [ ("eval ρ_A competing", true)
        , ("= error (mismatch (2,3) (3,1))", true)
        , (pickLang ko "• Runs left x + y first" "• 왼쪽 x + y 명령열을 먼저 실행", false)
        , (pickLang ko "• Preserves correctness 100%" "• 소스 첫 오류 정확성을 그대로 유지", false) ],
      listCard 356 48 304 166 .coral
        (pickLang ko "Buggy rightFirst (G(r) ++ G(l) ++ [swap,add])" "결함 rightFirst (G(r) 먼저 실행)")
        [ ("run ρ_A (rightFirst competing) []", true)
        , ("= error (mismatch (3,2) (3,1))", true)
        , (pickLang ko "• Crashes inside T(x) + y first!" "• 오른쪽 T(x) + y에서 모양 불일치 발생!", false)
        , (pickLang ko "• Violates compiler_correct!" "• 코드 생성 정확성 정리가 깨짐!", false) ]
    ])
  traceChoices "ch07-contract-stepper" legend [
    (pickLang ko "1 · Naive [] IH" "1 · 빈 스택 [] 한계", p1),
    (pickLang ko "2 · Prefix ∀ s (7.2)" "2 · 시작 스택 불변식 (7.2)", p2),
    (pickLang ko "3 · Continuation ++ k (7.4)" "3 · 후속 코드 결합 (7.4)", p3),
    (pickLang ko "4 · Order Bug (7.5)" "4 · 순서 역전 반례 (7.5)", p4)
  ]

/-- Ch 08: Static shape checking (`shapeOf` / `HasShape`) + `Fits Γ ρ` ruling out dynamic failures across `opt` and `compile`. -/
def figCh08StaticShapeSafety (ko : Bool) : String :=
  let uid := "ch08-static-shape-safety"
  let body := String.intercalate "" [
    zoneBox 16 16 648 98 (pickLang ko "Static Compile-Time World (Shape Inference & Shape Judgment — Zero Entries Read)" "정적 컴파일 시점 세계 (모양 추론과 모양 판단 — 원소를 읽지 않고 Nat × Nat만 계산)"),
    card 32 46 184 54 .blue "shapeOf Γ e = some s" "↔  Γ ⊢ e : s  (Thm 8.4)" true true,
    arrow uid 220 73 256 73 true,
    edgeLabel 238 62 "Thm 8.9" "middle" false,
    card 260 46 184 54 .blue "Γ ⊢ opt e : s" "opt_hasShape" true true,
    arrow uid 448 73 480 73 true,
    card 484 46 164 54 .teal "G(opt e)" (pickLang ko "checked code" "검사를 통과한 코드") true false,
    arrow uid 124 102 124 156 true,
    arrow uid 352 102 352 156 true,
    arrow uid 566 102 566 156 true,
    pill 214 120 252 28 .amber "Fits Γ ρ :  ∀ x, shape (ρ x) = Γ x" true,
    zoneBox 16 156 648 102 (pickLang ko "Dynamic Run-Time World (Actual Matrices in Fitting Environment ρ)" "동적 실행 시점 세계 (모양 환경 Γ에 맞는 실행 환경 ρ)"),
    card 32 188 192 54 .teal "eval ρ e = ok m" "shape m = s  (safety, 8.6)" true true,
    arrow uid 226 215 254 215 false,
    card 258 188 188 54 .teal "eval ρ (opt e) = ok m" "opt_equiv + safety" true true,
    arrow uid 448 215 476 215 true,
    card 480 188 168 54 .teal "ok (m :: st)" "compiled_safe (8.10)" true true
  ]
  svgCanvas uid 272
    (pickLang ko "Static shape checking guaranteeing error-free evaluation and execution" "모양 추론과 모양 판단이 보장하는 안전성 및 무오류 스택 기계 실행")
    (pickLang ko
      "Upper compile-time row shows Γ ⊢ e : s preserved by opt_hasShape; connected via Fits Γ ρ to the lower runtime row guaranteeing eval ρ e = ok m with shape m = s and error-free compiled_safe execution."
      "위쪽 정적 영역의 모양 판단 Γ ⊢ e : s가 opt_hasShape로 유지되고, Fits Γ ρ 조건을 통해 아래쪽 동적 영역에서 안전성(safety)과 오류 없는 compiled_safe 실행을 보장함을 보여 준다.")
    body

/-- Ch 09: Small-step configuration transitions `MStep` / `MStar`, `Final` uniqueness, and nonterminating `RepeatStep`. -/
def figCh09SmallStepChain (ko : Bool) : String :=
  let uid := "ch09-small-step-chain"
  let body := String.intercalate "" [
    label 340 24
      (pickLang ko
        "Small-Step Machine Semantics (MStep / MStar), Determinism & Unique Final State"
        "작은걸음 기계 의미론(MStep / MStar), 결정성과 유일한 최종 상태")
      "dv2-h" "middle",
    card 16 86 138 64 .blue "⟨i :: c, s⟩" (pickLang ko "nonfinal machine state" "실행 중 기계 상태") true false,
    arrow uid 156 106 202 74 true,
    arrow uid 156 130 202 162 false,
    edgeLabel 178 78 "MStep" "middle" true,
    card 206 44 198 58 .teal "⟨[], t⟩   (Final)" "run ρ c s = ok t  (9.8)" true true,
    card 206 134 198 58 .coral "fail(err)   (Final)" "run ρ c s = error err" true true,
    arrow uid 408 73 450 104 true,
    arrow uid 408 163 450 132 true,
    listCard 454 44 210 148 .blue
      (pickLang ko "Uniqueness Lock (9.9)" "결정성 잠금 (따름정리 9.9)")
      [ ("final_no_step (Lemma 9.5)", true)
      , ("MStep.deterministic (9.6)", true)
      , ("⟹ MStar.final_unique", true)
      , (pickLang ko "• At most 1 final state!" "• 도달 가능한 최종 상태는 유일!", false) ],
    card 16 210 648 44 .amber
      (pickLang ko "Going further (§9.6):  ⟨repeat, s⟩ →_ρ ⟨repeat, s⟩  has valid finite MStar chains even when no total run function exists."
                   "더 나아가기 (§9.6):  ⟨repeat, s⟩ →_ρ ⟨repeat, s⟩ 처럼 멈추지 않는 명령도 전체 함수 run 없이 한 걸음·여러 걸음 관계로 기술된다.")
      "" false false
  ]
  svgCanvas uid 268
    (pickLang ko "Small-step transition chains, deterministic branching, and unique final states" "작은걸음 기계 의미론의 여러 걸음 사슬과 결정성을 통한 유일한 최종 상태")
    (pickLang ko
      "Starting from ⟨i :: c, s⟩, deterministic MStep chains reach either final ⟨[], t⟩ or final fail(err), locked to a unique endpoint by final_no_step and MStep.deterministic."
      "기계 상태 ⟨i :: c, s⟩에서 출발한 여러 걸음 사슬이 정상 최종 상태 ⟨[], t⟩ 또는 실패 fail(err)에 닿으며, 보조정리 9.5와 결정성 정리 9.6에 의해 최종 상태가 하나로 고정됨을 보여 준다.")
    body

/-- Ch 10: Interactive zero-JS `traceChoices` 5-stage stepper for Forward Simulation, Backward Simulation, and the End-to-End Theorem Chain (`pipeline`, Theorem 10.5). -/
private def simStageSvg (ko : Bool) (stageIdx : Nat) (headline : String)
    (topRamp leftRamp rightRamp botRamp : Ramp)
    (topLbl botLbl rightLbl footerNote : String) (footerRamp : Ramp) : String :=
  let uid := s!"ch10-st-{stageIdx}"
  let body := String.intercalate "" [
    label 340 24 headline "dv2-h" "middle",
    card 32 46 184 58 leftRamp "(ρ, e)" (pickLang ko "source program" "소스 식과 환경") true false,
    arrow uid 220 75 456 75 true,
    edgeLabel 338 63 topLbl "middle" true,
    card 460 46 188 58 topRamp "R  (ok m | error d)" (pickLang ko "source Result" "소스 평가 결과") true false,
    arrow uid 124 106 124 146 false,
    edgeLabel 112 130 "compile e ++ k" "end" true,
    arrow uid 554 106 554 146 true,
    edgeLabel 566 130 rightLbl "start" true,
    card 32 148 184 58 botRamp "⟨G(e) ++ k, s⟩" (pickLang ko "initial machine state" "시작 기계 상태") true false,
    arrow uid 220 177 456 177 true,
    edgeLabel 338 165 botLbl "middle" true,
    card 460 148 188 58 rightRamp "σ  (⟨k, m::s⟩ | fail)" (pickLang ko "target machine state" "목표 기계 상태") true false,
    pill 24 218 632 34 footerRamp footerNote false
  ]
  svgCanvas uid 264 headline headline body

def figCh10SimulationPipeline (ko : Bool) : String :=
  let legend := pickLang ko
    "Step through the simulation diagram — forward simulation, backward simulation, counterexample, and Theorem 10.5 (pipeline):"
    "시뮬레이션 그림 단계별 탐색 — 앞으로 시뮬레이션, 뒤로 시뮬레이션, 비결정성 반례, 정리의 사슬 10.5(pipeline):"
  traceChoices "ch10-sim-stepper" legend [
    ( pickLang ko "1 · Matches (10.1)" "1 · 대응 관계 (10.1)",
      simStageSvg ko 1
        (pickLang ko "Definition 10.1 (Matches k s R σ): Source-to-Machine Correspondence" "정의 10.1 (Matches k s R σ): 소스 결과와 기계 상태의 대응")
        .blue .slate .teal .slate
        "Evaluates ρ e R" "MStar ρ ... σ" "Matches k s R σ"
        (pickLang ko "ok m matches ⟨k, m :: s⟩ (continuation k & stack s intact!); error d matches fail(eval d) (no stack underflow!)."
                     "ok m은 ⟨k, m :: s⟩(후속 코드 k와 시작 스택 s 보존!)에, error d는 fail(eval d)(스택 부족 배제!)에 대응한다.")
        .blue ),
    ( pickLang ko "2 · Forward (10.2)" "2 · 앞으로 (10.2)",
      simStageSvg ko 2
        (pickLang ko "Theorem 10.2 (forward): Given Source Derivation, Build Machine Chain" "정리 10.2 (forward): 소스 유도(윗변)로부터 여러 걸음 사슬(아랫변) 구성")
        .blue .blue .teal .teal
        "Given: ρ ⊢ e ⇓ R" "∃ σ, MStar (constructed!)" "Matches k s R σ"
        (pickLang ko "Rule induction on Evaluates generalizing BOTH continuation k and saved stack s!"
                     "후속 코드 k와 시작 스택 s를 모두 일반화(generalizing k s)한 규칙 귀납으로 여러 걸음 사슬을 조립한다!")
        .teal ),
    ( pickLang ko "3 · Backward (10.3)" "3 · 뒤로 (10.3)",
      simStageSvg ko 3
        (pickLang ko "Theorem 10.3 (backward): Machine Determinism Inverts Forward Simulation" "정리 10.3 (backward): 기계 결정성이 앞으로 시뮬레이션을 뒤로 시뮬레이션으로 전환")
        .teal .slate .blue .blue
        "∃ R, ρ ⊢ e ⇓ R (derived!)" "Given: ⟨G(e), s⟩ →* σ ∧ Final σ" "Matches [] s R σ"
        (pickLang ko "eval_has_derivation + forward (k=[]) + MStar.final_unique forces observed σ to match eval ρ e!"
                     "전체성(3.3) + 앞으로 시뮬레이션(k=[]) + 최종 상태 유일성(9.9)을 결합해 관찰된 σ가 소스 유도와 일치함을 증명!")
        .blue ),
    ( pickLang ko "4 · FlipStep Bug" "4 · 비결정성 반례",
      simStageSvg ko 4
        (pickLang ko "Counterexample (§10.6.1): Nondeterministic Keep Breaks Backward Simulation" "반례 (§10.6.1): 비결정적 한 걸음(FlipStep.keep)이 뒤로 시뮬레이션을 깨뜨림")
        .amber .slate .coral .coral
        "T(x) only derives ok τ(A) (3×2)" "FlipStar reaches ⟨[], [A]⟩ (2×3!)" "Matches FAILS (2 ≠ 3)"
        (pickLang ko "Forward simulation STILL holds via Base, yet stray execution reaches [A] instead of [τ(A)]!"
                     "기존 경로 덕분에 앞으로 시뮬레이션은 유지되지만, 엉뚱한 최종 상태 ⟨[], [A]⟩가 생겨 뒤로 시뮬레이션은 거짓이 된다!")
        .coral ),
    ( pickLang ko "5 · Pipeline (10.5)" "5 · 정리의 사슬 (10.5)",
      simStageSvg ko 5
        (pickLang ko "Theorem 10.5 (pipeline): Fits Γ ρ + Γ ⊢ e : sh ⟹ Safe Optimized Execution" "정리 10.5 (pipeline): 모양 판단 + 최적화 + 코드 생성 + 작은걸음 실행의 사슬")
        .teal .teal .teal .teal
        "eval ρ e = ok m ∧ shape m = sh" "⟨G(opt e) ++ k, s⟩ →* ⟨k, m :: s⟩" "Matches k s (ok m)"
        (pickLang ko "opt_hasShape (8.9) → safety (8.6) → opt_equiv (5.3) → eval_has_derivation (3.3) → forward (10.2)!"
                     "모양 보존(8.9) → 안전성(8.6) → 의미 동치(5.3) → 유도 존재(3.3) → 앞으로 시뮬레이션(10.2)의 정리의 사슬!")
        .teal )
  ]

/-- Master dispatcher for all 11 chapter diagrams (`Ch00`–`Ch10`). -/
def renderChapterDiagram (diagramId : String) (ko : Bool := false) : Option String :=
  match diagramId with
  | "ch00-eval-vs-proof"       => some (figCh00EvalVsProof ko)
  | "ch01-syntax-transpose"    => some (figCh01SyntaxTranspose ko)
  | "ch02-left-first-error"    => some (figCh02LeftFirstError ko)
  | "ch03-eval-vs-derivation"  => some (figCh03EvalVsDerivation ko)
  | "ch04-context-congruence"  => some (figCh04ContextCongruence ko)
  | "ch05-bottom-up-opt"       => some (figCh05BottomUpOpt ko)
  | "ch06-stack-trace"         => some (figCh06StackTrace ko)
  | "ch07-compile-contract"    => some (figCh07CompileContract ko)
  | "ch08-static-shape-safety" => some (figCh08StaticShapeSafety ko)
  | "ch09-small-step-chain"    => some (figCh09SmallStepChain ko)
  | "ch10-simulation-pipeline" => some (figCh10SimulationPipeline ko)
  | _ => none

def chapterDiagramIds : List String := [
  "ch00-eval-vs-proof",
  "ch01-syntax-transpose",
  "ch02-left-first-error",
  "ch03-eval-vs-derivation",
  "ch04-context-congruence",
  "ch05-bottom-up-opt",
  "ch06-stack-trace",
  "ch07-compile-contract",
  "ch08-static-shape-safety",
  "ch09-small-step-chain",
  "ch10-simulation-pipeline"
]

end ToyJaxBook.Diagrams
