import Redesign03.Core

/-!
# 3장의 긴 보조 증명 (동반 파일)

본문은 이 파일의 정리 진술만 싣고 증명은 여기에 둔다. 본문에서 처음 쓰지 않는 전술(`constructor`, `obtain`,
`rintro`, `rcases`)이 나온다. 각 전술의 역할은 줄 끝 주석에 적었다.
-/

namespace Redesign03

open Chapter02 (Expr)

-- book:rewrites_iff_ctx
theorem rewrites_iff_ctx {u v : Expr} :
    Rewrites u v ↔ ∃ (C : Ctx) (d : Expr),
      u = plug C (.trans (.trans d)) ∧ v = plug C d := by
  constructor  -- ↔를 두 방향으로 가른다
  · intro h
    induction h with
    | pair d => exact ⟨.hole, d, rfl, rfl⟩
    | inT _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih  -- ∃와 ∧를 풀어 문맥과 식을 꺼낸다
      exact ⟨.trans C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inL r _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih  -- ∃와 ∧를 풀어 문맥과 식을 꺼낸다
      exact ⟨.addL C r, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
    | inR l _ ih =>
      obtain ⟨C, d, hu, hv⟩ := ih  -- ∃와 ∧를 풀어 문맥과 식을 꺼낸다
      exact ⟨.addR l C, d, by rw [hu]; rfl, by rw [hv]; rfl⟩
  · rintro ⟨C, d, rfl, rfl⟩  -- 도입과 풀기를 한 번에, 등식은 대입으로 없앤다
    induction C with
    | hole => exact .pair d
    | trans c ih => exact .inT ih
    | addL c r ih => exact .inL r ih
    | addR l c ih => exact .inR l ih
-- book:end

-- book:three_unique
theorem three_unique (v : Expr)
    (h : Rewrites (.trans (.trans (.trans (.var "x")))) v) : v = .trans (.var "x") := by
  -- rcases: 선언 명제(∨)와 존재(∃)를 한 번에 가르고 풀어 쓴다
  rcases rewrites_trans_inv h with ⟨d, hd, rfl⟩ | ⟨w, rfl, h₁⟩
  · cases hd; rfl
  · rcases rewrites_trans_inv h₁ with ⟨d, hd, rfl⟩ | ⟨w₂, rfl, h₂⟩
    · cases hd; rfl
    · rcases rewrites_trans_inv h₂ with ⟨d, hd, rfl⟩ | ⟨w₃, rfl, h₃⟩
      · cases hd
      · exact (leaf_stuck _ _ h₃).elim
-- book:end

end Redesign03
