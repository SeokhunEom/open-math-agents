import SigmaOffsetHigh

/-! Any positive common bound for the first four inputs is a strict bound. No bound is imposed on the fifth polynomial. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}
variable {t : Delta} {w₀ w₁ w₂ w₃ : ℚ}

lemma strict (e : Jump u v w₀) (f : Jump v g w₁) (j : Jump g h w₂) (k : Jump h t w₃)
    (p : 0 < M) (a : Bounds M u) (b : Bounds M v) (c : Bounds M g) (d : Bounds M h) :
    u.mass < M ∧ v.mass < M ∧ g.mass < M ∧ h.mass < M := by
  have l := e.low_b p a b
  have m := f.low_b p b c
  have n := j.low_b p c d
  have x := e.pair p a b m
  have y := f.pair p b c n
  have s := (e.forward p b l x).2
  have u₁ : Low M v.d := by simpa only [add_sub_cancel_left] using y.sub s
  have u₀ : Low M u.d := e.top.symm ▸ u₁
  have c₀ : Low M u.c := by simpa using x.sub u₀
  have c₂ := (f.forward p c m y).2
  have u₂ : Low M g.d := f.top ▸ u₁
  have u₃ : Low M h.d := j.top ▸ u₂
  have z := j.forward p d n (c₂.add u₂)
  exact ⟨mass_lt (e.low_a p a) l c₀ u₀,mass_lt (f.low_a p b) m s u₁,
    mass_lt (j.low_a p c) n c₂ u₂,mass_lt (k.low_a p d) z.1 z.2 u₃⟩

theorem four (e : Jump u v w₀) (f : Jump v g w₁) (j : Jump g h w₂) (k : Jump h t w₃)
    (x : ℚ) : u.val x = -x := by
  let l := max (max u.mass v.mass) (max g.mass h.mass)
  have m : max (max u.mass v.mass) (max g.mass h.mass) ≤ l := le_rfl
  simp only [max_le_iff] at m
  apply mass_zero (le_trans m.1.1 _) x
  by_contra! p
  obtain ⟨a,b,c,d⟩ := strict e f j k p (bounds m.1.1) (bounds m.1.2)
    (bounds m.2.1) (bounds m.2.2)
  exact lt_irrefl l (max_lt (max_lt a b) (max_lt c d))

#print axioms strict
#print axioms four
end
end SigmaOffset
