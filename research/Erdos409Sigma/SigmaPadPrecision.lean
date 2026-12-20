import SigmaPadBound

/-! Control high coefficients and certify all bounded initial rows. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}

variable {P : I → Fin (m+1) → ℚ}

open SigmaCoarse (one_le positive power)

omit [Fintype I] in
lemma damp (h : Box p (J n) ((p:ℚ)^k)) (t : m< n) :
    Box p (weight ((p:ℚ)^(k+k)) J n) (((p:ℚ)^cost m k)⁻¹) := by
  intro i
  have a : (p:ℚ)^k*(p:ℚ)^cost m k≤(p:ℚ)^((k+k)*n) := by
    rw [←pow_add,cost]
    apply pow_le_pow_right₀ (one_le p)
    have q := Nat.mul_le_mul_left (k+k) t
    rw [Nat.mul_succ] at q
    omega
  rw [weight,Pi.smul_apply,smul_eq_mul,←pow_mul,padicNorm.mul,power,inv_mul_eq_div,
    ←one_div,div_le_div_iff₀ (positive _ _) (positive _ _),one_mul]
  exact (mul_le_mul_of_nonneg_right (h i) (positive _ _).le).trans a

lemma Left.precision (h : Left p P J) (b : ∀ i,Box p (P i) ((p:ℚ)^k))
    (a : ∀ n ≤ 3*m,Box p (J n) ((p:ℚ)^k)) :
    Precision p m (weight ((p:ℚ)^(k+k)) J) ((p:ℚ)^cost m k) :=
  ⟨one_le_pow₀ (one_le p),fun _ _ => h.short b,fun n t s => damp (a n s) t⟩

lemma start (s : Box p e ((p:ℚ)^k)) (g : padicNorm p (form e (J 0))≤1)
    (a : ∀ n ≤ 3*m,Box p (J n) ((p:ℚ)^k)) :
    Test p m (weight ((p:ℚ)^(k+k)) J) e := by
  intro n t
  rcases Nat.eq_zero_or_pos n with h|h
  · rw [h,coeff,weight_zero]; exact g
  have w := damp (a n (by omega)) h
  have d : cost 0 k=k := by simp [cost]
  rw [d] at w
  exact (box_form s w (positive _ _).le (inv_pos.mpr (positive _ _)).le).trans
    (mul_inv_cancel₀ (positive _ _).ne').le

#print axioms damp
#print axioms Left.precision
#print axioms start
end
end SigmaPad
