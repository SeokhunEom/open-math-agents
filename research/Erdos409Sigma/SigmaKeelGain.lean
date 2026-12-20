import SigmaBayComposition

/-! Record the relative change of the leading coefficient, including the condition for equality. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}

structure Rate (L k : ℕ) (r : ℚ) : Prop where
  lo : 1≤ r
  hi : r*((L:ℚ)-k)≤ L

lemma Rate.add (a : Rate L k r) (b : Rate L j s) : Rate L (k+j) (r*s) := by
  refine ⟨one_le_mul_of_one_le_of_one_le a.lo b.lo,?_⟩
  have t : s*((L:ℚ)-(k+j:ℕ))≤(L:ℚ)-k := by
    push_cast
    nlinarith only [b.hi,mul_le_mul_of_nonneg_right b.lo (Nat.cast_nonneg (α:=ℚ) k)]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left t (zero_le_one.trans a.lo)).trans a.hi

structure Gain (L k : ℕ) (P Q : ℤ[X]) (U : Prop) : Prop where
  start : P≠0
  finish : Q≠0
  degree : Q.natDegree=P.natDegree
  ratio : ∃ r : ℚ,Rate L k r ∧ (Q.leadingCoeff:ℚ)=P.leadingCoeff*r ∧ (r=1 → U)

lemma Gain.self (e : P≠0) (a : U) : Gain L k P P U := by
  refine ⟨e,e,rfl,1,⟨le_rfl,?_⟩,mul_one _ |>.symm,fun _ => a⟩
  rw [one_mul]
  exact sub_le_self _ (Nat.cast_nonneg _)

lemma Gain.weaken (h : Gain L k P Q U) (e : k≤ j) (f : U → V) : Gain L j P Q V := by
  obtain ⟨r,a,b,c⟩ := h.ratio
  refine ⟨h.start,h.finish,h.degree,r,⟨a.lo,?_⟩,b,fun t => f (c t)⟩
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (Nat.cast_le.mpr e) _)
    (zero_le_one.trans a.lo)).trans a.hi

#print axioms Rate.add
#print axioms Gain
#print axioms Gain.self
#print axioms Gain.weaken
end
end SigmaKeel
