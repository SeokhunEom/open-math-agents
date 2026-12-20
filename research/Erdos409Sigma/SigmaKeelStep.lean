import SigmaKeelGeom

/-! The leading coefficient of any positive-degree state has gain at most five units per transition. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}

lemma part_gain (q : (L:ℤ)< eval t Q) (r : R=1 ∨ (L:ℤ)< eval t R) :
    Gain L 4 ((Q*R)^2) (part Q R) (0< Q.natDegree ∧ (R=1 ∨ 0< R.natDegree)) := by
  unfold part
  split
  next h =>
    rw [h,mul_one]
    exact (geom_gain q 2).weaken (by decide) fun e => ⟨e (by decide),.inl rfl⟩
  next h =>
    split
    next y =>
      rw [←y,←sq,←pow_mul]
      exact (geom_gain q 4).weaken le_rfl fun e => ⟨e (by decide),.inr (e (by decide))⟩
    rw [mul_pow]
    exact ((geom_gain q 2).mul (geom_gain (r.resolve_left h) 2)).weaken le_rfl
      fun e => ⟨e.1 (by decide),.inr (e.2 (by decide))⟩

theorem step_gain (a : (L:ℤ)< eval t A) (q : (L:ℤ)< eval t Q)
    (r : R=1 ∨ (L:ℤ)< eval t R) (v : 0<(input A Q R).natDegree) :
    Gain L 5 (input A Q R) (output A Q R)
      (0< A.natDegree ∧ 0< Q.natDegree ∧ (R=1 ∨ 0< R.natDegree)) :=
  ((add_unit a).mul (part_gain q r)).minus v

#print axioms part_gain
#print axioms step_gain
end
end SigmaKeel
