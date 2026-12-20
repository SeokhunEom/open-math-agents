import SigmaKeelUnit

/-! The relative leading gain for a geometric sum of length k plus one costs at most k units. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}

lemma pos_factor (h : (L:ℤ)< eval t Q) : Q≠0 := by
  intro e
  rw [e,eval_zero] at h
  omega

lemma geom_pos (h : (L:ℤ)< eval t Q) (k : ℕ) : 1≤ eval t (geom Q k) := by
  induction k with
  | zero => simp [geom]
  | succ k ih =>
    rw [geom,eval_add,eval_mul,eval_one]
    exact le_add_of_nonneg_left (mul_nonneg (by omega) (by omega))

lemma geom_gain (h : (L:ℤ)< eval t Q) (k : ℕ) :
    Gain L k (Q^k) (geom Q k) (0< k → 0< Q.natDegree) := by
  induction k with
  | zero =>
    rw [pow_zero,geom]
    exact Gain.self one_ne_zero (by omega)
  | succ k ih =>
    have p : (L:ℤ)< eval t (Q*geom Q k) := by
      rw [eval_mul]
      exact h.trans_le (le_mul_of_one_le_right (by omega) (geom_pos h k))
    have b := (Gain.self (L:=L) (k:=0) (pos_factor h) trivial).mul ih
    rw [pow_succ',geom]
    refine (b.trans (add_unit p)).weaken (by omega) ?_
    rintro ⟨⟨_,e⟩,d⟩ _
    by_cases j : k=0
    · simpa [j,geom] using d
    exact e (Nat.pos_of_ne_zero j)

#print axioms pos_factor
#print axioms geom_pos
#print axioms geom_gain
end
end SigmaKeel
