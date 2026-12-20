import SigmaWideEvaluate

/-! Two slopes recover a common denominator up to their difference. -/

namespace SigmaJoint
noncomputable section
open Filter Finset
open scoped Classical
variable {m d k i j : ℕ} {x y : ℚ}

def joint (x y : ℚ) := Nat.lcm x.den y.den

lemma joint_pos (x y : ℚ) : 0 < joint x y :=
  Nat.pos_of_ne_zero (Nat.lcm_ne_zero x.den_pos.ne' y.den_pos.ne')

def row (x y : ℚ) (i : ℕ) := x+(i:ℚ)*y

lemma multiple (i : ℕ) (x : ℚ) : ((i:ℚ)*x).den ∣ x.den := by
  simpa using Rat.mul_den_dvd (i:ℚ) x

lemma quotient (i : ℕ) (h : 0 < i) (y : ℚ) : (y/i).den ∣ i*y.den := by
  rw [div_eq_mul_inv,mul_comm]
  have e := Rat.mul_den_dvd (i:ℚ)⁻¹ y
  rw [Rat.den_inv_of_ne_zero (by exact_mod_cast h.ne')] at e
  simpa using e

lemma two (x y : ℚ) (s : i < j) :
    joint x y ∣ (j-i)*joint (row x y i) (row x y j) := by
  have p : 0 < j-i := Nat.sub_pos_of_lt s
  have n : ((j-i:ℕ):ℚ)≠0 := by exact_mod_cast p.ne'
  have t : (row x y j-row x y i)/(j-i:ℕ)=y := by
    apply (div_eq_iff n).mpr
    rw [Nat.cast_sub s.le]
    unfold row
    ring
  have a : y.den ∣ (j-i)*joint (row x y i) (row x y j) := by
    nth_rw 1 [←t]
    apply (quotient _ p _).trans
    exact mul_dvd_mul_left _ ((Rat.sub_den_dvd_lcm _ _).trans (by
      rw [Nat.lcm_comm];exact dvd_rfl))
  apply Nat.lcm_dvd _ a
  have r : row x y i-(i:ℚ)*y=x := add_sub_cancel_right _ _
  nth_rw 1 [←r]
  exact (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd
    (dvd_mul_of_dvd_right (Nat.dvd_lcm_left _ _) _) ((multiple i _).trans a))

#print axioms joint_pos
#print axioms two
end
end SigmaJoint
