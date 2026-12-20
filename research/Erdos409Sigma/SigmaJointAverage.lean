import SigmaJointPair
import SigmaJointProduct

/-! Consecutive integer slopes detect the common denominator on average. -/

namespace SigmaJoint
noncomputable section
open Filter Finset
open scoped Classical
variable {m d k i j : ℕ} {x y : ℚ}

open Real (log)

lemma factorial (x y : ℚ) (m : ℕ) :
    joint x y ^ m ∣ (Nat.factorial m)^m * ∏ i ∈ range (m+1), (row x y i).den := by
  apply product m (fun i => (row x y i).den) (joint_pos _ _).ne' (Nat.factorial_pos _).ne'
    (fun i => Rat.den_pos _ |>.ne')
  have z (i j : ℕ) (t : j < m+1) (v : i<j) :
      joint x y ∣ Nat.factorial m * Nat.lcm (row x y i).den (row x y j).den :=
    (two x y v).trans (mul_dvd_mul_right (Nat.dvd_factorial (Nat.sub_pos_of_lt v) (by omega)) _)
  intro i j a b c
  rcases c.lt_or_gt with s|s
  · exact z i j b s
  rw [Nat.lcm_comm]
  exact z j i a s

lemma average (x y : ℚ) (m : ℕ) (C : ℝ)
    (h : ∀ i ∈ range (m+1), log (row x y i).den ≤ C) :
    (m:ℝ)*log (joint x y) ≤ (m:ℝ)*log (Nat.factorial m)+(m+1:ℝ)*C := by
  have n (i : ℕ) : 0 < (row x y i).den := Rat.den_pos _
  have p := mul_pos (pow_pos (Nat.factorial_pos m) m)
    (prod_pos (s:=range (m+1)) (fun i _ => n i))
  have t := Real.log_le_log (show 0 < ((joint x y^m:ℕ):ℝ) by
    exact_mod_cast pow_pos (joint_pos x y) m) (show ((joint x y^m:ℕ):ℝ) ≤ _ by
      exact Nat.cast_le.mpr (Nat.le_of_dvd p (factorial x y m)))
  push_cast at t
  rw [Real.log_mul (by positivity)
      (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (n i).ne'),
    Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (n i).ne'),Real.log_pow,Real.log_pow] at t
  have g := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at g
  exact t.trans (add_le_add_right g _)

#print axioms factorial
#print axioms average
end
end SigmaJoint
