import SigmaPackBoxWidth

/-! Elementary denominator bounds for the rational evaluations. -/

namespace SigmaClean
noncomputable section
open SigmaPackBox
variable {K B q r D a n : ℕ} {x y t X Y : ℚ}

lemma product (x y : ℚ) : (x*y).den ≤ x.den*y.den :=
  Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.mul_den_dvd _ _)

lemma sum (x y : ℚ) : (x+y).den ≤ x.den*y.den :=
  Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.add_den_dvd _ _)

lemma difference (x y : ℚ) : (x-y).den ≤ x.den*y.den :=
  Nat.le_of_dvd (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.sub_den_dvd _ _)

lemma slope (a : x.den ≤ K) (b : y.den ≤ K) (j : ℕ) : (x+(j:ℚ)*y).den ≤ K^2 := by
  rw [sq]
  exact (sum _ _).trans (Nat.mul_le_mul a ((Nat.le_of_dvd (Rat.den_pos _)
    (SigmaJoint.multiple j y)).trans b))

lemma remove (b : q.Coprime t.den) (h : 0 < q) (a : (t*q).den ≤ K) : t.den ≤ K := by
  have v := SigmaJoint.quotient q h (t*q)
  rw [mul_div_cancel_right₀ _ (show (q:ℚ)≠0 from by exact_mod_cast h.ne')] at v
  exact (Nat.le_of_dvd (Rat.den_pos _) (b.symm.dvd_of_dvd_mul_left v)).trans a

lemma cancel (z : y ≠ 0) (a : r.Coprime ((y⁻¹).den)) (b : X*y=((D*r:ℕ):ℚ))
    (c : X.den ≤ K) (p : 0 < D) :
    |y| ≤ ((D*K:ℕ):ℚ) := by
  rw [Rat.den_inv_of_ne_zero z] at a
  have v := SigmaAlternate.integer b
  rw [mul_comm D r,mul_assoc r,←mul_assoc D] at v
  have w := y.reduced.dvd_of_dvd_mul_right (a.symm.dvd_of_dvd_mul_left v)
  have h := (Nat.le_of_dvd (Nat.mul_pos p (Rat.den_pos _)) w).trans (Nat.mul_le_mul_left D c)
  have e : |(y.num:ℚ)| ≤ ((D*K:ℕ):ℚ) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast h
  rw [←Rat.mul_den_eq_num,abs_mul] at e
  exact (le_mul_of_one_le_right (abs_nonneg y)
    ((show (1:ℚ) ≤ y.den by exact_mod_cast y.den_pos).trans (le_abs_self _))).trans e

#print axioms product
#print axioms sum
#print axioms difference
#print axioms slope
#print axioms remove
#print axioms cancel
end
end SigmaClean
