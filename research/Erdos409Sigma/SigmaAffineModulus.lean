import SigmaAffineValues

/-! A small affine link bounds the ratio from below. Two links retain a fourth power in the combined modulus. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change

lemma left_bound (p : Link e R q r) (hr : 1 ≤ r) : q ≤ R^2*r := by
  have h : 1 ≤ |e.u| := by have := abs_pos.mpr p.u0;omega
  have m : |e.d| ≤ R := by simpa using p.den.bound
  have u : |e.v| ≤ R := by simpa using p.add.bound
  have t := p.add.big
  calc
    q ≤ |q| := le_abs_self _
    _ ≤ |e.u| * |q| := le_mul_of_one_le_left (abs_nonneg _) h
    _ = |e.d*r-e.v| := by rw [p.eq,add_sub_cancel_right,abs_mul]
    _ ≤ |e.d*r| + |e.v| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e.d*r) (-e.v)
    _ ≤ R*r+R := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ r)]
      exact add_le_add (mul_le_mul_of_nonneg_right m (by omega)) u
    _ ≤ R*r+R*r := add_le_add le_rfl (le_mul_of_one_le_right (by omega) hr)
    _ ≤ R^2*r := by rw [←add_mul];exact mul_le_mul_of_nonneg_right (by nlinarith) (by omega)

lemma scale (p : Link e R q r) (l : Link h R r s)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    q^4 ≤ R^12*(r*s)^2 := by
  have t : q ≤ R^2*(R^2*s) :=
    (left_bound p hr).trans (mul_le_mul_of_nonneg_left (left_bound l hs) (sq_nonneg _))
  calc
    q^4 = (q*q)^2 := by ring
    _ ≤ ((R^2*r)*(R^2*(R^2*s)))^2 := pow_le_pow_left₀ (by positivity)
      (mul_le_mul (left_bound p hr) t (by omega) (by positivity)) _
    _ = R^12*(r*s)^2 := by ring

#print axioms left_bound
#print axioms scale
end
end SigmaAffineLift
