import SigmaAffineEstimate
import SigmaAffineModulus

/-! The residue error is smaller than the full square modulus even at the quintic height cap. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000

lemma error_est (t : ∀ i,Size R 512 (f i)) (k : Size R 512 x) (h : R^2048 ≤ q)
    (a₀ : 0 ≤ a) (a₃ : a ≤ q^3) :
    R^12 * |(cubic f).eval q-x*a| < q^4 := by
  have p : 1 ≤ q := (one_le_pow₀ k.lo).trans h
  have b : |x*a| ≤ R^512*q^3 := by
    rw [abs_mul,abs_of_nonneg a₀]
    exact mul_le_mul k.bound a₃ a₀ ((abs_nonneg _).trans k.bound)
  have e : |(cubic f).eval q-x*a| ≤ 5*(R^512*q^3) := by
    rw [sub_eq_add_neg]
    apply (abs_add_le ..).trans
    rw [abs_neg]
    exact (add_le_add (full_est t p) b).trans_eq (by ring)
  have g : 5*R^524 < q := by
    apply lt_of_le_of_lt _ (high k.big h (by decide : 525 < 2048))
    rw [pow_succ' R 524]
    exact mul_le_mul_of_nonneg_right (by have := k.big;omega) (pow_nonneg k.pos.le _)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left e (pow_nonneg k.pos.le _))
  rw [show R^12*(5*(R^512*q^3))=5*R^524*q^3 by rw [show 524=12+512 by decide,pow_add];ring,
    pow_succ' q 3]
  exact mul_lt_mul_of_pos_right g (by positivity)

lemma exact_step (p : Link e R q r) (l : Link h R r s)
    (i : Row q a r b) (j : Row r b s c)
    (t : Pencil R (front e h) (back e h) (tail e h) x f g)
    (z : R^2048 ≤ q) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (a₀ : 0 ≤ a) (a₃ : a ≤ q^3) (cp : IsCoprime ((r*s)^2) (tri q*tri r)) :
    (cubic f).eval q=x*a := by
  have d := residue p l i j t
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_abs_lt_dvd (cp.dvd_mul_left_iff.mp (Dvd.intro _ d.symm))
  apply lt_of_mul_lt_mul_left _ (pow_nonneg t.hx.pos.le 12)
  exact (error_est t.hf t.hx z a₀ a₃).trans_le
    (scale p l ((one_le_pow₀ t.hx.lo).trans z) hr hs)

#print axioms error_est
#print axioms exact_step
end
end SigmaAffineLift
