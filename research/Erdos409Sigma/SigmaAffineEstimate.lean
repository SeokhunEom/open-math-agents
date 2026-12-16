import SigmaAffineTable

/-! Bounds on the cubic and on its quadratic part at any integer at least one. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
set_option exponentiation.threshold 5000

lemma limb {M : ℤ} (u : |x| ≤ M) (p : 1 ≤ q) (w : j ≤ k) :
    |x*q^j| ≤ M*q^k := by
  rw [abs_mul,abs_of_nonneg (pow_nonneg (by omega : 0 ≤ q) _)]
  exact mul_le_mul u (pow_le_pow_right₀ p w) (by positivity) ((abs_nonneg _).trans u)

def low (f : Fin 4 → ℤ) (q : ℤ) := f 0+f 1*q+f 2*q^2

lemma low_est (t : ∀ i,Size R j (f i)) (p : 1 ≤ q) (w : 2 ≤ k) :
    |low f q| ≤ 3*(R^j*q^k) := by
  have a : |f 0| ≤ R^j*q^k := by simpa using limb (t 0).bound p (Nat.zero_le k)
  have b : |f 1*q| ≤ R^j*q^k := by simpa using limb (t 1).bound p (by omega : 1 ≤ k)
  have c := limb (t 2).bound p w
  unfold low
  apply (abs_add_le ..).trans
  exact (add_le_add ((abs_add_le ..).trans (add_le_add a b)) c).trans_eq (by ring)

lemma full_est (t : ∀ i,Size R j (f i)) (p : 1 ≤ q) :
    |(cubic f).eval q| ≤ 4*(R^j*q^3) := by
  rw [eval_cubic]
  apply (abs_add_le ..).trans
  exact (add_le_add (low_est t p (by decide : 2 ≤ 3))
    (limb (t 3).bound p (le_refl 3))).trans_eq (by ring)

lemma high (b : 8 ≤ R) (h : R^2048 ≤ q) (g : k < 2048) :
    R^k < q := (pow_lt_pow_right₀ (by omega : 1 < R) g).trans_le h

#print axioms limb
#print axioms low_est
#print axioms full_est
#print axioms high
end
end SigmaAffineLift
