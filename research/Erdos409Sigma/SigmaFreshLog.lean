import SigmaFreshCaps

/-! Convert the power bounds into the logarithmic quartic cap on every chosen level. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

open Real (log)

lemma scale {ε : ℝ} (h : 2/ε<(k:ℝ)) (g : 0<ε)
    (p : 0<n) (r : 0<a₁) (s : 0<q₁) (z : (a₁*q₁^2)^k≤n^(4*k+2)) :
    log (a₁:ℝ)+2*log (q₁:ℝ)-4*log (n:ℝ) ≤ ε*log (n:ℝ) := by
  have kp : (0:ℝ)<k := lt_trans (by positivity) h
  have b : 0≤log (n:ℝ) := Real.log_nonneg (by exact_mod_cast p)
  have t := SigmaUltralog.log_le_nat (pow_pos (Nat.mul_pos r (pow_pos s 2)) k) z
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow] at t
  push_cast at t
  apply le_of_mul_le_mul_left _ kp
  linarith only [t,mul_le_mul_of_nonneg_right ((div_lt_iff₀ g).mp h).le b]

#print axioms scale
end
end SigmaFresh
