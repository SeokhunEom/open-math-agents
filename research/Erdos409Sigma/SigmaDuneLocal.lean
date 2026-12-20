import SigmaDuneCharts

/-! An integer costs at most its order at a finite place. Only the Archimedean term remains outside the selected primes. -/

namespace SigmaDune
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta SigmaUltralog ArithmeticJacobian
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaLookup (rate rate_top)
open SigmaDouble (Band Rule)
variable {J I A : Type} {a q r M n k K d w : ℕ} {v : Place ℚ}
variable {p b : Place ℚ → ℝ} {ε C B : ℝ}
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {h : ℕ → Place ℚ → ℝ}
open SigmaRank (ld)
open SigmaIncline (Admits)
variable {f g : J → ℚ} {F : Type} [Field F]
open SigmaGenericPair (variableAt)
variable {T Q : ℕ → ℕ} {Y Z : J → U u}
open SigmaSum

lemma seed (m : 0< M) (s : 0< a) (t : ¬hit M v) :
    -arch v (log (a:ℝ)-log M)≤ log (v.abv ((M:ℚ)/a))-fee (a:ℚ) v := by
  cases v with
  | inf v =>
    have z : fee (a:ℚ) (.inf v)=0 := le_antisymm (penalty_le ..) (fee_nn ..)
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),z,sub_zero,real_log,
      Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Real.log_div (by positivity) (by positivity)]
    linarith
  | fin v =>
    have e : v.abv (M:ℚ)=1 := not_not.mp t
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro k; cases k)),neg_zero]
    exact SigmaExcess.initial v s e

lemma shift (s : 0< w) (e : hit M v) : 0≤ log (v.abv (1/(w:ℚ)))-fee (w:ℚ) v := by
  cases v with
  | inf _ => exact False.elim e
  | fin v =>
    have j := SigmaExcess.initial v (r:=1) s (by simp)
    rw [Nat.cast_one] at j
    exact j

#print axioms seed
#print axioms shift
end
end SigmaDune
