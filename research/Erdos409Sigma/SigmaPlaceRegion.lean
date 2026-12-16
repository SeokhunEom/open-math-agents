import SigmaPlaceRamified

/-! Two prime transitions give the necessary margin below a cofactor product of exponent ten thirds. -/

namespace SigmaPlace
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

def region (N : ℕ) (a q : ℕ → ℕ) :=
  Chain N 2 a q ∧ a 0^3 ≤ N^5 ∧ q 0^3 ≤ N^5 ∧ (a 0*a 1)^3 ≤ N^10

lemma power (h : region n a q) : (a 0*q 0)^3 ≤ n^5*q 1^3 := by
  have e := (SigmaDense.grows h.1 (by decide : 0<1) (by decide)).le
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ = (a 0*(a 0*q 0^2))^3 := by ring
    _ ≤ (a 0*(a 1*q 1^2))^3 := by gcongr
    _ = (a 0*a 1)^3*(q 1^3)^2 := by ring
    _ ≤ n^10*(q 1^3)^2 := Nat.mul_le_mul_right _ h.2.2.2
    _ = (n^5*q 1^3)^2 := by ring

lemma region.margin (h : region n a q) (j : 256≤n) : SigmaSaving.Margin 2 3 n q a := by
  have y := (h.1.1 2 (by decide)).2.2.2.2.2.2.1.le
  refine ⟨SigmaSaving.chain_run (by decide) j h.1,?_⟩
  rw [Fin.prod_univ_two]
  change (a 0*q 0^2)^3*n ≤ (n*q 0*(q 1*q 2))^3
  calc
    _ = (a 0*q 0)^3*q 0^3*n := by ring
    _ ≤ (n^5*q 1^3)*q 0^3*n := by gcongr;exact power h
    _ = (n*q 0*(q 1*n))^3 := by ring
    _ ≤ _ := by gcongr

lemma region.room (h : region n a q) :
    log (a 0)+log (q 0)-log (q 1) ≤ 5*log n/3 := by
  have e := SigmaTables.step h.1
  have a₀ := e.src.ap.pos
  have q₀ := e.src.qp.pos
  have r₀ := e.dst.qp.pos
  have p := e.src.scale
  have t := log_le_nat (pow_pos (Nat.mul_pos a₀ q₀) 3) (power h)
  push_cast at t
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at t
  push_cast at t
  linarith only [t]

#print axioms power
#print axioms region.margin
#print axioms region.room
end
end SigmaPlace
