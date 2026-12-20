import SigmaFoamTerms

/-! All coefficients inherit subpower denominators from a single regular evaluation at the broad parameter. -/

namespace SigmaFoam
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaGale (Axis AtMost evaluates)
open SigmaDenominators (regular mem_regular nat_mem)
open SigmaHeavy (Rough)
open SigmaIntegralPaths (Whole Models)
open Polynomial
variable {u : Ultrafilter ℕ} {V a q r x b m y z : ℕ → ℕ} {l : Tendsto V u atTop}
variable {P : Derivation ℚ (U u) (U u)}
variable {f : Polynomial (constantField l)} {W : U u} {k n d : ℕ}
variable {F G H : ℕ → ℚ[X]} {J : ℕ → ℤ[X]}

theorem regular_coeff (h : Axis l a P) (e : aeval (N u a) f∈regular l) :
    ∀ j,coeff f j∈regular l := by
  induction m : f.natDegree using Nat.strong_induction_on generalizing f with
  | h k ih =>
    have b : ∀ j,coeff f (j+1)∈regular l := by
      by_cases c : k=0
      · intro j
        rw [coeff,coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree< j+1),map_zero]
        exact zero_mem _
      have q : aeval (N u a) (derivative f)∈regular l := by
        rw [←h.chain]
        by_cases n : P (aeval (N u a) f)=0
        · rw [n];exact zero_mem _
        exact (h.drop (evaluates l a f) n e).1
      exact prior (ih _ (by rw [natDegree_derivative,m];omega) q rfl)
    rintro (_|j)
    · exact recover_zero e b
    exact b j

#print axioms regular_coeff
end
end SigmaFoam
