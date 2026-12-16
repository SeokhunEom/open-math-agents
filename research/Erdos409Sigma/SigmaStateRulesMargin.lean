import SigmaStateRulesEquations

/-! The first two rows meet the determinant-saving margin. -/

namespace SigmaStateRules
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

open SigmaSaving (Margin range_margin chain_run entries)

lemma margin {N : ℕ} {a q : ℕ → ℕ} (b : 256 ≤ N) (s : Chain N 2 a q)
    (h : a 0^9 ≤ N^10 ∧ q 0^9 ≤ N^10) : Margin 2 2 N q a := by
  apply range_margin (chain_run (by decide) b s)
  apply (Nat.pow_le_pow_iff_left (by decide : 9 ≠ 0)).mp
  change ((a 0*q 0^2)^2*N)^9 ≤ (N^8)^9
  calc
    _ = (a 0^9*(q 0^9)^2)^2*N^9 := by ring
    _ ≤ (N^10*(N^10)^2)^2*N^9 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
        (Nat.mul_le_mul h.1 (Nat.pow_le_pow_left h.2 _)) _)
    _ = N^69 := by ring
    _ ≤ N^(8*9) := Nat.pow_le_pow_right (by omega) (by decide)
    _ = _ := pow_mul ..

lemma entries_eq (a q : ℕ → ℕ) : entries 2 q a = input (a 0) (q 0) (q 1) := by
  funext i
  rcases i with _|j
  · rfl
  fin_cases j <;> rfl

#print axioms margin
#print axioms entries_eq
end
end SigmaStateRules
