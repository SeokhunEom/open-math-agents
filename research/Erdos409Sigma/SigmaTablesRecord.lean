import SigmaTablesScale

/-! The prime record has polynomial height, and its first coordinate recovers the original product. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}

abbrev atIndex (Q : ℕ → ℕ → ℕ) (j : ℕ) := fun i => Q i j

abbrev record (Q A : ℕ → ℕ → ℕ) (m : ℕ) := fun i => entries m (Q i) (A i)

lemma capped (h : ∀ᶠ i in u,Margin m D (N i) (Q i) (A i))
    (l : Tendsto N u atTop) (j : Option (Fin m)) :
    coords u (record Q A m) j∈small (rate_top l) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨(5:ℕ),?_⟩
  filter_upwards [h] with i hi
  have p : 0<entries m (Q i) (A i) j := by
    cases j with
    | none => exact hi.1.first
    | some s => exact (hi.1.range s).1
  change height (entries m (Q i) (A i) j:ℚ) ≤ ((5:ℕ):ℝ)*log (N i)
  rw [log_nat p.ne',←Real.log_pow,←Nat.cast_pow]
  exact log_le_nat p (SigmaSaving.entries_cap hi.1 j)

lemma base (Q A : ℕ → ℕ → ℕ) (u : Ultrafilter ℕ) :
    coords u (record Q A 2) none =
      variableAt u (atIndex A 0)*(variableAt u (atIndex Q 0))^2 := by
  rw [coords,variableAt,variableAt,variableAt,←map_pow,←map_mul]
  congr 1
  ext i
  simp only [record,entries,atIndex,Pi.mul_apply,Pi.pow_apply,Nat.cast_mul,Nat.cast_pow]

#print axioms capped
#print axioms base
end
end SigmaTables
