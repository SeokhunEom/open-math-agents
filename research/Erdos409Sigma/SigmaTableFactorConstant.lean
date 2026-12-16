import SigmaTrackGrowthOrbit

/-! A nonnegative integer on a bounded small table lies in the constant field. -/

namespace SigmaTableFactor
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
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}

lemma constant (l : Tendsto N u atTop) (s : listed u N a) :
    variableAt u a ∈ constants l := by
  obtain ⟨h,m,e⟩ := s
  refine ⟨?_,read_mk.mpr (h.map fun j => (j:ℚ))⟩
  apply mk_mem_bddHeight.mpr
  refine ⟨(m:ℝ),?_⟩
  filter_upwards [e,l.eventually (eventually_ge_atTop 1)] with i w b
  change height (a i:ℚ) ≤ (m:ℝ)*log (N i)
  rw [←Real.log_pow,←Nat.cast_pow]
  by_cases g : a i=0
  · rw [g,Nat.cast_zero,height_zero]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_pow m _ b)
  rw [log_nat g]
  exact Real.log_le_log (by positivity) (by exact_mod_cast w)

#print axioms constant
end
end SigmaTableFactor
