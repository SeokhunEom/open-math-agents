import SigmaDoubleParameters

/-! Polynomial height survives refinement and any finite list of constants gives a subpower label. -/

namespace SigmaDouble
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
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}

lemma nat_small (l : Tendsto N u atTop) (h : ∀ᶠ i in u,a i≤N i^k) :
    variableAt u a∈small (rate_top l) := by
  apply mk_mem_bddHeight.mpr
  refine ⟨k,?_⟩
  filter_upwards [h,l.eventually (eventually_gt_atTop 0)] with i hi p
  change height (a i:ℚ)≤(k:ℝ)*log (N i)
  rw [height_log,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,←Real.log_pow,←Nat.cast_pow]
  exact log_le_nat (by omega) (max_le hi (pow_pos p _))

lemma along_map (g : Tendsto f v u) (h : X∈small (rate_top l)) :
    pull g X∈small (rate_top (l.comp g)) := by
  have e : pull g X=liftQ v (X.rep ∘ f) := by
    rw [←SigmaCopies.pull_mk,mk_rep]
  rw [e]
  obtain ⟨C,p⟩ := mem_bddHeight.mp h
  exact mk_mem_bddHeight.mpr ⟨C,g.eventually p⟩

abbrev labels (T : Set (U u)) (i : ℕ) (j : T) := j.val.rep i

lemma small_labels (l : Tendsto N u atTop) (p : T.Finite) (m : T ⊆ constants l) :
    Small u N plain (labels T) := by
  let := p.fintype
  exact SigmaLookup.tuple fun j => mem_lookup.mp (SigmaTables.mem_constants.mp (m j.property)).2

#print axioms nat_small
#print axioms along_map
#print axioms small_labels
end
end SigmaDouble
