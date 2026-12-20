import SigmaFoamRealize

/-! There is one simultaneous bound for the denominators of every coefficient of a represented regular polynomial. -/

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

lemma den_le {v : ℕ → ℚ} (e : liftQ u v∈regular l) :
    ∀ᶠ i in u,(v i).den≤ V i := by
  have h := SigmaDenominators.cheap_mk.mp (mem_regular.mp e) 1 zero_lt_one
  filter_upwards [h,l.eventually (eventually_gt_atTop 0)] with i w g
  rw [one_mul] at w
  have d := (v i).den_pos
  exact_mod_cast (Real.log_le_log_iff (show 0<((v i).den:ℝ) by positivity)
    (show 0<(V i:ℝ) by positivity)).mp w

lemma Represents.bound (e : Represents f F) (s : Seed l a) (z : aeval (N u a) f∈regular l) :
    ∀ᶠ i in u,∀ j,((F i).coeff j).den≤ V i := by
  obtain ⟨P,p⟩ := SigmaGale.axis_exists s
  obtain ⟨d,k⟩ := e.1
  have m : ∀ᶠ i in u,∀ j∈range d,((F i).coeff j).den≤ V i :=
    by
      rw [eventually_all_finset]
      intro j _
      exact den_le (l:=l) (v:=fun i => (F i).coeff j) (by rw [e.2];exact regular_coeff p z j)
  filter_upwards [m,l.eventually (eventually_ge_atTop 1)] with i w v
  intro j
  by_cases t : j< d
  · exact w j (mem_range.mpr t)
  rw [coeff_eq_zero_of_natDegree_lt ((k i).trans_le (le_of_not_gt t)),Rat.den_zero]
  exact v

#print axioms den_le
#print axioms Represents.bound
end
end SigmaFoam
