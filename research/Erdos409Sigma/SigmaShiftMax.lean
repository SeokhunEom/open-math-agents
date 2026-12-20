import SigmaShiftRow

/-! A maximum coordinate at one fixed place along the ultrafilter. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

theorem pivot (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) (e : I → U u) (w : e≠0) :
    ∃ j,e j≠0 ∧ ∀ i,e i/e j ∈ A p l := by
  obtain ⟨v,d⟩ : ∃ v,e v≠0 := Function.ne_iff.mp w
  have : Nonempty I := ⟨v⟩
  have t : ∃ j,∀ᶠ n in u,∀ i,padicNorm p ((e i).rep n)≤ padicNorm p ((e j).rep n) := by
    by_contra no
    have y (j : I) : ∀ᶠ n in u,¬∀ i,padicNorm p ((e i).rep n)≤ padicNorm p ((e j).rep n) :=
      Ultrafilter.eventually_not.mpr fun z => no ⟨j,z⟩
    obtain ⟨n,h⟩ := (eventually_all.mpr y).exists
    obtain ⟨j,_,g⟩ := univ.exists_max_image (fun i => padicNorm p ((e i).rep n)) univ_nonempty
    exact h j (fun i => g i (mem_univ _))
  obtain ⟨j,h⟩ := t
  have z : e j≠0 := by
    intro a
    have z₁ : ∀ᶠ i in u,(e j).rep i=0 := mk_eq_zero.mp ((mk_rep _).trans a)
    apply d
    rw [←mk_rep (e v)]
    apply mk_eq_zero.mpr
    filter_upwards [h,z₁] with i f g
    have b := f v
    rw [g,padicNorm.zero] at b
    exact padicNorm.zero_of_padicNorm_eq_zero (b.antisymm (padicNorm.nonneg _))
  refine ⟨j,z,fun i => ?_⟩
  rw [←mk_rep (e i),←mk_rep (e j),div_eq_mul_inv,←mk_inv,←map_mul,mkA]
  apply cheap l
  filter_upwards [h] with n g
  rw [Pi.mul_apply,Pi.inv_apply,←div_eq_mul_inv,padicNorm.div]
  exact div_le_one_of_le₀ (g i) (padicNorm.nonneg _)

#print axioms pivot
end
end SigmaShift
