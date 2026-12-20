import SigmaCoarseLabels
import SigmaCoarseLeast
import SigmaCoarseCutoff

/-! Every polynomial over the table residues which acquires a root already has one. -/

namespace SigmaCoarse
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

open Polynomial

lemma root (P : Polynomial (K p l)) {x : A p l} (h : aeval (res p l x) P=0) :
    ∃ y : L p l,y ∈ K p l ∧ aeval y P=0 := by
  obtain ⟨f,m,r⟩ := polynomial P
  obtain ⟨s,t,g⟩ := r x x.val.rep (mk_rep _)
  have a := (fades t).mp (g.trans h)
  obtain ⟨j,e,z⟩ := repr x
  choose Y t₁ t₂ using fun w : ℕ × (ℚ → ℚ) × ℕ => lowest p w.1 w.2.1 w.2.2
  let code i := (N i,f i,j i)
  let b i := Y (code i)
  have sm : Small u N plain b :=
    ((SigmaRange.base u N).pair (m.pair (e.narrow.small l))).map Y
  have w : liftQ u b ∈ A p l :=
    (mkA _ _).mpr ⟨j,e,.of_forall fun i => t₁ (code i)⟩
  let y : A p l := ⟨_,w⟩
  obtain ⟨d,v,k⟩ := r y b rfl
  refine ⟨res p l y,inside (x:=y) (read_mk.mpr sm),?_⟩
  rw [←k,fades v]
  intro o u₀
  filter_upwards [a o u₀,cutoff l p o u₀,z] with i F G W
  have D : score p (N i) (f i (b i)) ≤ score p (N i) (f i (x.val.rep i)) :=
    t₂ (code i) _ W
  rw [power] at G
  exact ((le_max_left _ _).trans D).trans_lt (max_lt F G)

#print axioms root
end
end SigmaCoarse
