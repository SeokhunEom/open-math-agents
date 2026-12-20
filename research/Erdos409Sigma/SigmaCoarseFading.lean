import SigmaCoarseSize
import SigmaCoarseSubfield

/-! A zero residue is smaller than every inverse subpower. -/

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

def Fading (p : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) (a : ℕ → ℚ) :=
  ∀ j,Light p u N j → ∀ᶠ i in u,padicNorm p (a i) < ((p:ℚ)^j i)⁻¹

lemma positive (p : ℕ) [Fact p.Prime] (n : ℕ) : 0<(p:ℚ)^n :=
  pow_pos (zero_lt_one.trans_le (one_le p)) _

lemma fades {x : A p l} (h : liftQ u a=x.val) : res p l x=0 ↔ Fading p u N a := by
  by_cases v : x.val=0
  · have w : x=0 := Subtype.ext v
    rw [w,map_zero]
    exact iff_of_true rfl fun j _ => by
      filter_upwards [mk_eq_zero.mp (h.trans v)] with i t
      rw [t,padicNorm.zero]
      exact inv_pos.mpr (positive _ _)
  rw [←not_ne_iff,nonzero,and_iff_right v,←h,←mk_inv,mkA]
  have z : ∀ᶠ i in u,0<padicNorm p (a i) := (mk_ne_zero.mp (h.symm ▸ v)).mono fun i a =>
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero a).symm
  unfold Cheap Fading
  rw [not_exists]
  simp only [not_and]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [←Ultrafilter.eventually_not]
  apply eventually_congr
  filter_upwards [z] with i r
  rw [Pi.inv_apply,norm_inv,not_le,lt_inv_comm₀ (positive p _) r]

#print axioms positive
#print axioms fades
end
end SigmaCoarse
