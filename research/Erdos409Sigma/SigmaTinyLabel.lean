import SigmaDriverApply

/-! Two small positive integers together make a short label. -/

namespace SigmaTiny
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
open SigmaShortRank (Robust Spans pool)
open SigmaPackBox (Fit width Low)
open SigmaIndex (Safe Ratio)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {S : Set (U u)} {k m : ℕ}
variable {a q B L : ℕ → ℕ} {I : Type} [Fintype I] {Z : I → U u}

abbrev order (k : ℕ) := 4*(k+1)

lemma short (h : ∀ᶠ i in u,0< a i ∧ a i≤ width (order k) N i^2) :
    Short (2*k) u N a := by
  apply SigmaShortRank.down (m:=2*(k+1)) _ (by omega)
  refine ⟨fun n => Icc 1 (Nat.nthRoot (order k) n^2),?_,?_⟩
  · filter_upwards with n
    rw [Nat.card_Icc, Nat.add_sub_cancel,←pow_mul]
    rw [show 2*(2*(k+1))=order k by unfold order;ring]
    exact Nat.pow_nthRoot_le (.inl (by unfold order;omega))
  exact h.mono fun _ t => mem_Icc.mpr t

lemma label (h : ∀ᶠ i in u,0< a i ∧ a i≤ width (order k) N i^2)
    (g : ∀ᶠ i in u,0< q i ∧ q i≤ width (order k) N i^2) :
    Short k u N (fun i => (a i,q i)) :=
  SigmaShortRank.short_pair (short h) (short g)

#print axioms short
#print axioms label
end
end SigmaTiny
