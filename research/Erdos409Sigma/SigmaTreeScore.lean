import SigmaTreePacking

/-! The dyadic index and all fixed amounts of discrete data fit short lists. -/

namespace SigmaTree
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

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Feasible Safe View)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo)
open SigmaProbes (lift sample form Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}

lemma size (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5) :
    ∀ᶠ i in u,cap I (M i).box ≤ N i^(5*Fintype.card I+1) := by
  filter_upwards [b,l.eventually (eventually_ge_atTop (Fintype.card I).factorial)] with i a h
  rw [SigmaMinor.cap,pow_succ',pow_mul]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left a _)

theorem score (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5)
    (v : ∀ᶠ i in u,Path (M i) (D i) (n i)) :
    Small u N plain (fun i => (M i).score (D i) (n i)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply Dash.small _ l
  apply SigmaShift.low_exponent l (p:=2) (d:=5*Fintype.card I+1)
  filter_upwards [v,size l b] with i t q
  exact (Nat.pow_log_le_self 2 t.limit.1.ne').trans (t.limit.2.trans q)

lemma enumerate {α : Type} [Inhabited α] (s : Finset α) :
    ∃ f : ℕ → α,∀ x∈s,∃ j< s.card,x=f j := by
  obtain ⟨w,h⟩ := SigmaWidePath.list s le_rfl
  refine ⟨fun j => if e : j< s.card then w ⟨j,e⟩ else default,?_⟩
  intro x q
  obtain ⟨j,t⟩ := h x q
  exact ⟨j,j.isLt,by simpa only [dite_eq_left j.isLt] using t.symm⟩

#print axioms size
#print axioms score
#print axioms enumerate
end
end SigmaTree
