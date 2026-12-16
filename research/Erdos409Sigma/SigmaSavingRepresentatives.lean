import SigmaSavingCover

/-! Index all admissible records by their initial states, including paths that later merge. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}
open SigmaSieve (Chain)
open MvPolynomial
open SigmaPaint (point)
open SigmaPeel (Captures Covers)
variable {d L : ℕ}
variable {q a r b : ℕ → ℕ}

lemma propagate (e : Chain M m a q) (f : Chain M m b r)
    (w : initial q a = initial r b) {j : ℕ} (h : j ≤ m) : a j*q j^2 = b j*r j^2 := by
  induction j with
  | zero => exact w
  | succ j ih => exact SigmaPowerStarts.next f e h (ih (by omega))

lemma agree (e : Chain M m a q) (f : Chain M m b r)
    (w : initial q a = initial r b) : entries m q a = entries m r b := by
  funext t
  cases t with
  | none => exact w
  | some j =>
    exact (SigmaPairTarget.unique_pair (f.1 j j.isLt.le).2.1 (f.1 j j.isLt.le).1
      (e.1 j j.isLt.le).2.1 (propagate e f w j.isLt.le)).1

def states (m D M : ℕ) := (range (M^5+1)).filter fun x =>
  ∃ a q,Chain M m a q ∧ Margin m D M q a ∧ initial q a = x

lemma present (e : Chain M m a q) (p : Margin m D M q a) :
    initial q a ∈ states m D M :=
  mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le p.1.init.cap),a,q,e,p,rfl⟩

lemma representatives (m D M : ℕ) :
    ∃ (q a : ↥(states m D M) → ℕ → ℕ),
      (∀ i,Chain M m (a i) (q i) ∧ Margin m D M (q i) (a i) ∧
        initial (q i) (a i) = i.val) ∧
      Function.Injective (fun i => entries m (q i) (a i)) := by
  choose a q h using fun i : ↥(states m D M) => (mem_filter.mp i.property).2
  refine ⟨q,a,h,?_⟩
  intro i j e
  apply Subtype.ext
  rw [←(h i).2.2,←(h j).2.2]
  exact congrFun e none

#print axioms propagate
#print axioms agree
#print axioms present
#print axioms representatives
end
end SigmaSaving
