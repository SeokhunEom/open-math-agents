import SigmaShortRankStable

/-! One label budget keeps every independent tuple in any one finitely generated algebraic closure independent. -/

namespace SigmaShortRank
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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

variable {E : IntermediateField (constants l) (U u)}

lemma Robust.generic (e : Robust l (E : Set (U u)) k) (h : ∀ i,x i∈E)
    (a : AlgebraicIndependent (Tables l) x) : SigmaLookup.Generic l k x := by
  intro J c b
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent] at a ⊢
  intro s
  apply e.preserve _ b (a s)
  intro t
  change (t.val.prod fun i j => x i^j)∈E
  exact prod_mem fun i _ => pow_mem (h i) _

theorem generic [Fintype T] (l : Tendsto N u atTop) (z : T → U u) :
    ∃ k,∀ {I : Type} (x : I → U u),
      (∀ i,x i∈(adjoin (constants l) (Set.range z)).acl) →
      AlgebraicIndependent (Tables l) x → SigmaLookup.Generic l k x := by
  let E := (adjoin (constants l) (Set.range z)).acl
  obtain ⟨k,h⟩ := robust (l:=l) (S:=(E : Set (U u))) (z:=z) (fun _ i => i)
  exact ⟨k,fun _ s => Robust.generic (E:=E) h s⟩

#print axioms Robust.generic
#print axioms generic
end
end SigmaShortRank
