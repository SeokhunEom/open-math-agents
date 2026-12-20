import SigmaSequenceExtend
import SigmaBracketBoundAll

/-! Reduce one algebraic membership and any finite list of such memberships to a finite set of parameters. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

lemma witness (h : a∈cl (S ∪ W)) :
    ∃ T : Set (U u),T.Finite ∧ T⊆S ∧ a∈cl (T ∪ W) := by
  obtain ⟨A,e,m,k⟩ := SigmaBracketBound.finite_mem (mem_acl.mp h)
  refine ⟨A ∩ S,e.inter_of_left _,Set.inter_subset_right,?_⟩
  have w : A⊆(A ∩ S) ∪ W := by
    intro t p
    exact (m p).imp_left fun r => ⟨p,r⟩
  exact acl_mono (adjoin.mono ℚ _ _ w) (mem_acl.mpr k)

omit [LinearOrder I] in
lemma batch [Finite I] {X : I → U u} {L : I → Set (U u)}
    (h : ∀ i,X i∈cl (S ∪ L i)) :
    ∃ T : Set (U u),T.Finite ∧ T⊆S ∧ ∀ i,X i∈cl (T ∪ L i) := by
  choose A f a z using fun i => witness (h i)
  refine ⟨⋃ i,A i,Set.finite_iUnion f,Set.iUnion_subset a,fun i => ?_⟩
  exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union_left _
    (Set.subset_iUnion A i))) (z i)

lemma closure (h : T⊆(cl S : Set (U u))) (W : Set (U u)) :
    cl (T ∪ W)≤ cl (S ∪ W) := by
  apply le_trans _ (acl_acl _).le
  apply acl_mono
  apply adjoin_le_iff.mpr
  apply Set.union_subset
  · exact fun _ v => acl_mono (adjoin.mono ℚ _ _ Set.subset_union_left) (h v)
  exact fun _ v => le_acl _ (subset_adjoin ℚ _ (.inr v))

#print axioms witness
#print axioms batch
#print axioms closure
end
end SigmaSequence
