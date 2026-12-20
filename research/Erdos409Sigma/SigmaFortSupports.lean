import SigmaFortWitness

/-! Every auxiliary tuple depends on only finitely many earlier axes. -/

namespace SigmaFort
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

open SigmaQuota (Wins Earns Slot normalized act base value)
open SigmaVolumeModel (Coordinates Hull)
open SigmaSequence (stage desk Fuel)
open SigmaRank (ld)
open ArithmeticJacobian
variable {f : I → Slot → U u} {d : I → Derivation ℚ (U u) (U u)}
variable {D : A ⊕ I → Derivation ℚ (U u) (U u)} {p : I → ℝ}

def takeAlong (s : Finset I) {J : Type} (x : I → J) := fun i : ↥s => x i.val

lemma Track.requires (h : Track l S x d p f) (i : I) :
    ∃ t : Finset I,(∀ j∈t,j< i) ∧
      ∀ j,f i j∈cl (insert (x i) S ∪ x '' (t : Set I)) := by
  have e (j : Slot) : f i j∈(desk (insert (x i) S) x i).acl := by
    rw [←SigmaSequence.here]
    exact h.mem _ _
  choose t u y using fun j => SigmaSequence.support (e j)
  refine ⟨univ.biUnion t,?_,?_⟩
  · intro k v
    obtain ⟨j,_,w⟩ := mem_biUnion.mp v
    exact u j _ w
  intro j
  have b : (t j : Set I)⊆↑(univ.biUnion t) :=
    fun _ l => mem_biUnion.mpr ⟨j,mem_univ _,l⟩
  exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union_right _ (Set.image_mono b))) (y j)

lemma back {s : Finset I} (S : Set (U u)) (x : I → U u) (i : ↥s) :
    desk S (takeAlong s x) i≤ desk S x i.val := by
  apply adjoin.mono
  apply Set.union_subset_union_right
  rintro _ ⟨j,e,rfl⟩
  exact ⟨j.val,e,rfl⟩

#print axioms Track.requires
#print axioms back
end
end SigmaFort
