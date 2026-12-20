import SigmaSequenceNeed

/-! Keep only a finite subset and compare the two fields preceding any retained row. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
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

variable {s t : Finset I}

def keep (t : Finset I) (Q : I → ℕ → ℕ) := fun i : ↥t => Q i.val

lemma down (S : Set (U u)) (Q : I → ℕ → ℕ) (i : ↥t) :
    desk S (primes u (keep t Q)) i ≤ desk S (primes u Q) i.val := by
  apply adjoin.mono
  apply Set.union_subset_union_right
  rintro _ ⟨j,e,rfl⟩
  exact ⟨j.val,e,rfl⟩

lemma up (S : Set (U u)) (Q : I → ℕ → ℕ) (i : ↥t) (g : s⊆t) (h : ∀ j∈s,j< i.val) :
    cl (S ∪ primes u Q '' (s : Set I)) ≤ (desk S (primes u (keep t Q)) i).acl := by
  apply acl_mono
  apply adjoin.mono
  apply Set.union_subset_union_right
  rintro _ ⟨j,e,rfl⟩
  exact ⟨⟨j,g e⟩,h j e,rfl⟩

lemma restrict (h : Ledger M S B Q R Y P)
    (p : ∀ i∈t,∃ s : Finset I,s⊆t ∧ Needs u S B Q R i s) :
    Ledger M S (keep t B) (keep t Q) (keep t R) (keep t Y) (keep t P) := by
  refine ⟨fun i => h.entries i.val,?_,?_,?_⟩
  · intro i
    obtain ⟨s,g,b,a,_⟩ := p _ i.property
    exact up S Q i g b a
  · intro i
    rw [here]
    obtain ⟨s,g,b,_,a⟩ := p _ i.property
    exact up _ Q i g b a
  intro i
  have v := acl_mono (down S Q i)
  have a := h.fresh i.val
  exact ⟨fun b => a.1 (v b),fun b => a.2.1 (v b),fun b => a.2.2 (v b)⟩

#print axioms keep
#print axioms down
#print axioms up
#print axioms restrict
end
end SigmaSequence
