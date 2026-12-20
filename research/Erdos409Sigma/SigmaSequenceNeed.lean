import SigmaSequenceAllowance

/-! List the dependencies of an input and its partner by their earlier indices. -/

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

lemma support {i : I} (h : a∈(desk S x i).acl) :
    ∃ t : Finset I,(∀ j∈t,j< i) ∧ a∈cl (S ∪ x '' (t : Set I)) := by
  change a∈cl (S ∪ x '' Set.Iio i) at h
  rw [Set.union_comm] at h
  obtain ⟨T,e,b,z⟩ := witness h
  obtain ⟨s,w,f,d⟩ := (Set.exists_subset_image_finite_and
    (s:=Set.Iio i) (f:=x) (p:=fun A => a∈cl (A ∪ S))).mp ⟨T,b,e,z⟩
  refine ⟨f.toFinset,fun _ v => w (f.mem_toFinset.mp v),?_⟩
  rwa [f.coe_toFinset,Set.union_comm]

lemma here (S : Set (U u)) (x : I → U u) (i : I) :
    stage S x i=(desk (insert (x i) S) x i).acl := by
  rw [at_set,desk,Set.insert_union,Set.union_comm _ {x i},Set.singleton_union,Set.union_insert]

def Needs (u : Ultrafilter ℕ) (S : Set (U u)) (B Q R : I → ℕ → ℕ) (i : I)
    (t : Finset I) :=
  let x := primes u Q
  (∀ j∈t,j< i) ∧
    source (N u (B i)) (x i) (N u (R i))∈cl (S ∪ x '' (t : Set I)) ∧
    N u (R i)∈cl (insert (x i) S ∪ x '' (t : Set I))

lemma Ledger.need (h : Ledger M S B Q R Y P) (i : I) :
    ∃ t : Finset I,Needs u S B Q R i t := by
  obtain ⟨s,g,a⟩ := support (h.known i)
  obtain ⟨t,k,b⟩ := support ((here S (primes u Q) i) ▸ h.partner i :
    N u (R i)∈(desk (insert (primes u Q i) S) (primes u Q) i).acl)
  refine ⟨s ∪ t,fun j p => (mem_union.mp p).elim (g j) (k j),?_,?_⟩
  · exact acl_mono (adjoin.mono _ _ _ (Set.union_subset_union_right _ (Set.image_mono
      (show (s:Set I)⊆↑(s ∪ t) from fun _ z => mem_union_left _ z)))) a
  exact acl_mono (adjoin.mono _ _ _ (Set.union_subset_union_right _ (Set.image_mono
    (show (t:Set I)⊆↑(s ∪ t) from fun _ z => mem_union_right _ z)))) b

#print axioms support
#print axioms here
#print axioms Needs
#print axioms Ledger.need
end
end SigmaSequence
