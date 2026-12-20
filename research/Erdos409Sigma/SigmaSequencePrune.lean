import SigmaSequenceSupports
import SigmaSequenceOrdered

/-! One finite independent subset of the parameters witnesses all the dependencies in a finite family. -/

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

variable [Fintype I]

lemma Ledger.prune (h : Ledger M S B Q R Y P) :
    ∃ (A : Type) (_ : Fintype A) (z : A → U u),
      Set.range z⊆S ∧ Family M z B Q R Y P := by
  obtain ⟨D,d,g,m⟩ := batch (S:=S)
    (L:=fun i => primes u Q '' Set.Iio i) h.known
  have w (i) := (at_set S (primes u Q) i) ▸ h.partner i
  obtain ⟨F,f,b,n⟩ := batch (S:=S)
    (L:=fun i => primes u Q '' Set.Iio i ∪ {primes u Q i}) (X:=primes u R) w
  obtain ⟨T,j,k,o⟩ := exists_basis_subset ℚ (D ∪ F)
  let z := (Subtype.val : T → U u)
  have e : Set.range z=T := Subtype.range_coe
  have y : Set.range z⊆S := e.le.trans (j.trans (Set.union_subset g b))
  have a : D ∪ F ⊆ (cl (Set.range z) : Set (U u)) := by rw [e];exact o
  refine ⟨T,((d.union f).subset j).fintype,z,y,h.entries,
    joint k y (fun i => (h.fresh i).1),fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact closure (Set.subset_union_left.trans a) _ (m i)
  · change N u (R i)∈stage (Set.range z) (primes u Q) i
    rw [at_set]
    exact closure (Set.subset_union_right.trans a) _ (n i)
  have l := acl_mono (mono y (primes u Q) i)
  exact ⟨fun w => (h.fresh i).2.1 (l w),fun w => (h.fresh i).2.2 (l w)⟩

#print axioms Ledger.prune
end
end SigmaSequence
