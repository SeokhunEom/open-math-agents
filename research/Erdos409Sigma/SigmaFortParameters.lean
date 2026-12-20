import SigmaFortWitness

/-! Retain only a finite independent part of the base for all the auxiliary functions. -/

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

variable [Fintype I]

lemma Track.prune (h : Track l S x d p f) :
    ∃ (A : Type) (_ : Fintype A) (z : A → U u),
      Set.range z⊆S ∧ AlgebraicIndependent ℚ z ∧
      AlgebraicIndependent ℚ (Sum.elim z x) ∧ ∀ i j,f i j∈fieldAt z x i := by
  have w (i : I × Slot) :
      f i.1 i.2∈cl (S ∪ (x '' Set.Iio i.1 ∪ {x i.1})) := by
    rw [←SigmaSequence.at_set]
    exact h.mem _ _
  obtain ⟨T,e,k,b⟩ := SigmaSequence.batch (S:=S) (X:=fun i : I × Slot => f i.1 i.2)
    (L:=fun i => x '' Set.Iio i.1 ∪ {x i.1}) w
  obtain ⟨F,g,y,a⟩ := exists_basis_subset ℚ T
  let z := (Subtype.val : F → U u)
  have q : Set.range z=F := Subtype.range_coe
  have v := q.le.trans (g.trans k)
  refine ⟨F,(e.subset g).fintype,z,v,y,SigmaSequence.joint y v h.fresh,?_⟩
  intro i j
  change f i j∈stage (Set.range z) x i
  rw [SigmaSequence.at_set,q]
  exact SigmaSequence.closure a _ (b (i,j))

#print axioms Track.prune
end
end SigmaFort
