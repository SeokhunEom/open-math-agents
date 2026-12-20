import SigmaSequenceLedger

/-! Fresh coordinates added in increasing order are jointly independent over all the parameters. -/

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

lemma ordered [Fintype I] (p : ∀ i,x i∉(desk S x i).acl) :
    AlgebraicIndependent (adjoin ℚ S) x := by
  let K := adjoin ℚ S
  have g (s : Finset I) : AlgebraicIndepOn K x (s : Set I) := by
    induction s using Finset.induction_on_max with
    | empty =>
      rw [Finset.coe_empty]
      unfold AlgebraicIndepOn
      exact algebraicIndependent_empty_type
    | insert i s b ih =>
      rw [Finset.coe_insert]
      apply ih.insert
      intro a
      have b₀ : IsAlgebraic (adjoin K (x '' (s : Set I))) (x i) :=
        isAlgebraic_adjoin_iff.mpr a
      have v : x i∈(K.adjoinSet (x '' (s : Set I))).acl := mem_acl.mpr b₀
      have m : x '' (s : Set I)⊆x '' Set.Iio i := Set.image_mono fun j hj => b j hj
      have d : desk S x i=K.adjoinSet (x '' Set.Iio i) := by
        rw [desk,adjoinSet_eq,adjoin_union]
      apply p i
      rw [d]
      exact acl_mono (adjoinSet_mono le_rfl m) v
  apply AlgebraicIndepOn.univ.mp
  simpa only [Finset.coe_univ] using g univ

theorem joint [Fintype I] (f : AlgebraicIndependent ℚ z) (s : Set.range z⊆S)
    (p : ∀ i,x i∉(desk S x i).acl) :
    AlgebraicIndependent ℚ (Sum.elim z x) := by
  apply ai_sum_iff.mpr
  exact ⟨f,ordered fun i h => p i (acl_mono (mono s x i) h)⟩

#print axioms ordered
#print axioms joint
end
end SigmaSequence
