import SigmaFortSupports

/-! Any finite set of indices extends to a finite track with the same individual charges. -/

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

variable [WellFoundedLT I]

lemma Track.retain (h : Track l S x d p f) (s : Finset I) :
    ∃ t : Finset I,s⊆t ∧ Track l S (takeAlong t x) (takeAlong t d) (takeAlong t p)
      (takeAlong t f) := by
  choose k b g using h.requires
  obtain ⟨t,w,e⟩ := SigmaSequence.ancestors b s
  refine ⟨t,w,fun i => h.limited i.val,fun i => h.nz i.val,
    fun i a m => h.constant i.val a (back S x i m),fun i => h.norm i.val,
    fun i => h.nonneg i.val,?_,fun i => h.nonzero i.val,
    fun i => h.active i.val,fun i => h.score i.val⟩
  intro i j
  rw [SigmaSequence.here]
  have a : x '' (k i.val : Set I) ⊆ takeAlong t x '' Set.Iio i := by
    rintro _ ⟨u,v,rfl⟩
    exact ⟨⟨u,e _ i.property v⟩,b _ _ v,rfl⟩
  exact acl_mono (adjoin.mono ℚ _ _ (Set.union_subset_union_right (insert (x i.val) S) a))
    (g i.val j)

#print axioms Track.retain
end
end SigmaFort
