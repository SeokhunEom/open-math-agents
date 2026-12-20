import SigmaSequenceLabel

/-! The label together with an actual initial segment of primes generates every later prime up to algebraic closure. -/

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
variable {f : ℕ → U u}

variable {Q' R' : ℕ → ℕ → ℕ}

lemma restore (p : ∀ i,prescribe u S Q' R' i (f i))
    (e : S⊆(E:Set (U u))) (a : E.acl=E)
    (b : ∀ j< k,primes u Q' j∈E)
    (d : ∀ i,f (i+k)∈E) (j : ℕ) : primes u Q' j∈E := by
  refine recover (c:=f) (S:=S) (Q':=Q') (R':=R') p e a ?_ j
  intro i
  rcases lt_or_ge i k with g|g
  · have y : desk S (primes u Q') i≤ E := by
      apply adjoin_le_iff.mpr
      apply Set.union_subset e
      rintro _ ⟨t,h,rfl⟩
      exact b t (lt_trans h g)
    have t : f i∈stage S (primes u Q') i := by
      rw [stage,←(p i).2.2.1]
      exact enters _ _
    exact (acl_mono (adjoinSet_le_iff.mpr
      ⟨y,Set.singleton_subset_iff.mpr (b i g)⟩)).trans a.le t
  simpa only [Nat.sub_add_cancel g] using d (i-k)

#print axioms restore
end
end SigmaSequence
