import SigmaSequenceCoordinates
import SigmaSequencePrefix
import SigmaSequenceSeed

/-! One label of arbitrarily small exponent suffices for algebraic recovery of every row from a fixed initial segment. -/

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

open SigmaLookup (Short lookup Base)
variable {X : ℕ → ℕ} {B Q R Y P : ℕ → ℕ → ℕ}

def frame (l : Tendsto M u atTop) (L : ℕ → ℕ) (S : Set (U u))
    (Q : ℕ → ℕ → ℕ) (k : ℕ) :=
  cl (S ∪ (lookup l L : Set (U u)) ∪ (primes u Q '' Set.Iio k))

theorem Ledger.finite_rank (h : Ledger M S B Q R Y P) (f : Fuel l S v) (m : ℕ) :
    ∃ (k : ℕ) (L : ℕ → ℕ),Short (m+1) u M L ∧ Contains u B Q R (frame l L S Q k) := by
  obtain ⟨c,p,b⟩ := h.compress f
  obtain ⟨k,d⟩ := b (1/((m:ℝ)+1)) (by positivity)
  obtain ⟨L,w,r⟩ := label l d
  have e : S⊆(frame l L S Q k:Set (U u)) :=
    fun _ g => le_acl _ (subset_adjoin ℚ _ (.inl (.inl g)))
  refine ⟨k,L,w,h.inside e (acl_acl _) (restore (k:=k) p e (acl_acl _) ?_ ?_)⟩
  · exact fun i g => le_acl _ (subset_adjoin ℚ _ (.inr ⟨i,g,rfl⟩))
  exact fun i => le_acl _ (subset_adjoin ℚ _ (.inl (.inr (r i))))

theorem recover_all (l : Tendsto M u atTop) (b : ∀ᶠ j in u,0< X j ∧ X j≤ M j^n)
    (h : Ledger M (insert (N u X) (Base l : Set (U u))) B Q R Y P) (m : ℕ) :
    ∃ (k : ℕ) (L : ℕ → ℕ),Short (m+1) u M L ∧ Contains u B Q R
      (cl (insert (N u X) ((lookup l L : Set (U u)) ∪ (primes u Q '' Set.Iio k)))) := by
  obtain ⟨k,L,v,p⟩ := h.finite_rank (seed l b) m
  have inc : (Base l:Set (U u)) ⊆ (lookup l L:Set (U u)) :=
    fun x e => (lookup l L).algebraMap_mem (⟨x,e⟩ : Base l)
  unfold frame at p
  rw [Set.insert_union,Set.union_eq_self_of_subset_left inc,Set.insert_union] at p
  exact ⟨k,L,v,p⟩

#print axioms frame
#print axioms Ledger.finite_rank
#print axioms recover_all
end
end SigmaSequence
