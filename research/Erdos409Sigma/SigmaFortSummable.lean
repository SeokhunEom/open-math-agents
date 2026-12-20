import SigmaFortFinite
import SigmaFortRetain

/-! Only countably many contributions in a well-ordered track can be positive. -/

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

theorem Track.bound (h : Track l S x d p f) (g : Fuel l S v) (s : Finset I) :
    ∑ i∈s,p i≤ v := by
  obtain ⟨t,w,e⟩ := h.retain s
  have b := e.finite g
  unfold takeAlong at b
  rw [sum_coe_sort t p] at b
  exact (sum_le_sum_of_subset_of_nonneg w (fun i _ _ => h.nonneg i)).trans b

theorem Track.summable (h : Track l S x d p f) (g : Fuel l S v) : Summable p :=
  summable_of_sum_le h.nonneg (h.bound g)

theorem Track.countable (h : Track l S x d p f) (g : Fuel l S v) (e : ∀ i,0< p i) :
    Countable I := by
  apply Set.countable_univ_iff.mp
  refine (h.summable g).countable_support.mono ?_
  exact fun i _ => (e i).ne'

#print axioms Track.bound
#print axioms Track.summable
#print axioms Track.countable
end
end SigmaFort
