import SigmaFortParameters
import SigmaFortJacobian

/-! All finite sums are bounded by the budget of the starting field alone. -/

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

theorem Track.finite [Fintype I] (h : Track l S x d p f) (g : Fuel l S v) :
    ∑ i,p i≤ v := by
  obtain ⟨A,_,z,s,b,t,m⟩ := h.prune
  obtain ⟨D,a⟩ := SigmaVolumeModel.coordinates t
  by_contra! k
  let ε := ((∑ i,p i)-v)/4
  have y : 0<ε := by unfold ε;linarith only [k]
  have w : ∀ᶠ _ in (u : Filter ℕ),(∑ i,p i)≤ v+3*ε := by
    filter_upwards [h.estimate g s a m y,g.2 s b _ y,Tiny.const (rate_top l) (charge ℚ ℚ) _ y,
      (rate_top l).eventually (eventually_gt_atTop 0)] with n r c e q
    apply le_of_mul_le_mul_right _ q
    linarith only [r,c,e]
  obtain ⟨_,i⟩ := w.exists
  unfold ε at i
  linarith only [k,i]

#print axioms Track.finite
end
end SigmaFort
