import SigmaTableFactorSquare
import SigmaTableFactorClear
import SigmaTableFactorConstant

/-! Divisors of a prime times a listed integer are constant up to a single prime factor. -/

namespace SigmaTableFactor
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}

lemma factor {m d : ℕ → ℕ} (l : Tendsto N u atTop)
    (h : ∀ᶠ i in u,m i ∣ q i*d i) (g : listed u N d) (z : ∀ᶠ i in u,0 < d i)
    (v : ∀ᶠ i in u,(q i).Prime) :
    variableAt u m ∈ constants l ∨ ∃ t ∈ constants l,variableAt u m=t*variableAt u q := by
  by_cases r : ∀ᶠ i in u,q i ∣ m i
  · let y i := m i/q i
    have w : ∀ᶠ i in u,y i*q i=m i := r.mono fun _ t => Nat.div_mul_cancel t
    have b : ∀ᶠ i in u,y i ∣ d i := by
      filter_upwards [h,v,w] with i a p e
      exact Nat.dvd_of_mul_dvd_mul_left p.pos (by rw [mul_comm,e];exact a)
    right
    refine ⟨_,constant l (g.dvd b z),?_⟩
    unfold variableAt
    rw [←map_mul]
    apply mk_eq_mk.mpr
    filter_upwards [w] with i f
    rw [Pi.mul_apply,←Nat.cast_mul,f]
  left
  apply constant l (g.dvd _ z)
  filter_upwards [h,v,Ultrafilter.eventually_not.mpr r] with i a p e
  exact (p.coprime_iff_not_dvd.mpr e).symm.dvd_of_dvd_mul_left a

#print axioms factor
end
end SigmaTableFactor
