import SigmaRangeShort

/-! Bounded logarithmic height survives a polynomial change of sample level. -/

namespace SigmaRange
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}

lemma changeHeight (L : Tendsto N u atTop) (t : Tendsto M u atTop)
    (r : ∀ᶠ i in u,N i≤M i^2) (z : x∈small (rate_top L)) :
    x∈small (rate_top t) := by
  obtain ⟨C,h⟩ := mem_bddHeight.mp z
  apply mem_bddHeight.mpr
  refine ⟨max C 0 * 2,?_⟩
  filter_upwards [h,L.eventually (eventually_ge_atTop 1),r] with i a b e
  have p : 0 ≤ rate N i := Real.log_nonneg (by exact_mod_cast b)
  have w : rate N i ≤ 2*rate M i := by
    have d := SigmaUltralog.log_le_nat (show 0<N i from b) e
    rw [Nat.cast_pow,Real.log_pow] at d
    norm_num [rate] at d ⊢
    exact d
  apply a.trans
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) w p (le_max_right _ _)

#print axioms changeHeight
end
end SigmaRange
