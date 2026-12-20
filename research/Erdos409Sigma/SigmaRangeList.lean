import SigmaRangeShort

/-! Offsets of subpower size have short lists, even for sample-dependent horizons. -/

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

lemma Dash.small (h : Dash u N b) (L : Tendsto N u atTop) :
    Small u N plain b := by
  intro k
  refine ⟨fun n _ => range (Nat.nthRoot (k+1) n),?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n g _
    rw [card_range]
    have t : 1 ≤ Nat.nthRoot (k+1) n :=
      (Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr (by simpa using g)
    exact (Nat.pow_le_pow_right t (Nat.le_succ k)).trans
      (Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero k)))
  filter_upwards [h.succ L (k+1)] with i a
  exact mem_range.mpr ((Nat.le_nthRoot_iff (Nat.succ_ne_zero k)).mpr a)

lemma Dash.change (h : Dash u N b) (r : ∀ᶠ i in u,N i≤M i^2) :
    Dash u M b := by
  intro d
  filter_upwards [h (d*2),r] with i w e
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul]
  exact w.trans e

lemma base (u : Ultrafilter ℕ) (N : ℕ → ℕ) : Small u N plain N := by
  intro k
  refine ⟨fun n _ => {n},?_,.of_forall fun _ => mem_singleton_self _⟩
  filter_upwards [eventually_ge_atTop 1] with n e _
  simpa using e

#print axioms Dash.small
#print axioms Dash.change
#print axioms base
end
end SigmaRange
