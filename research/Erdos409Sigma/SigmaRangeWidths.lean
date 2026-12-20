import SigmaRangeAccess

/-! Transfer a fixed power of slack between the original and the auxiliary roots. -/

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
variable {c : Fin (d+1) → constants l}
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
open SigmaReach (afterAt observe row startAt nextAt bounds)
open SigmaRemove (Enough)

lemma Close.slack (c : Close u N M) (L : Tendsto N u atTop) (p : k≠0) :
    ∀ᶠ i in u,2*N i^2≤width k N i^2*M i^2 := by
  filter_upwards [c.near (2*k),c.le,(SigmaPackBox.wide L p).eventually (eventually_ge_atTop 3)]
    with i a b d
  have e : N i < (width k N i+1)^k :=
    lt_of_not_ge fun h => Nat.not_succ_le_self _ ((Nat.le_nthRoot_iff p).mpr h)
  have y : N i^2 ≤ (width k N i+1)*M i^2 := by
    apply (Nat.pow_le_pow_iff_left p).mp
    rw [←pow_mul,mul_pow,←pow_mul]
    rw [pow_succ'] at a
    exact a.trans (Nat.mul_le_mul_right _ (b.trans e.le))
  exact (Nat.mul_le_mul_left 2 y).trans (by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (by nlinarith))

lemma Close.widths (c : Close u N M) (p : k≠0) :
    ∀ᶠ i in u,width (4*k) N i^2≤width k M i := by
  filter_upwards [c.ge] with i e
  apply (Nat.le_nthRoot_iff p).mpr
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,←pow_mul,show 2*(k*2)=4*k by omega]
  exact (Nat.pow_nthRoot_le (.inl (Nat.mul_ne_zero (by decide : 4≠0) p))).trans e

lemma rootSquare (N : ℕ → ℕ) (p : 2≤k) (i : ℕ) :
    width k N i^2≤N i := by
  by_cases e : width k N i=0
  · simp [e]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) p).trans
    (Nat.pow_nthRoot_le (.inl (by omega)))

#print axioms Close.slack
#print axioms Close.widths
#print axioms rootSquare
end
end SigmaRange
