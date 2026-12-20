import SigmaRangeList
import SigmaRangeExchange
import SigmaRangeHeight

/-! Comparable mutually listed levels have the same fields of tables and of bounded table constants. -/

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

structure Close (u : Ultrafilter ℕ) (N M : ℕ → ℕ) : Prop where
  top : Tendsto M u atTop
  le : ∀ᶠ i in u,M i≤N i
  ge : ∀ᶠ i in u,N i≤M i^2
  cost : Small u N plain M
  back : Small u M plain N
  near : ∀ k : ℕ,∀ᶠ i in u,N i^k≤M i^(k+1)

lemma Close.lower (c : Close u N M) : ∀ᶠ i in u,M i≤N i^2 :=
  c.le.mono fun _ h => h.trans (Nat.le_self_pow (by decide : 2≠0) _)

lemma Close.tables (c : Close u N M) (L : Tendsto N u atTop) :
    Tables L = Tables c.top := by
  ext x
  exact ⟨changeList L c.ge c.back,changeList c.top c.lower c.cost⟩

lemma Close.fields (c : Close u N M) (L : Tendsto N u atTop) :
    constants L=constants c.top := by
  have e : small (rate_top L)=small (rate_top c.top) := by
    ext x
    exact ⟨changeHeight L c.top c.ge,changeHeight c.top L c.lower⟩
  change small (rate_top L) ⊓ Tables L=small (rate_top c.top) ⊓ Tables c.top
  rw [e,c.tables L]

#print axioms Close.lower
#print axioms Close.tables
#print axioms Close.fields
end
end SigmaRange
