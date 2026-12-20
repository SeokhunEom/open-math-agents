import SigmaRangeDyadic

/-! The stronger test at a global precision implies the test used in a common slice. -/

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

lemma Close.narrow (c : Close u N M) (p : k≠0)
    (e : Fit u (big N A Q (4*k)) (width (4*k) N) x) :
    Fit u (box M A Q) (width k M) x := by
  filter_upwards [e,c.widths p,c.le,c.top.eventually (eventually_gt_atTop 0)] with i h r j w
  let K := width (4*k) N i
  have y : box N A Q i≤box M A Q i := SigmaRange.lower w j
  have g : K≤K^2 := Nat.le_self_pow (by decide : 2≠0) _
  refine ⟨h.1.trans (g.trans r),h.2.trans ?_⟩
  apply Nat.cast_le.mpr
  change K^2*(box N A Q i*K^2) ≤ _
  rw [mul_comm (box N A Q i),←mul_assoc,←sq]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left r _) y

lemma Close.test (c : Close u N M) (p : k≠0) {y z t : U u}
    (e : SigmaStack.Test a q (big N A Q (4*k)) (width (4*k) N) y z t) :
    SigmaStack.Test a q (box M A Q) (width k M) y z t :=
  ⟨e.nz,e.eq,c.narrow p e.left,c.narrow p e.right,c.narrow p e.first,c.narrow p e.second⟩

#print axioms Close.narrow
#print axioms Close.test
end
end SigmaRange
