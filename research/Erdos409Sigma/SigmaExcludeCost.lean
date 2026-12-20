import SigmaStrideCeiling

/-! The explicit stride bound is subpower for every subpower stride and every fixed order. -/

namespace SigmaExclude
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
open SigmaRange (Dash Album Frame)
variable {D : ℕ → ℕ → Duo I} {b₀ : ℕ → I → ℕ} {tags : I → Option Bool}
open SigmaStride (Recurs budget window)
open SigmaRecurrence (period tests horizon)
variable {h : ℕ → ℕ}

lemma cost (L : Tendsto N u atTop) (s : Dash u N h) (d : ℕ) :
    Dash u N (fun i => budget d (h i) (N i^5)) := by
  let r := d+1
  have c := SigmaRange.const L
  have p := (c (period r)).mul s
  have t := (c r).mul s
  have w : Dash u N (fun i => SigmaRecurrence.width r (N i^5)) :=
    (c (2*r)).mul (SigmaRange.fromSlow L (SigmaReach.logs 4))
  have z : Dash u N (fun i => SigmaStride.span r (h i)) :=
    (t.add p L).add (p.mul ((p.add (c (3*r)) L).succ L)) L
  have y : Dash u N (fun i => window d (h i) (N i^5)) :=
    z.add ((c (tests r)).mul w) L
  exact (p.add ((y.add (c d) L).mul s) L).add y L

lemma fit (L : Tendsto N u atTop) (d : ℕ) :
    ∀ᶠ i in u,(SigmaRecurrence.width (d+1) (N i^5)*N i^5+1)^(d+1) <
      2^SigmaRecurrence.width (d+1) (N i^5) := by
  have b : Tendsto (fun i => N i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) _) L
  exact b.eventually (SigmaRecurrence.fit_width _ (Nat.succ_pos _))

#print axioms cost
#print axioms fit
end
end SigmaExclude
