import SigmaForecastCommon

/-! The subpower scales on the natural levels form a semiring and contain logarithmic lengths. -/

namespace SigmaReach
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

def Slow (G : ℕ → ℕ) := ∀ d : ℕ,∀ᶠ n in atTop,G n^d≤n

lemma const (C : ℕ) : Slow (fun _ => C) := fun d => eventually_ge_atTop (C^d)

lemma Slow.mono (g : Slow G) (e : ∀ᶠ n in atTop,H n≤G n) : Slow H := by
  intro d
  filter_upwards [g d,e] with n a b
  exact (Nat.pow_le_pow_left b _).trans a

lemma Slow.mul (g : Slow G) (h : Slow H) : Slow (fun n => G n*H n) := by
  intro d
  filter_upwards [g (d*2),h (d*2)] with n a b
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_pow,sq n]
  exact Nat.mul_le_mul a b

lemma Slow.max (g : Slow G) (h : Slow H) : Slow (fun n => max (G n) (H n)) := by
  intro d
  filter_upwards [g d,h d] with n a b
  rcases le_total (G n) (H n) with x|x
  · rwa [max_eq_right x]
  rwa [max_eq_left x]

lemma Slow.add (g : Slow G) (h : Slow H) : Slow (fun n => G n+H n) := by
  apply ((const 2).mul (g.max h)).mono
  exact .of_forall fun _ => by omega

lemma logs (m : ℕ) : Slow (fun n => Nat.log 2 (n^(m+1))+1) := by
  intro d
  simpa only [one_mul] using SigmaTables.log_tables 1 m d

#print axioms const
#print axioms Slow.mono
#print axioms Slow.mul
#print axioms Slow.max
#print axioms Slow.add
#print axioms logs
end
end SigmaReach
