import SigmaReachProgram

/-! Polynomial powers of a short offset stay below the sample level along the ultrafilter. -/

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

def Dash (u : Ultrafilter ℕ) (N b : ℕ → ℕ) := ∀ d : ℕ,∀ᶠ i in u,b i^d ≤ N i

lemma const (l : Tendsto N u atTop) (n : ℕ) : Dash u N (fun _ => n) :=
  fun d => l.eventually (eventually_ge_atTop (n^d))

lemma Dash.mono (g : Dash u N a) (e : ∀ᶠ i in u,b i≤a i) : Dash u N b := by
  intro d
  filter_upwards [g d,e] with i h r
  exact (Nat.pow_le_pow_left r _).trans h

lemma Dash.mul (g : Dash u N a) (h : Dash u N b) :
    Dash u N (fun i => a i*b i) := by
  intro d
  filter_upwards [g (d*2),h (d*2)] with i e f
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_pow,sq (N i)]
  exact Nat.mul_le_mul e f

lemma Dash.max (g : Dash u N a) (h : Dash u N b) :
    Dash u N (fun i => max (a i) (b i)) := by
  intro d
  filter_upwards [g d,h d] with i x y
  rcases le_total (a i) (b i) with t|t
  · rwa [max_eq_right t]
  rwa [max_eq_left t]

lemma Dash.add (g : Dash u N a) (h : Dash u N b) (L : Tendsto N u atTop) :
    Dash u N (a+b) :=
  ((const L 2).mul (g.max h)).mono (.of_forall fun _ => by simp only [Pi.add_apply];omega)

lemma Dash.succ (g : Dash u N a) (L : Tendsto N u atTop) : Dash u N (a+1) :=
  g.add (const L 1) L

lemma fromSlow (L : Tendsto N u atTop) (g : Slow G) : Dash u N (G ∘ N) :=
  fun d => L.eventually (g d)

#print axioms const
#print axioms Dash.mono
#print axioms Dash.mul
#print axioms Dash.max
#print axioms Dash.add
#print axioms Dash.succ
#print axioms fromSlow
end
end SigmaRange
