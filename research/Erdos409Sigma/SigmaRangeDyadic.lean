import SigmaRangeWidths

/-! Compare dyadic boxes at close scales and reserve a square of the wider root. -/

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

def big (N : ℕ → ℕ) (A Q : ℕ → ℕ → ℕ) (k : ℕ) :=
  fun i => box N A Q i*width k N i^2

lemma lower {x : ℕ} (p : 0<n) (h : n ≤ m) :
    bucket m x≤bucket n x := by
  apply Nat.pow_le_pow_right (by decide : 0<2)
  apply Nat.add_le_add_right
  exact Nat.log_mono_right (Nat.div_le_div_left (Nat.pow_le_pow_left h _) (pow_pos p 2))

lemma evaluate {x : ℕ} (t : 4≤n) (g : n^2≤x) (v : x≤n^5) :
    0<bucket n x ∧ bucket n x≤n^4 ∧ x≤bucket n x*n^2 ∧ bucket n x*n^2≤4*x := by
  have p : 0<n := by omega
  have a : 0<2*x/n^2 := Nat.div_pos (by omega) (pow_pos p 2)
  have w := dyadic a
  have r : x≤bucket n x*n^2 := by
    have b := Nat.mod_lt (2*x) (pow_pos p 2)
    have c := Nat.mod_add_div (2*x) (n^2)
    apply le_trans _ (Nat.mul_le_mul_right _ w.1)
    rw [mul_comm]
    omega
  have y : bucket n x*n^2≤4*x :=
    (Nat.mul_le_mul_right _ w.2).trans (by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (by omega))
  refine ⟨a.trans_le w.1,?_,r,y⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
  apply y.trans
  exact (Nat.mul_le_mul t v).trans (by ring_nf;exact le_rfl)

#print axioms lower
#print axioms evaluate
end
end SigmaRange
