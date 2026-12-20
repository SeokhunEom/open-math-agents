import SigmaReachStage

/-! A dyadic bucket of listed size bounds all coordinates in a factor-two state range. -/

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

def roundUp (n : ℕ) := 2^(Nat.log 2 n+1)

lemma dyadic (r : 0<n) : n≤roundUp n ∧ roundUp n≤2*n :=
  ⟨(Nat.lt_pow_succ_log_self (by decide : 1<2) n).le,
    by rw [roundUp,pow_succ'];exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 r.ne')⟩

lemma listed_round (b : ∀ᶠ i in u,B i≤N i^5) :
    Small u N plain (fun i => roundUp (B i)) := by
  have e : Small u N plain (fun i => Nat.log 2 (B i)) := by
    intro d
    refine ⟨fun n _ => range (Nat.log 2 (n^5)+1),?_,?_⟩
    · filter_upwards [logs 4 d] with n e _
      rwa [card_range]
    exact b.mono fun _ h => mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right h))
  exact e.map fun n => 2^(n+1)

def bucket (n x : ℕ) := roundUp (2*x/n^2)

lemma bounds {x y a q : ℕ} (p : 2≤n) (u : n<a) (v : n<q)
    (e : x≤y) (f : y≤2*x) (d : y=a*q^2) (w : x≤n^5) :
    0<bucket n x ∧ bucket n x≤n^5 ∧ bucket n x*n^2≤4*y ∧
      a≤bucket n x ∧ q≤bucket n x := by
  have m : 0<n := by omega
  have A : a ≤ 2*x/n^2 := (Nat.le_div_iff_mul_le (pow_pos m 2)).mpr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.le _)).trans (d ▸ f))
  have Q : q ≤ 2*x/n^2 := by
    apply (Nat.le_div_iff_mul_le (pow_pos m 2)).mpr
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul u.le v.le)).trans
      ((show q*(a*q)=y by rw [d];ring).le.trans f)
  have b := dyadic (show 0<2*x/n^2 by omega)
  have j : bucket n x*n^2≤4*x := (Nat.mul_le_mul_right _ b.2).trans (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (by omega))
  refine ⟨lt_of_lt_of_le (by omega : 0<a) (A.trans b.1),?_,j.trans (by omega),A.trans b.1,Q.trans b.1⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos m 2)
  rw [mul_comm (n^5)]
  exact j.trans (Nat.mul_le_mul (by nlinarith : 4≤n^2) w)

#print axioms dyadic
#print axioms listed_round
#print axioms bounds
end
end SigmaReach
