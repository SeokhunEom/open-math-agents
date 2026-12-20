import SigmaRangeShort

/-! A listed comparable level can replace the original level in any unconditional lookup. -/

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

lemma changeList {f : ℕ → X} (L : Tendsto N u atTop)
    (r : ∀ᶠ i in u,N i≤M i^2) (m : Small u M plain N) (h : Small u N plain f) :
    Small u M plain f := by
  intro k
  obtain ⟨A,s,e⟩ := h ((k+1)*2*2)
  obtain ⟨D,t,y⟩ := m ((k+1)*2)
  let H := fun n => Nat.nthRoot ((k+1)*2) n
  let F := fun n w => if (A w ()).card≤H n then A w () else ∅
  refine ⟨fun n _ => (D n ()).biUnion (F n),?_,?_⟩
  · filter_upwards [t,eventually_ge_atTop 1] with n b p _
    have z := Nat.mul_ne_zero (Nat.succ_ne_zero k) (by decide : 2≠0)
    have a : (D n ()).card≤H n := (Nat.le_nthRoot_iff z).mpr (b ())
    have d : ((D n ()).biUnion (F n)).card≤H n*H n := by
      apply (card_biUnion_le_card_mul _ _ (n:=H n) ?_).trans (Nat.mul_le_mul_right _ a)
      intro w _
      unfold F
      split
      · assumption
      simp
    have o : 1≤H n := (Nat.le_nthRoot_iff z).mpr (by simpa using p)
    apply (Nat.pow_le_pow_left d k).trans
    apply (Nat.pow_le_pow_right (Nat.mul_pos o o) (Nat.le_succ k)).trans
    rw [←sq,←pow_mul,mul_comm 2]
    exact Nat.pow_nthRoot_le (.inl z)
  filter_upwards [L.eventually s,e,y,r] with i q v o a
  apply mem_biUnion.mpr
  refine ⟨N i,o,?_⟩
  have d : (A (N i) ()).card≤H (M i) := by
    apply (Nat.le_nthRoot_iff (Nat.mul_ne_zero (Nat.succ_ne_zero k) (by decide : 2≠0))).mpr
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [←pow_mul]
    exact (q ()).trans a
  simpa only [F,ite_eq_left d] using v

#print axioms changeList
end
end SigmaRange
