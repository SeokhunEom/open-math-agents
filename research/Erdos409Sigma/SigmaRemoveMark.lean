import SigmaRewindInterior
import SigmaShapeBoundsAll
import SigmaQuarticListAll

/-! The size of the state eliminates quintic frames and leaves a list of quartics. -/

namespace SigmaRemove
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
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}

def polys (L : Finset (ℕ → Frame)) :=
  (L.image fun Z => SigmaTurning.start (SigmaRigidPaths.chart (Z 0))).filter fun P => P.natDegree=4

lemma polys_card (L : Finset (ℕ → Frame)) : (polys L).card ≤ L.card :=
  (card_filter_le _ _).trans card_image_le

set_option exponentiation.threshold 1024 in
lemma no_high {x : ℕ} (n₀ : 2≤n) (e : x^2 ≤ n^9) :
    ¬SigmaShapeBounds.High n 160 5 x := by
  intro h
  apply h.not_ge
  rw [show 160=2*80 by decide,pow_mul x]
  apply (Nat.pow_le_pow_left e 80).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

lemma mark (n₀ : 2≤n) (e : (T 0*Y 0^2)^2≤n^9)
    (w : SigmaShapeBounds.Full n 3 160 L Y T) : SigmaStateList.Mark n (polys L) (Y 0) (T 0) := by
  obtain ⟨Z,m,v,r⟩ := w
  have u := v.2.1.nonlinear 0 (Nat.zero_le _)
  have b := u.model
  have a := u.record (v.1.fits 0 (Nat.zero_le _))
  have y := v.1.run.row 0 (Nat.zero_le _)
  refine ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ m,?_⟩,_,SigmaStateList.parameter b a y,?_⟩
  · rw [b.start_degree,u.chart_degree]
    rcases u with ⟨h,d|d⟩|⟨h,d⟩
    · simp only [total,h,d]
    · have j := (r 0 (Nat.zero_le _)).2
      rw [d] at j
      exact (no_high n₀ e (SigmaShapeBounds.large_a n₀ (by decide) y (by decide) j)).elim
    have j := (r 0 (Nat.zero_le _)).1
    rw [d] at j
    exact (no_high n₀ e (SigmaShapeBounds.large_q n₀ (by decide) y j)).elim
  rw [SigmaTurning.start,Polynomial.eval_mul,Polynomial.eval_pow,a.1,a.2]

#print axioms polys_card
#print axioms no_high
#print axioms mark
end
end SigmaRemove
