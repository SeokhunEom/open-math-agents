import SigmaTrack2Equations

/-! For a quartic chain a dependent pair must have the square base as the smaller prime. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}
open SigmaRigidPaths (Seen Matches OnAny charts)
open SigmaTurning (Frame total)
open Polynomial
variable {L : ℕ → Finset (ℕ → Frame)} {Z : ℕ → ℕ → Frame}
variable {X Y' : ℕ → ℕ} {J₀ : Type} {c : ℕ → J₀}

def Track.pure (t : Track u N) (l : Tendsto N u atTop) (v : ℤ) :=
  AlgebraicIndependent (constants l) (pair u (t.A v) (t.Q v))

variable (t : Track u N) (v : ℤ)

lemma Track.high (l : Tendsto N u atTop) :
    ∀ᶠ i in u,t.Q v i ≤ SigmaTall.high 24 (N i) := by
  filter_upwards [t.cap v (1/2) (by norm_num),t.step v,l.eventually (eventually_gt_atTop 0)]
    with i c s p
  have g : rate N i≤rate (t.A v) i := log_le_nat p s.src.la.le
  have b : 24*rate (t.Q v) i ≤ 47*rate N i := by
    linarith only [c,g,show 0≤rate N i from Real.log_natCast_nonneg _]
  rw [SigmaTall.high_spec (by decide)]
  have m := s.src.qp.pos
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  push_cast
  rw [Real.log_pow,Real.log_pow]
  norm_num
  exact b

lemma Track.minimum (l : Tendsto N u atTop) (g : ¬t.pure l v) :
    ∀ᶠ i in u,min (t.Q v i) (t.A v i)=t.Q v i := by
  by_contra e
  apply g
  apply SigmaTables.original
  apply SigmaCofactor.generic l
  apply SigmaTallFlip.avoid l (le_refl 24) (t.pairs v |>.map Prod.swap
    (show ∀ᶠ i in u,SigmaCofactor.start
      (suffix t.Q v) (suffix t.A v) 0 i=(t.A v i,t.Q v i).swap from
        .of_forall fun i => by simp [suffix]))
  filter_upwards [Ultrafilter.eventually_not.mpr e,t.single v,t.high v l,t.chain v] with i e m b k
  refine ⟨?_,b,?_⟩
  · change t.A v i^3≤N i^5
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show t.A v i≤t.Q v i by omega) 2)).trans m.2.2.2.2.1
  simpa only [suffix,Nat.cast_zero,add_zero,Prod.swap_prod_mk] using SigmaSlab.two (i:=0) k (by decide)

#print axioms Track.high
#print axioms Track.minimum
end
end SigmaTrack3
