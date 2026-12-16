import SigmaWideMargins
import SigmaWideRun

/-! Product savings give the required coordinate bounds and margins at every position. -/

namespace SigmaWide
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma Track.sizes (l : Tendsto N u atTop) :
    (∀ᶠ i in u,rate (t.A v) i + rate (t.Q v) i-2*rate N i ≤ gap d e * rate N i) ∧
      cap u N (t.A v) ∧ cap u N (t.Q v) := by
  simp only [SigmaBand.cap,←eventually_and]
  filter_upwards [l.eventually (eventually_gt_atTop 0),t.single v,
    (rate_top l).eventually (eventually_gt_atTop 0)] with i p c k
  obtain ⟨ha,hq,j,y,_,s⟩ := c
  have g := mul_pos (sub_pos.mpr (room t.width).2.2) k
  have m := s.logarithm t.width j y p
  unfold rate at g ⊢
  refine ⟨m,⟨ha.pos,?_⟩,hq.pos,?_⟩
  · linarith only [m,g,log_le_nat p y.le]
  linarith only [m,g,log_le_nat p j.le]

lemma Track.margins (l : Tendsto N u atTop) :
    margin u N (gap d e) (t.A v) (t.Q v) (t.Q (v+1)) ∧
    slack u N (t.A v) (t.Q v) (t.Q (v+1)) := by
  rw [SigmaBand.margin,slack,←eventually_and]
  filter_upwards [(t.sizes v l).1,t.single (v+1),l.eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_gt_atTop 0)] with i h s p t₀
  have g := mul_pos (sub_pos.mpr (room t.width).2.2) t₀
  have b := log_le_nat p s.2.2.2.1.le
  unfold rate at h g ⊢
  constructor <;> linarith only [h,b,g]

#print axioms Track.sizes
#print axioms Track.margins
end
end SigmaWide
