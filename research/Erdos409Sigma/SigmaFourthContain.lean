import SigmaFourthStep
import SigmaShortRankPieces

/-! The cofactor is in the same finite presentation as the output prime. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaTables (constants plain input Surface Broad Partial axes jac ringAt)
open SigmaOrbit (piece boundedHeight)
open SigmaGenericPair (pair)
open SigmaJacobianPlane (plane plane_act)
open SigmaBracketBound (fieldAt)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {A : Set (U u)} {X Y : U u} {H : ℕ → ℝ}

lemma cofactor (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (i : Set.range (pair u a q) ⊆ A) (j : variableAt u r∈fieldAt A) :
    variableAt u b∈fieldAt A := by
  have m (z) : pair u a q z∈fieldAt A := le_acl _ (subset_adjoin ℚ A (i ⟨z,rfl⟩))
  have p : variableAt u a∈fieldAt A := m true
  have t : variableAt u q∈fieldAt A := m false
  have z : variableAt u r≠0 :=
    mk_ne_zero.mpr (h.mono fun _ s => Nat.cast_ne_zero.mpr s.pos.ne')
  have e := eq_sub_of_add_eq (transition h)
  rw [(eq_div_iff (pow_ne_zero 2 z)).mpr e]
  exact div_mem (sub_mem (mul_mem (add_mem p (one_mem _))
    (add_mem (add_mem (add_mem (add_mem (pow_mem t 4) (pow_mem t 3))
      (pow_mem t 2)) t) (one_mem _))) (one_mem _)) (pow_mem j 2)

lemma raised (l : Tendsto N u atTop) (p : X∈regular l) :
    ∃ B : ℕ → ℝ,(∀ᶠ i in u,0≤ B i) ∧ boundedHeight l B X := by
  refine ⟨fun i => max 0 (height (X.rep i)),.of_forall fun i => le_max_left _ _,p,?_⟩
  intro c h
  filter_upwards with i
  exact (sub_nonpos.mpr (le_max_right ..)).trans
    (mul_nonneg h.le (Real.log_natCast_nonneg _))

#print axioms cofactor
#print axioms raised
end
end SigmaFourth
