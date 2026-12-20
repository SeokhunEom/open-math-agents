import SigmaFourthStable

/-! Read small prime inputs and bound the height of the output prime. -/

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
variable (s : Window a q r b P Q A)

lemma small_height (e : boundedHeight l (rate N) X) : X∈small (rate_top l) := by
  refine mem_bddHeight.mpr ⟨(2:ℝ),?_⟩
  filter_upwards [e.2 1 zero_lt_one] with n p
  linarith

lemma geom_lift (u : Ultrafilter ℕ) (q : ℕ → ℕ) :
    variableAt u (geom ∘ q) =
      variableAt u q^4+variableAt u q^3+variableAt u q^2+variableAt u q+1 := by
  simp only [variableAt,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
    ←map_pow,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards with i
  simp [geom]

include s
lemma Window.first : variableAt u a∈piece l (rate N) A ∧
    variableAt u q∈piece l (rate N) A := by
  have m (i) : pair u a q i∈fieldAt A := le_acl _ (subset_adjoin ℚ A (s.start ⟨i,rfl⟩))
  exact ⟨⟨m true,s.ma⟩,⟨m false,s.mq⟩⟩

lemma Window.next : variableAt u r∈piece l (rate N) A := by
  have w := s.keep (H:=rate N) (.of_forall fun _ => Real.log_natCast_nonneg _)
    s.first.1 s.first.2
  have e : jac P Q (variableAt u r) (variableAt u a) (variableAt u q)=variableAt u r :=
    s.dual.norm _
  rwa [e] at w

lemma Window.output : variableAt u b ∈ free l A :=
  ⟨cofactor s.step s.start s.out,nat_mem l b⟩

lemma Window.regular_right :
    jac P Q (variableAt u r) (variableAt u b) (variableAt u q)∈regular l := by
  obtain ⟨B,p,w⟩ := raised l s.output.2
  have e := (s.keep (Y:=variableAt u b) p s.first.2 ⟨s.output.1,w⟩).2.1
  convert (regular l).neg_mem e using 1
  unfold jac
  ring

#print axioms small_height
#print axioms geom_lift
#print axioms Window.first
#print axioms Window.next
#print axioms Window.output
#print axioms Window.regular_right
end
end SigmaFourth
