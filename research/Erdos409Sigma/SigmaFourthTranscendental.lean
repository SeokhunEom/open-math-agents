import SigmaFourthUnlisted

/-! A large rough squared factor after a fourth-power transition must be transcendental over two independent short inputs. -/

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

include s in
lemma Window.impossible (h : Function.Commute P Q) : False := by
  have : FiniteDimensional (constants l) (low l A) := s.finite
  have i : high l A≤(ringAt l).toSubmodule :=
    Submodule.span_le.mpr (fun _ v => SigmaTables.includes v.2)
  have j : Algebra.adjoin (constants l) (high l A : Set (U u))≤ ringAt l :=
    Algebra.adjoin_le fun _ v => i v
  have p := s.step.mono fun _ z => z.pos
  have e : (plane (variableAt u r) h).act (variableAt u a) (variableAt u q)=variableAt u r := by
    rw [plane_act]
    exact s.dual.norm _
  exact SigmaTables.exclude p s.unlisted l (j (SigmaGeometric.fourth (s.action h)
    (Submodule.subset_span ⟨one_mem _,SigmaOrbit.one_boundedHeight l⟩)
    (Submodule.subset_span s.first.1) (Submodule.subset_span s.first.2)
    (Submodule.subset_span s.output) e (transition s.step)
    (mk_ne_zero.mpr (p.mono fun _ t => Nat.cast_ne_zero.mpr t.ne'))))

theorem transcendental
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (constants l) (pair u a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mq : boundedHeight l (rate N) (variableAt u q)) :
    Transcendental (Surface l (pair u a q)) (variableAt u r) := by
  intro z
  obtain ⟨A,f,t,j,m⟩ := SigmaTables.presentation z
  obtain ⟨P,Q,ax,c⟩ := SigmaTables.axes_exist g
  have i := SigmaTables.arbitrary g (by
    intro b
    cases b
    · exact small_height mq
    exact small_height ma)
  have w : Window a q r b P Q A := ⟨h,d,i,ma,mq,ax,f,t,j,m⟩
  exact w.impossible c

#print axioms Window.impossible
#print axioms transcendental
end
end SigmaFourth
