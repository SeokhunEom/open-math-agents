import SigmaTablesSurface

/-! Over moving constants a transition again forces some Jacobian to escape both the indicated bounds taken together. -/

namespace SigmaTables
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
open SigmaBracketBound (fieldAt finite_mem base_iff alg_deriv)
open SigmaJacobianPlane
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight piece)
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y c s : U u} {S T A : Set (U u)} {k m : ℕ}
variable {z : Bool → U u} {H : ℕ → ℝ}
variable {P Q : Partial l}

theorem escape (h : Function.Commute P Q)
    (da : ¬ Small u N plain a) (dr : ¬ Small u N plain r)
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (d : FiniteDimensional (constants l) (Submodule.span (constants l) S))
    (f : FiniteDimensional (constants l) (Submodule.span (constants l) T))
    (i : S ⊆ T) (g : ∀ x∈T,x∈regular l) (one : 1∈S)
    (j : variableAt u a∈S) (k : variableAt u b∈S) (w : variableAt u q∈T)
    (z : jac P Q c (variableAt u a) (variableAt u q)=variableAt u r) :
    (∃ x∈S,∃ y∈S,jac P Q c x y∉S) ∨ (∃ x∈S,∃ y∈T,jac P Q c x y∉T) := by
  by_contra! v
  have act : SigmaOrbit.Action (plane c h) (Submodule.span (constants l) S) (Submodule.span (constants l) T) := by
    refine ⟨span_stable _ ?_,Submodule.span_mono i,SigmaOrbit.mixed _ ?_⟩
    · intro x hx y hy
      rw [plane_act]
      exact Submodule.subset_span (v.1 x hx y hy)
    intro x hx y hy
    rw [plane_act]
    exact Submodule.subset_span (v.2 x hx y hy)
  have le : Submodule.span (constants l) T≤(ringAt l).toSubmodule :=
    Submodule.span_le.mpr (fun x hx => includes (g x hx))
  have inc : Algebra.adjoin (constants l) (Submodule.span (constants l) T : Set (U u))≤ringAt l :=
    Algebra.adjoin_le (fun _ h => le h)
  have aa : variableAt u (fun i => a i+1)≠0 ∧
      (variableAt u (fun i => a i+1))⁻¹∉regular l :=
    large l (e.mono fun _ t => t.src.la.le.trans (Nat.le_succ _))
  rw [SigmaOrbit.plus] at aa
  have ha : (variableAt u a+1)⁻¹∉ringAt l := by
    rw [←SigmaOrbit.plus]
    refine SigmaTables.exclude (q:=fun i => a i+1) (.of_forall fun _ => Nat.succ_pos _) ?_ l
    intro v
    apply da
    simpa only [Nat.add_sub_cancel] using v.map (fun t => t-1)
  have hr := SigmaTables.exclude (e.mono fun _ t => t.dst.qp.pos) dr l
  have p := (large (x:=r) l (e.mono fun _ t => t.dst.lq.le)).1
  rcases SigmaOrbit.transition h act (Submodule.subset_span one) (Submodule.subset_span j)
    (Submodule.subset_span k) (Submodule.subset_span w) (SigmaBracketBound.step e)
    aa.1 p z with v|v
  · exact ha (inc v)
  exact hr (inc v)

#print axioms escape
end
end SigmaTables
