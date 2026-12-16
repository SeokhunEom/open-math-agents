import SigmaOrbitTransition
import SigmaIntersectionAll

/-! A prime transition forces a Jacobian out of the small or the large space of regular elements. -/

namespace SigmaOrbit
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
open SigmaBracketBound SigmaJacobianPlane
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {x y c : U u} {S T : Set (U u)} {I J : Type} {k m : ℕ}

lemma plus (u : Ultrafilter ℕ) (a : ℕ → ℕ) :
    variableAt u (fun i => a i+1) = variableAt u a+1 := by
  rw [variableAt,variableAt,←map_one (liftQ u),←map_add]
  congr 1
  ext i
  simp

theorem escape (h : Function.Commute P Q)
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (d : FiniteDimensional (Base l) (Submodule.span (Base l) S))
    (f : FiniteDimensional (Base l) (Submodule.span (Base l) T))
    (i : S ⊆ T) (g : ∀ x∈T,x∈regular l) (one : 1∈S)
    (j : variableAt u a∈S) (k : variableAt u b∈S) (w : variableAt u q∈T)
    (z : jac P Q c (variableAt u a) (variableAt u q)=variableAt u r) :
    (∃ x∈S,∃ y∈S,jac P Q c x y∉S) ∨ (∃ x∈S,∃ y∈T,jac P Q c x y∉T) := by
  by_contra! v
  have act : Action (plane c h) (Submodule.span (Base l) S) (Submodule.span (Base l) T) := by
    refine ⟨span_stable _ ?_,Submodule.span_mono i,mixed _ ?_⟩
    · intro x hx y hy
      rw [plane_act]
      exact Submodule.subset_span (v.1 x hx y hy)
    intro x hx y hy
    rw [plane_act]
    exact Submodule.subset_span (v.2 x hx y hy)
  have le : Submodule.span (Base l) T≤(regular l).toSubmodule :=
    Submodule.span_le.mpr (fun x hx => g x hx)
  have inc : Algebra.adjoin (Base l) (Submodule.span (Base l) T : Set (U u))≤regular l :=
    Algebra.adjoin_le (fun _ h => le h)
  have aa : variableAt u (fun i => a i+1)≠0 ∧
      (variableAt u (fun i => a i+1))⁻¹∉regular l :=
    large l (e.mono fun _ t => t.src.la.le.trans (Nat.le_succ _))
  rw [plus] at aa
  obtain ⟨p,o⟩ := large (x:=r) l (e.mono fun _ t => t.dst.lq.le)
  rcases transition h act (Submodule.subset_span one) (Submodule.subset_span j)
    (Submodule.subset_span k) (Submodule.subset_span w) (SigmaBracketBound.step e)
    aa.1 p z with v|v
  · exact aa.2 (inc v)
  exact o (inc v)

#print axioms plus
#print axioms escape
end
end SigmaOrbit
