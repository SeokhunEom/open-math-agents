import SigmaSharpMoving

/-! Two consecutive square bases test whether a Hamiltonian is constant on the input surface. -/

namespace SigmaSharp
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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {e : Samples u v N a q T k K t} {g : I → Choice t}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}

lemma zero_partials {w : Bool → U u} (ax : axes P Q w)
    (h : IsAlgebraic (Surface l w) X) (p : P X=0) (g : Q X=0) :
    X∈constants l := by
  apply SigmaTables.algebraic
  apply isAlgebraic_iff_deriv_zero.mpr
  intro D
  let E := D - D (w true) • P - D (w false) • Q
  have t : E X=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin h
    rintro _ ⟨i,rfl⟩
    cases i <;> simp only [E,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
      ax.1,ax.2.1,ax.2.2.1,ax.2.2.2] <;> ring
  simpa only [E,Derivation.sub_apply,Derivation.smul_apply,p,g,smul_zero,sub_zero] using t

lemma Patch.transverse (f : Patch a q r b P Q) (t : X∈belongs l a q)
    (e : velocity (coord (variableAt u r) P Q X) q=0)
    (h : velocity (coord (variableAt u r) P Q X) r=0) : X∈constants l := by
  have n : variableAt u r≠0 := mk_ne_zero.mpr
    (f.step.mono fun _ z => Nat.cast_ne_zero.mpr z.dst.qp.pos.ne')
  have w : Q (variableAt u q)=1 := f.basis.2.2.2
  have v : P (variableAt u q)=0 := f.basis.2.1
  rw [velocity,eval_coord,w,v,mul_one,mul_zero,sub_zero] at e
  have p := (mul_eq_zero.mp e).resolve_left n
  rw [velocity,eval_coord,p,zero_mul,zero_sub] at h
  exact zero_partials f.basis (mem_acl.mp t) p
    ((mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h).resolve_left n))).resolve_right f.moving)

#print axioms zero_partials
#print axioms Patch.transverse
end
end SigmaSharp
