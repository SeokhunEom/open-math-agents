import SigmaSharpConstant

/-! A second independent pair makes the constant area factor nonzero. -/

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
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}
variable {m n : ℕ → ℕ}

lemma coordinates (ax : axes P Q (pair u a q)) (h : X∈belongs l a q) (D : Partial l) :
    D X=D (variableAt u a)*P X+D (variableAt u q)*Q X := by
  let w := pair u a q
  let E := D - D (w true) • P - D (w false) • Q
  have t : E X=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
    rintro _ ⟨i,rfl⟩
    cases i <;> simp only [E,w,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,
      ax.1,ax.2.1,ax.2.2.1,ax.2.2.2] <;> ring
  simp only [E,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul] at t
  exact sub_eq_zero.mp (show D X-(D (w true)*P X+D (w false)*Q X)=0 by
    rw [←sub_sub];exact t)

lemma Walk.nonzero (e : Walk a q r b z c P Q)
    (g : AlgebraicIndependent (constants l) (pair u b r)) : factor P Q r b z ≠ 0 := by
  obtain ⟨D,E,t,_⟩ := SigmaTables.axes_exist g
  have p : D (variableAt u b)*E (variableAt u r)-D (variableAt u r)*E (variableAt u b)=1 := by
    change D (pair u b r true)*E (pair u b r false)-D (pair u b r false)*E (pair u b r true)=1
    rw [t.1,t.2.2.2,t.2.1,t.2.2.1,mul_one,mul_zero,sub_zero]
  rw [coordinates e.basis e.b_mem D,coordinates e.basis e.next E,
    coordinates e.basis e.next D,coordinates e.basis e.b_mem E] at p
  have m : variableAt u r ≠ 0 := mk_ne_zero.mpr
    (e.step.mono fun _ h => Nat.cast_ne_zero.mpr h.dst.qp.pos.ne')
  intro s
  have f := e.multiply
  rw [s,mul_zero,area,jac,eq_comm] at f
  have w := (mul_eq_zero.mp f).resolve_left m
  apply one_ne_zero (α:=U u)
  rw [←p]
  linear_combination (D (variableAt u a)*E (variableAt u q)-
    D (variableAt u q)*E (variableAt u a))*w

#print axioms coordinates
#print axioms Walk.nonzero
end
end SigmaSharp
