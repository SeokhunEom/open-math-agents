import SigmaSharpTwice

/-! Taking three derivatives gives the exact coefficient equations for affine motion. -/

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

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero L]
variable {A X B Y : L} {D : Derivation F L L}

def linearRows (A X B Y h s k t : L) :=
  k*Y^2+2*B*Y*t=h*(X^2+X+1)+(A+1)*(2*X+1)*s ∧
  2*k*Y*t+B*t^2=h*(2*X+1)*s+(A+1)*s^2 ∧ k*t^2=h*s^2

lemma coefficients (e : B*Y^2+1=(A+1)*(X^2+X+1)) (p : D (D A)=0) (q : D (D X)=0)
    (r : D (D B)=0) (w : D (D Y)=0) :
    linearRows A X B Y (D A) (D X) (D B) (D Y) := by
  have two : D 2=0 := by rw [← one_add_one_eq_two,map_add,Derivation.map_one_eq_zero,zero_add]
  have u : D B*Y^2+2*B*Y*D Y=D A*(X^2+X+1)+(A+1)*(2*X+1)*D X := by
    have v := congrArg D e
    simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at v
    linear_combination v
  have z : 2*D B*Y*D Y+B*(D Y)^2=D A*(2*X+1)*D X+(A+1)*(D X)^2 := by
    have v := congrArg D u
    simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
      p,q,r,w,two] at v
    linear_combination v/2
  refine ⟨u,z,?_⟩
  have v := congrArg D z
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    p,q,r,w,two] at v
  linear_combination v/3

end

#print axioms coefficients
end
end SigmaSharp
