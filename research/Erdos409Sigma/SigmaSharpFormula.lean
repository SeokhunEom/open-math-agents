import SigmaSharpDerivatives

/-! The third square base is a rational function of the first pair and the second base. -/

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
variable {G : IntermediateField (constants l) (U u)}

lemma Walk.rational (e : Walk a q r b z c P Q)
    (g : AlgebraicIndependent (constants l) (pair u b r))
    (x : variableAt u a∈G) (y : variableAt u q∈G) (w : variableAt u r∈G) :
    variableAt u z∈G := by
  have t := derivatives e.basis x y e.b_mem (output e.step x y w)
  have v := derivatives e.basis x y e.next w
  have j : area P Q r b r∈G :=
    mul_mem w (sub_mem (mul_mem t.1 v.2) (mul_mem t.2 v.1))
  rw [(eq_div_iff (e.nonzero g)).mpr e.multiply]
  exact div_mem j (G.algebraMap_mem ⟨_,e.constant_factor⟩)

lemma Walk.expression (e : Walk a q r b z c P Q) :
    let A := variableAt u a
    let X := variableAt u q
    let Y := variableAt u r
    let Z := variableAt u z
    (X^2+X+1)*Q Y-(A+1)*(2*X+1)*P Y=Y*Z*factor P Q r b z := by
  intro A X Y Z
  dsimp only [A,X,Y,Z]
  rw [mul_assoc (variableAt u r) (variableAt u z),e.multiply]
  have h := SigmaBracketBound.step e.step
  have j := congrArg P h
  have k := congrArg Q h
  have p : P (variableAt u a)=1 := e.basis.1
  have t : P (variableAt u q)=0 := e.basis.2.1
  have v : Q (variableAt u a)=0 := e.basis.2.2.1
  have w : Q (variableAt u q)=1 := e.basis.2.2.2
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    p,t] at j
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,
    v,w] at k
  unfold area jac
  linear_combination (P (variableAt u r))*k-(Q (variableAt u r))*j

#print axioms Walk.rational
#print axioms Walk.expression
end
end SigmaSharp
