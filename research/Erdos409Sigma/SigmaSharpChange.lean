import SigmaSharpCancel

/-! Use the second transition to compute the change of normalized area on the algebraic surface. -/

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

abbrev area (P Q : Partial l) (r m n : ℕ → ℕ) :=
  jac P Q (variableAt u r) (variableAt u m) (variableAt u n)

def factor (P Q : Partial l) (r b z : ℕ → ℕ) := area P Q r b r / variableAt u z

variable (e : Walk a q r b z c P Q)
include e

lemma Walk.multiply : variableAt u z * factor P Q r b z = area P Q r b r := by
  have n : variableAt u z≠0 := mk_ne_zero.mpr
    (e.step'.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  exact mul_div_cancel₀ _ n

lemma Walk.factor_mem : factor P Q r b z ∈ belongs l a q := by
  apply div_mem _ e.next'
  have k := coord_mem e.basis e.next e.b_mem e.next
  rw [eval_coord] at k
  exact k

lemma Walk.change :
    variableAt u (SigmaThreeMin.phi ∘ r) * factor P Q r b z =
      variableAt u z * area P Q r c r + (2*variableAt u c)*area P Q r z r := by
  have n : variableAt u z≠0 := mk_ne_zero.mpr
    (e.step'.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  apply mul_left_cancel₀ n
  rw [mul_left_comm,e.multiply,SigmaTwoPartials.phi_lift]
  have p := congrArg P (SigmaBracketBound.step e.step')
  have q' := congrArg Q (SigmaBracketBound.step e.step')
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at p q'
  unfold area jac
  linear_combination (variableAt u r)*(P (variableAt u r))*q' -
    (variableAt u r)*(Q (variableAt u r))*p

#print axioms Walk.multiply
#print axioms Walk.change
end
end SigmaSharp
