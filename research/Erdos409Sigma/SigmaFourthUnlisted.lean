import SigmaFourthInput

/-! If the next prime is a table entry then a regular bracket acquires a large denominator. -/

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

include s
lemma Window.unlisted : ¬Small u N plain r := by
  intro g
  have ax := s.dual
  have e := s.step
  have m₁ : variableAt u r∈constants l := SigmaTables.mem_constants.mpr
    ⟨small_height s.next.2,read_mk.mpr (g.map fun n => (n:ℚ))⟩
  have hr : P (variableAt u r)=0 := P.map_algebraMap ⟨_,m₁⟩
  have ha : P (variableAt u a)=1 := ax.1
  have hq : P (variableAt u q)=0 := ax.2.1
  have vq : Q (variableAt u q)=1 := ax.2.2.2
  have w := congrArg P (transition e)
  simp only [map_add,Derivation.leibniz_pow,smul_zero,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,ha,hq,hr,
    add_zero,zero_add,mul_zero,mul_one] at w
  have g : variableAt u r*jac P Q (variableAt u r) (variableAt u b) (variableAt u q)=
      variableAt u (geom ∘ q) := by
    rw [geom_lift,jac,hq,vq]
    linear_combination w
  obtain ⟨t,z,ht,hz,sum⟩ := SigmaPrimeResidue.coprime (p:=r) (h:=geom ∘ q) l
    (e.mono fun _ k => k.coprime)
  obtain ⟨_,o⟩ := large (x:=r) l (e.mono fun _ k => k.large.le)
  have m := s.regular_right
  apply o
  change (variableAt u r)⁻¹∈regular l
  rw [←g] at sum
  rw [inv_eq_of_mul_eq_one_right (show variableAt u r *
    (t+jac P Q (variableAt u r) (variableAt u b) (variableAt u q)*z)=1 by
      rw [mul_add,←mul_assoc,sum])]
  exact add_mem ht (mul_mem m hz)

#print axioms Window.unlisted
end
end SigmaFourth
