import SigmaTablesThird
import SigmaPrimeResidueAll

/-! A base read from a subpower list already makes the output cofactor a witness to a large pole. -/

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

lemma read_base (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (l : Tendsto N u atTop) (h : Small u N plain r) :
    variableAt u r∈constants l := by
  refine mem_constants.mpr ⟨?_,read_mk.mpr (h.map fun n => (n:ℚ))⟩
  apply mk_mem_bddHeight.mpr
  refine ⟨(2:ℕ),?_⟩
  filter_upwards [e] with i hi
  rw [log_nat hi.dst.qp.pos.ne',rate,←Real.log_pow,←Nat.cast_pow]
  exact log_le_nat hi.dst.qp.pos hi.dst.base

lemma pole (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (ax : axes P Q (pair u a q)) (h : Small u N plain r) :
    jac P Q (variableAt u r) (variableAt u b) (variableAt u q) ∉ regular l := by
  have hr : P (variableAt u r)=0 := P.map_algebraMap ⟨_,read_base e l h⟩
  have ha : P (variableAt u a)=1 := ax.1
  have hq : P (variableAt u q)=0 := ax.2.1
  have vq : Q (variableAt u q)=1 := ax.2.2.2
  have w := congrArg P (SigmaBracketBound.step e)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,ha,hq,hr,
    add_zero,zero_add,mul_zero,mul_one] at w
  have g : variableAt u r*jac P Q (variableAt u r) (variableAt u b) (variableAt u q)=
      variableAt u (SigmaThreeMin.phi ∘ q) := by
    rw [SigmaTwoPartials.phi_lift,jac,hq,vq]
    linear_combination w
  obtain ⟨t,z,ht,hz,sum⟩ := SigmaPrimeResidue.coprime (p:=r) (h:=SigmaThreeMin.phi ∘ q) l
    (e.mono fun _ k => k.unit_b.2.symm)
  obtain ⟨_,o⟩ := large (x:=r) l (e.mono fun _ k => k.dst.lq.le)
  intro m
  apply o
  change (variableAt u r)⁻¹∈regular l
  rw [←g] at sum
  rw [inv_eq_of_mul_eq_one_right (show variableAt u r *
    (t+jac P Q (variableAt u r) (variableAt u b) (variableAt u q)*z)=1 by
      rw [mul_add,←mul_assoc,sum])]
  exact add_mem ht (mul_mem m hz)

#print axioms read_base
#print axioms pole
end
end SigmaTables
