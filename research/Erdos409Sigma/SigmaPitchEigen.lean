import SigmaPitchFrequencies

/-! Two nonzero eigenvectors with nonrational constant slope are algebraically independent. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaRank (ld_mul)
open IntermediateField
variable {K : Type} [Field K] [CharZero K] {s : ℚ} {q r a z : K}
variable (δ : Derivation ℚ K K)
open Finset MvPolynomial
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {E : IntermediateField ℚ K} {c : K}

def linear (h : ∀ x∈E,δ x=0) : Module.End E K where
  toFun := δ
  map_add' := map_add δ
  map_smul' := by
    intro b x
    change δ (b.val*x)=b.val*δ x
    rw [δ.leibniz,h _ b.property,smul_zero,add_zero,smul_eq_mul]

lemma independent (h : ∀ x∈E,δ x=0) (hc : c∈E) (n : ∀ s : ℚ,c≠(s:K))
    (hq : q≠0) (hr : r≠0) (a : δ q=q) (b : ld δ r=c) :
    AlgebraicIndependent E (pair q r) := by
  have m (i) : frequency c i∈E := add_mem (E.natCast_mem _) (mul_mem (E.natCast_mem _) hc)
  let g (i : Index) : E := ⟨_,m i⟩
  have inj : Function.Injective g := fun _ _ e => unique n (congrArg Subtype.val e)
  let : Module.IsTorsionFree E K := DivisionSemiring.to_moduleIsTorsionFree
  apply criteria
  apply (linear δ h).eigenvectors_linearIndependent' g inj
  intro i
  rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
  exact ⟨eigen δ hq hr a b i,mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hr)⟩

#print axioms linear
#print axioms independent
end
end SigmaPitch
