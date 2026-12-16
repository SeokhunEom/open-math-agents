import SigmaSeparationPowers

/-! A multiple of an algebraic logarithmic derivative is a rational logarithmic derivative. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}

lemma rational (M : IntermediateField K L) (m : ∀ t∈M,D t∈M) (v : s∈M)
    (h : IsAlgebraic M y) (n : y≠0) (k : D y=s*y) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ x∈M, x ≠ 0 ∧ D x=d*s*x := by
  let p := minpoly M y
  let d := p.natDegree
  have d0 : 0<d := minpoly.natDegree_pos h.isIntegral
  let t := fun i => (p.coeff i).val
  have e : (∑ i ∈ range d,t i*y^i)+y^d=0 := by
    have z : aeval y p=0 := minpoly.aeval M y
    rw [aeval_eq_sum_range,sum_range_succ,(minpoly.monic h.isIntegral).coeff_natDegree,
      one_smul] at z
    exact z
  let r (i : ℕ) : M :=
    ⟨D (t i)+i*s*t i-d*s*t i,
     sub_mem (add_mem (m _ (p.coeff i).property)
       (mul_mem (mul_mem (natCast_mem _ _) v) (p.coeff i).property))
       (mul_mem (mul_mem (natCast_mem _ _) v) (p.coeff i).property)⟩
  have a : ∑ i : Fin d, r i • y^(i:ℕ)=0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => r i • y^i)]
    exact coefficient k t e
  have b := Fintype.linearIndependent_iff.mp (linearIndependent_pow (K:=M) y)
    (fun i => r i) a ⟨0,d0⟩
  refine ⟨d,d0.ne',t 0,(p.coeff 0).property,
    Subtype.coe_ne_coe.mpr (minpoly.coeff_zero_ne_zero h.isIntegral n),?_⟩
  simpa [r,sub_eq_zero] using congrArg Subtype.val b

#print axioms rational
end
end SigmaSeparation
