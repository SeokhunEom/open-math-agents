import SigmaCoarseSelection

/-! A column replacement computes the value of an individual coordinate. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

theorem replace (M : Matrix I I ℚ) (x : I → ℚ) (j : I) :
    (M.updateCol j (M *ᵥ x)).det=M.det*x j := by
  rw [←cramer_apply,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,
    smul_mulVec,one_mulVec]
  rfl

lemma integral (h : ∀ i j,padicNorm p (M i j) ≤ 1) : padicNorm p M.det≤1 := by
  rw [det_apply']
  apply padicNorm.sum_le' _ zero_le_one
  intro σ _
  rw [padicNorm.mul]
  have v (s : Finset I) : padicNorm p (∏ i∈s,M (σ i) i)≤1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s n ih =>
      rw [prod_insert n,padicNorm.mul]
      exact (mul_le_mul_of_nonneg_left ih (padicNorm.nonneg _)).trans (by
        rw [mul_one];exact h _ _)
  exact (mul_le_mul_of_nonneg_left (v univ) (padicNorm.nonneg _)).trans
    (by rw [mul_one];exact padicNorm.of_int _)

#print axioms replace
#print axioms integral
end
end SigmaMinor
