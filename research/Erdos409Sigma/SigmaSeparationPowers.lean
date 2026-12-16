import SigmaSeparationRecovery

/-! Comparing the constant coefficient after differentiating a monic equation. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
open Finset
variable {D : Derivation K L L} {s y : L}

lemma powers (k : D y=s*y) (i : ℕ) : D (y^i)=i*s*y^i := by
  induction i with
  | zero => simp
  | succ i h =>
    rw [pow_succ,Derivation.leibniz,h,k,Nat.cast_succ]
    simp only [smul_eq_mul]
    ring

lemma coefficient (k : D y=s*y) {d : ℕ} (t : ℕ → L)
    (e : (∑ i ∈ range d, t i*y^i)+y^d=0) :
    (∑ i ∈ range d, (D (t i)+i*s*t i-d*s*t i)*y^i)=0 := by
  have u : (∑ i ∈ range d, D (t i*y^i))+d*s*y^d=0 := by
    rw [←map_sum,←powers k,←map_add,e,map_zero]
  calc
    _ = ((∑ i ∈ range d, D (t i*y^i))+d*s*y^d) -
        d*s*((∑ i ∈ range d, t i*y^i)+y^d) := by
          rw [mul_add,add_sub_add_right_eq_sub,mul_sum,←sum_sub_distrib]
          apply sum_congr rfl
          intro i _
          rw [Derivation.leibniz,powers k]
          simp only [smul_eq_mul]
          ring
    _ = 0 := by rw [u,e,mul_zero,sub_zero]

#print axioms powers
#print axioms coefficient
end
end SigmaSeparation
