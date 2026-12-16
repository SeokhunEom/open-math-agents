import SigmaPencilGridCommon

/-! Test a polynomial on the grid by arbitrary linear functionals on its coefficient field. -/

namespace SigmaPencilGrid
noncomputable section
open Filter Finset Module MvPolynomial
open scoped Classical
variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
variable {T I J : Type} [Fintype I] [DecidableEq I]

def castPoint (K : Type) [Field K] (n : T → ℕ) : T → K := fun i => n i

lemma eval_scalar (p : MvPolynomial T K) (n : T → ℕ) :
    MvPolynomial.eval (castPoint L n) (p.map (algebraMap K L)) =
    algebraMap K L (MvPolynomial.eval (castPoint K n) p) := by
  induction p using MvPolynomial.induction_on <;> simp_all [castPoint]

def test (g : L →ₗ[K] K) (p : MvPolynomial T L) : MvPolynomial T K :=
  ∑ m∈p.support,MvPolynomial.monomial m (g (p.coeff m))

lemma test_eval (g : L →ₗ[K] K) (p : MvPolynomial T L) (n : T → ℕ) :
    MvPolynomial.eval (castPoint K n) (test g p) =
      g (MvPolynomial.eval (castPoint L n) p) := by
  conv_rhs => rw [p.as_sum,map_sum,map_sum]
  rw [test,map_sum]
  apply sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial,MvPolynomial.eval_monomial]
  let r := m.prod fun i k => castPoint K n i ^ k
  have h : m.prod (fun i k => castPoint L n i ^ k)=algebraMap K L r := by
    simp [r,Finsupp.prod,castPoint]
  rw [h,mul_comm (p.coeff m),←Algebra.smul_def,map_smul,smul_eq_mul]
  exact mul_comm _ _

#print axioms eval_scalar
#print axioms test_eval
end
end SigmaPencilGrid
