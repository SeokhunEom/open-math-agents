import SigmaCertificatesSurvive

/-! Divisibility of a monomial determinant in two variables. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

abbrev Exponent := Fin 2 →₀ ℕ

def order (e : Exponent) := e 0+e 1

def Weight (ι : Type) [Fintype ι] (t : ℕ) :=
  ∀ (e : ι → Exponent),Function.Injective e → t ≤ ∑ i,order (e i)

def values (e : ι → Exponent) (v : ι → Fin 2 → ℤ) : Matrix ι ι ℤ :=
  Matrix.of fun i j => ∏ h,v j h^e i h

lemma factors (v : ι → Fin 2 → ℤ) (h : ∀ i j,(p:ℤ)∣v i j)
    (e : ι → Exponent) :
    (p:ℤ)^(∑ i,order (e i))∣(values e v).det := by
  choose u z using h
  have a : values e v=Matrix.of
      (fun i j => (p:ℤ)^order (e i) * values e u i j) := by
    ext i j
    simp only [values,of_apply,Fin.prod_univ_two,order,pow_add,z,mul_pow]
    ring
  rw [a,det_mul_column,Finset.prod_pow_eq_pow_sum]
  exact dvd_mul_right _ _

lemma single (w : Weight ι t) (v : ι → Fin 2 → ℤ)
    (h : ∀ i j,(p:ℤ)∣v i j) (e : ι → Exponent) (c : ι → ℤ) :
    (p:ℤ)^t∣(Matrix.of fun i j => c i*∏ k,v j k^e i k).det := by
  rw [show (Matrix.of fun i j => c i*∏ k,v j k^e i k) =
      (Matrix.of fun i j => c i*values e v i j) from rfl,det_mul_column]
  apply dvd_mul_of_dvd_right
  by_cases m : Function.Injective e
  · exact (pow_dvd_pow _ (w e m)).trans (factors v h e)
  obtain ⟨i,j,k,n⟩ := Function.not_injective_iff.mp m
  have a : (values e v).det=0 := by
    apply Matrix.detRowAlternating.map_eq_zero_of_eq _ _ n
    funext b
    simp only [values,of_apply,k]
  rw [a]
  exact dvd_zero _

#print axioms factors
#print axioms single
end
end SigmaPlaneDet
