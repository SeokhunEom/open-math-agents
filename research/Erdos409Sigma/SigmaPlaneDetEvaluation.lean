import SigmaPlaneDetMonomials

/-! The weight bound applies to arbitrary integer polynomial evaluations in one residue box. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

lemma polynomials (w : Weight ι t) (v : ι → Fin 2 → ℤ)
    (h : ∀ i j,(p:ℤ)∣v i j) (P : ι → Param 2) :
    (p:ℤ)^t∣(Matrix.of fun i j => eval (v j) (P i)).det := by
  let f : MultilinearMap ℤ (fun _ : ι => ι → ℤ) ℤ :=
    (Matrix.detRowAlternating : (ι → ℤ) [⋀^ι]→ₗ[ℤ] ℤ).toMultilinearMap
  let g := fun (i : ι) (e : Exponent) (j : ι) => (P i).coeff e*∏ k,v j k^e k
  have e : (Matrix.of fun i j => eval (v j) (P i)).det=
      f (fun i => ∑ d∈(P i).support,g i d) := by
    apply congrArg f
    funext i j
    rw [Finset.sum_apply]
    exact MvPolynomial.eval_eq' _ _
  rw [e,MultilinearMap.map_sum_finset]
  exact dvd_sum (fun e _ => single w v h e (fun i => (P i).coeff (e i)))

#print axioms polynomials
end
end SigmaPlaneDet
