import SigmaSavingProfit

/-! Compute a logarithmic determinant by dividing each column by its coordinate and splitting a block triangular matrix. -/

namespace SigmaSaving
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
variable {A I J K : Type} [Field K] [CharZero K]
variable [Fintype I] [Fintype J]

def slopes (d : I → Derivation ℚ K K) (f : I → K) :=
  Matrix.of fun i j => d i (f j) / f j

lemma slopes_det (d : I → Derivation ℚ K K) (f : I → K) :
    logdet d f = (slopes d f).det := by
  have h := Matrix.det_mul_row (fun j => (f j)⁻¹) (Matrix.of fun i j => d i (f j))
  rw [prod_inv_distrib,mul_comm] at h
  simpa only [logdet,ordinary,div_eq_mul_inv,mul_comm,slopes,Matrix.of_apply] using h.symm

omit [CharZero K] in
lemma blocks (M : Matrix (I ⊕ J) (I ⊕ J) K)
    (h : (∀ i j,M (.inl i) (.inr j)=0) ∨ (∀ j i,M (.inr j) (.inl i)=0)) :
    M.det = M.toBlocks₁₁.det * M.toBlocks₂₂.det := by
  have m := congrArg Matrix.det (Matrix.fromBlocks_toBlocks M).symm
  rcases h with a|b
  · have g : M.toBlocks₁₂ = 0 := by ext i j; exact a i j
    rw [g,Matrix.det_fromBlocks_zero₁₂] at m
    exact m
  have g : M.toBlocks₂₁ = 0 := by ext j i; exact b j i
  rw [g,Matrix.det_fromBlocks_zero₂₁] at m
  exact m

omit [CharZero K] in
lemma diag (M : Matrix I I K) (d : I → K) (h : ∀ i j,M i j = if i=j then d j else 0) :
    M.det = ∏ i,d i := by
  have w : M = Matrix.diagonal d := by
    ext i j
    by_cases s : i = j <;> simp [h,s]
  rw [w,Matrix.det_diagonal]

#print axioms slopes_det
#print axioms blocks
#print axioms diag
end
end SigmaSaving
