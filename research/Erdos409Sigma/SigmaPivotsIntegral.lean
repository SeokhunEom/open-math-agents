import SigmaPivotsExponents

/-! Clear the denominators while preserving the uniform degree bound. -/

namespace SigmaPivots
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
open MvPolynomial
open SigmaLong (MatrixAt eqn eqn_bi)
open SigmaGenericPair (atPoint)
open SigmaMoving (monoValue)
open SigmaAtlas (Bidegree ZeroAt)
open SigmaSieve (Chain)
variable {d N : ℕ} {P : MvPolynomial Bool ℚ} {p : Marks}

lemma evaluate (h : P ∈ restrictDegree Bool ℚ d) (q a : ℕ → ℕ) :
    aeval (SigmaPaint.point (point q a)) P = atPoint (matrix d P) (q 0,a 0) := by
  rw [aeval_eq_eval,eval_eq',sum_subset (support h) (by
    intro z _ hz
    rw [notMem_support_iff.mp hz,zero_mul]),sum_image exps_injective.injOn]
  unfold atPoint
  refine sum_congr rfl ?_
  intro i _
  rw [Fintype.prod_bool]
  change P.coeff (exps i) * ((a 0:ℚ)^i.2.val * (q 0:ℚ)^i.1.val) = _
  simp only [monoValue,Int.cast_mul,Int.cast_pow,Int.cast_natCast,matrix]
  ring

open Polynomial in
theorem integral : ∃ n T : ℕ,∀ N ≥ T,∀ p : Marks,Short N p →
    ∃ Y : Polynomial (ℤ[X]), Bidegree n Y ∧
      ∀ a q,Chain N 3 a q → Pins p q → ZeroAt Y (q 0) (a 0) := by
  obtain ⟨d,k⟩ := equation
  refine ⟨d+1+1,d,?_⟩
  intro N b p s
  obtain ⟨P,h,i,t⟩ := k N b p s
  refine ⟨eqn (matrix d P),eqn_bi (matrix_ne h i),?_⟩
  intro a q g w
  exact SigmaLong.zero ((evaluate h q a).symm.trans (t _ _ g w))

#print axioms evaluate
#print axioms integral
end
end SigmaPivots
