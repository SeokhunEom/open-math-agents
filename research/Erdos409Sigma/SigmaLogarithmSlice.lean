import SigmaLogarithmWeights

/-! Powers of an element whose derivative is one are linearly independent. -/

namespace SigmaLogarithm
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
open Module.End SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K] {d : Derivation F K K}
variable {x y : K}
variable [CharZero K]

lemma linear (b : d y=1) : LinearIndependent F (fun i : ℕ => y^i) := by
  have t : Transcendental F y :=
    fun c => one_ne_zero (b.symm.trans (deriv_zero_of_isAlgebraic d c))
  have h : AlgebraicIndependent F (fun _ : Unit => y) :=
    algebraicIndependent_unique_type_iff.mpr t
  have s := (IntermediateField.ai_iff_li_monomials.mp h).comp
    (fun i : ℕ => Finsupp.single () i) (by
      intro m n e
      simpa using DFunLike.congr_fun e ())
  convert s using 1
  funext i
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_unique]
  simp

lemma row (b : d y=1) (v : x≠0) (i : ℕ) :
    LinearIndependent F (fun j : ℕ => x^i*y^j) := by
  exact (linear b).map' (LinearMap.mulLeft F (x^i))
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ (pow_ne_zero _ v)))

#print axioms linear
#print axioms row
end
end SigmaLogarithm
