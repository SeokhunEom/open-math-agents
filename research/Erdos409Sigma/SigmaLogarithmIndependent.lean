import SigmaLogarithmGrouped

/-! A nonzero exponential and a logarithmic coordinate are algebraically independent in characteristic zero. -/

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
variable [CharZero K] [CharZero F]

theorem independent (a : d x=x) (b : d y=1) (v : x≠0) :
    AlgebraicIndependent F (fun i : Bool => if i then x else y) := by
  let f : (Bool →₀ ℕ) → ℕ × ℕ := fun m => (m true,m false)
  have n : Function.Injective f := by
    intro m n h
    ext j
    cases j
    · exact congrArg Prod.snd h
    exact congrArg Prod.fst h
  rw [IntermediateField.ai_iff_li_monomials]
  convert (grouped a b v).comp f n using 1
  funext m
  rw [Function.comp_apply,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_bool]
  simp [f]

#print axioms independent
end
end SigmaLogarithm
