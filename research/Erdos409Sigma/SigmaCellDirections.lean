import SigmaCellReading

/-! Algebraic independence tested by two tangent directions over the field of a label. -/

namespace SigmaCell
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaGenericPair (pair column atPoint evaluate)
variable {I J K H : Type} {B : ℕ → ℕ} {c : ℕ → J} {f : ℕ → I} {t : ℕ → K}
variable {a q r p x y : ℕ → ℕ} {d n m k : ℕ}
abbrev Tangent (l : Tendsto N u atTop) (c : ℕ → J) :=
  Derivation (localField l c) (U u) (U u)

lemma movable (l : Tendsto N u atTop) (m : ¬Small u N c x) :
    ∃ D : Tangent l c,D (variableAt u x) = 1 := by
  have t : ¬ IsAlgebraic (localField l c) (variableAt u x) :=
    fun h => m ((read_nat l).mp (closed le_rfl h))
  rw [isAlgebraic_iff_deriv_zero] at t
  push Not at t
  obtain ⟨D,n⟩ := t
  exact ⟨(D (variableAt u x))⁻¹ • D,inv_mul_cancel₀ n⟩

lemma frozen (g : ¬AlgebraicIndependent (localField l c) (pair u x y))
    {D : Tangent l c} (m : D (variableAt u x)=1)
    (E : Tangent l c) (e : E (variableAt u x)=0) :
    E (variableAt u y)=0 := by
  by_contra n
  apply g
  apply algebraicIndependent_iff_deriv.mpr
  intro f
  let t := (f false-f true*D (variableAt u y))/E (variableAt u y)
  refine ⟨f true • D+t • E,?_⟩
  intro i
  cases i
  · change f true*D (variableAt u y)+t*E (variableAt u y)=_
    simp only [t,div_mul_cancel₀ _ n]
    ring
  change f true*D (variableAt u x)+t*E (variableAt u x)=_
  rw [m,e,mul_one,mul_zero,add_zero]

lemma reversed (g : ¬AlgebraicIndependent (localField l c) (pair u x y)) :
    ¬AlgebraicIndependent (localField l c) (pair u y x) := by
  intro h
  have e : pair u x y=(pair u y x) ∘ Bool.not := by funext i;cases i <;> rfl
  apply g
  rw [e]
  exact h.comp _ (by intro i j h;cases i <;> cases j <;> simp_all)

#print axioms movable
#print axioms frozen
#print axioms reversed
end
end SigmaCell
