import SigmaTrackGrowthOrbit

/-! Denominators control the numerator of a rational square root of a product. -/

namespace SigmaTableFactor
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
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}

lemma clear {x y : ℚ} {a q : ℕ} (h : x*y^2 = (a:ℚ)*q^2) :
    y.num.natAbs^2 ∣ a*(q*(x.den*y.den))^2 := by
  have e : (x.num : ℚ) * (y.num : ℚ)^2 = a*(q:ℚ)^2*(x.den*y.den^2 : ℚ) := by
    have f : (x.den:ℚ)≠0 := by exact_mod_cast x.den_pos.ne'
    have g : (y.den:ℚ)≠0 := by exact_mod_cast y.den_pos.ne'
    rw [←Rat.num_div_den x,←Rat.num_div_den y] at h
    field_simp at h
    linear_combination h
  have v : x.num * y.num^2 = (a:ℤ)*q^2*(x.den*y.den^2 : ℤ) := by exact_mod_cast e
  have k := congrArg Int.natAbs v
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at k
  refine ⟨x.num.natAbs*x.den,?_⟩
  rw [show a*(q*(x.den*y.den))^2=a*q^2*(x.den*y.den^2)*x.den by ring,←k]
  ring

#print axioms clear
end
end SigmaTableFactor
