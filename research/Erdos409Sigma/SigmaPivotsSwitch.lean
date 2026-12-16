import SigmaSavingUniform

/-! For a rational derivative in lowest terms, at each finite place choose the original variable or its replacement. -/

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
open ArithmeticJacobian
open SigmaSaving (rat profit columns shared blocks slopes_det diag)
variable {A I K : Type} [Field K] {w : FinPlace ℚ}
variable {s : A → ℕ} {x y b t : I → ℕ}

def switch (x y : K) (z : Bool) := if z then y else x
def weight (x y b t : K) (z : Bool) := if z then b/t/y else 1/x

structure Valid (s : A → ℕ) (x y b t : I → ℕ) : Prop where
  par : ∀ i,0 < s i
  init : ∀ i,0 < x i
  last : ∀ i,0 < y i
  num : ∀ i,0 < b i
  den : ∀ i,0 < t i
  cop : ∀ i,(t i).Coprime (b i)

lemma choose_switch {a r c d : ℕ} (p : 0 < a) (q : 0 < r)
    (u : 0 < c) (v : 0 < d) (h : d.Coprime c) (w : FinPlace ℚ) :
    ∃ g,fee (switch (a:ℚ) r g) w.place ≤
      log (w.abv ((d:ℚ)*weight (a:ℚ) r c d g)) := by
  by_cases e : w.abv (d:ℚ)=1
  · refine ⟨false,?_⟩
    change fee (a:ℚ) w.place ≤ log (w.abv ((d:ℚ)*(1/a)))
    rw [←mul_div_assoc,mul_one]
    exact sub_nonneg.mp (SigmaExcess.initial w p e)
  have l : 0 < ord w (d:ℤ) :=
    SigmaRank.ord_strict (by omega) (by simpa only [Int.cast_natCast] using e)
  have j := SigmaRank.unit_nat l u h
  refine ⟨true,?_⟩
  change fee (r:ℚ) w.place ≤ log (w.abv ((d:ℚ)*(c/d/r)))
  rw [←mul_div_assoc,mul_div_cancel₀ _ (by positivity : (d:ℚ) ≠ 0)]
  exact sub_nonneg.mp (SigmaExcess.initial w q j)

#print axioms choose_switch
end
end SigmaPivots
