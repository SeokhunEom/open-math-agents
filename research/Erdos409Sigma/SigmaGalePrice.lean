import SigmaGaleAmplify

/-! At any place with no positive return from the probe we may use the shifted integer instead. -/

namespace SigmaGale
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaVolumeModel SigmaRelativeBudget SigmaSum
open IntermediateField
open SigmaCopies (pull pull_at)
open SigmaGenericPair (variableAt)
open SigmaTables (constants constantField plain Broad)
open SigmaLookup (rate rate_top Small)
open SigmaDune (Seed base)
open SigmaPaint (Sparse)

open SigmaExcess (excess earn earn_mean income)
open ArithmeticJacobian
variable {u : Ultrafilter ℕ} {x y : ℚ} {v : Place ℚ}
variable {n a M w : ℕ} {B ε : ℝ} {p : Place ℚ → ℝ}
variable {X Y : U u}

lemma raw (h : 0< w) (v : Place ℚ) :
    -arch v (log (w:ℝ)) ≤ log (v.abv (1/(w:ℚ)))-fee (w:ℚ) v := by
  have k : ¬SigmaDune.hit 1 v := by cases v <;> simp [SigmaDune.hit]
  simpa only [Nat.cast_one,Real.log_one,sub_zero] using SigmaDune.seed zero_lt_one h k

lemma price (a₀ : 0< a) (m : 0< M) (h : 0< w) (n : x≠0) (d : y≠0)
    (z : 0< p v → p v≤ income x (M*y/x) v) :
    ∃ i : Bool,p v+log (v.abv (a/(M:ℚ)))-arch v (log (w:ℝ))+fee (if i then x else (w:ℚ)) v ≤
      log (v.abv (if i then a*y/x else a/(M*(w:ℚ)))) := by
  by_cases b : 0< p v
  · specialize z b
    unfold SigmaExcess.income at z
    refine ⟨true,?_⟩
    change _+fee x v≤ log (v.abv (a*y/x))
    rw [show a*y/x=(a/(M:ℚ))*(M*y/x) by field_simp,map_mul,
      Real.log_mul (v.abv.pos (by positivity)).ne' (v.abv.pos (div_ne_zero (mul_ne_zero (by positivity) d) n)).ne']
    have r : 0≤ arch v (log (w:ℝ)) := by
      cases v <;> simp [arch,Real.log_natCast_nonneg]
    linarith only [z,r]
  refine ⟨false,?_⟩
  change _+fee (w:ℚ) v≤ log (v.abv (a/(M*(w:ℚ))))
  rw [show a/(M*(w:ℚ))=(a/(M:ℚ))*(1/(w:ℚ)) by field_simp,map_mul,
    Real.log_mul (v.abv.pos (by positivity)).ne' (v.abv.pos (by positivity)).ne']
  linarith only [raw h v,b]

#print axioms raw
#print axioms price
end
end SigmaGale
