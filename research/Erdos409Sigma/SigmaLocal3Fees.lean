import SigmaVolume3Shared

/-! Pay the logarithmic support of the two extra integral coordinates. -/

namespace SigmaLocal3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
open SigmaThreeMin (phi)
open SigmaVolume3 (Good Profit view coeff logs)
variable {n M a q b r c z t w : ℕ} {x : Fin 3 → ℚ} {y : ℚ} {v : FinPlace ℚ}


lemma triple_fee {u d e : ℚ} (f : d=e*(1/q)*(1/t)) (p : 0<q) (r : 0<t) (n : d≠0)
    (h : 0≤ SigmaExcess.income u e v.place) :
    0 ≤ log (v.abv d)-penalty v.place ![u,(q:ℚ),(t:ℚ)] := by
  have b : (1/(q:ℚ))≠0 := by positivity
  have g : (1/(t:ℚ))≠0 := by positivity
  have y : e*(1/q)≠0 := left_ne_zero_of_mul (f ▸ n)
  have u₀ : e≠0 := left_ne_zero_of_mul y
  have a := SigmaSaving.fees v.place ![u,(q:ℚ),(t:ℚ)]
  rw [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at a
  have j := SigmaSaving.shared v p
  have k := SigmaSaving.shared v r
  rw [one_mul] at j k
  rw [f,map_mul,Real.log_mul (v.abv.pos y).ne' (v.abv.pos g).ne',
    map_mul,Real.log_mul (v.abv.pos u₀).ne' (v.abv.pos b).ne',sub_nonneg]
  exact a.trans (add_le_add (add_le_add (sub_nonneg.mp h) j) k)

lemma unit {s : ℕ} (v : FinPlace ℚ) (p : 0<r) (m : 0<s)
    (k : r.Coprime s) (h : v.abv (r:ℚ)≠1) : v.abv (s:ℚ)=1 := by
  have d := SigmaRank.ord_strict (P:=v) (z:=(r:ℤ)) (by omega)
    (by simpa only [Int.cast_natCast] using h)
  exact SigmaRank.unit_nat d m k

#print axioms triple_fee
#print axioms unit
end
end SigmaLocal3
