import SigmaDuetPrice

/-! At all remaining places at least one of the two coprime roots is a unit. -/

namespace SigmaDuet
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
variable {w x a y b c N M r s t u v k j m n : ℕ}
open SigmaCargo (G)
open SigmaCargo (Chart)

namespace Cell
variable (h0 : Cell w M x a c y b)
include h0
lemma price (P : FinPlace ℚ) : ∃ i : Chart w, Pays P x a c y i := by
  by_cases pos : 0< ord P (y:ℤ)
  · by_cases d : y∣(charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs
    · exact h0.special pos d
    exact ⟨.next,h0.regular pos d⟩
  have le := le_of_not_gt pos
  by_cases good : P.abv (x:ℚ)=1
  · refine ⟨.base,?_⟩
    rw [Pays,point,factor,fee_zero (v:=P.place) good,add_zero,map_one,Real.log_one]
    exact le
  have px := ord_strict (by exact_mod_cast h0.xp.ne' : (x:ℤ)≠0)
    (by rw [Int.cast_natCast];exact good : P.abv (((x:ℤ):ℚ))≠1)
  refine ⟨.other,?_⟩
  rw [Pays,point,factor,fee_zero (v:=P.place) (unit_nat px h0.ap h0.xc),add_zero,
    map_neg_eq_map,map_one,Real.log_one]
  exact le
end Cell

#print axioms Cell.price
end
end SigmaDuet
