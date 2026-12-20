import SigmaCargoPrice

/-! Auxiliary primes cost nothing at any place, even if they coincide with a marked output prime. -/

namespace SigmaCargo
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
variable {w x a y b c N M r s t u v k j h m n : ℕ}

namespace Row
variable (h0 : Row w N x a c y b)
include h0
lemma price (P : FinPlace ℚ) : ∃ i : Chart w, Pays P x a c y i := by
  by_cases pos : 0< ord P (y:ℤ)
  · rcases h0.active with rfl|h
    · simp [ord] at pos
    by_cases d : y∣(cross (x:ℤ) (a:ℤ)).natAbs
    · exact h.special pos d
    exact ⟨.next,h.regular pos d⟩
  have le := le_of_not_gt pos
  by_cases good : P.abv (x:ℚ)=1
  · refine ⟨.base,?_⟩
    rw [Pays,point,factor,fee_zero (v:=P.place) good,add_zero,map_one,Real.log_one]
    exact le
  have px := ord_strict (by exact_mod_cast h0.xp.ne' : (x:ℤ)≠0)
    (by rw [Int.cast_natCast];exact good : P.abv (((x:ℤ):ℚ))≠1)
  have pr : x.Coprime 2 := by
    apply h0.px.coprime_iff_not_dvd.mpr
    intro d
    have z := Nat.le_of_dvd (by decide : 0<2) d
    have := h0.xbig
    omega
  have tw : P.abv (2:ℚ)=1 := by simpa using unit_nat px (by decide) pr
  refine ⟨.other,?_⟩
  rw [Pays,point,factor,fee_zero (v:=P.place) (unit_nat px h0.ap h0.xc),add_zero,
    map_neg_eq_map,tw,Real.log_one]
  exact le
end Row

#print axioms Row.price
end
end SigmaCargo
