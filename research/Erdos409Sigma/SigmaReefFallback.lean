import SigmaReefCargo

/-! One complementary prime coordinate handles the finite places where the base coordinate fails to be a unit. -/

namespace SigmaReef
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

open SigmaQuota (Slot)
open SigmaIncline (Mode Admits)
open SigmaPitch (due at_infinity at_prime earnings)
open SigmaAccord (Chart Row Pays point factor)

lemma fallback (h : Row w M x a c y b) :
    ∃ i : Chart w,∀ P : FinPlace ℚ,ord P (y:ℤ)≤0 →
      P.abv (x:ℚ)≠1 → Pays P x a c y i := by
  have z (P : FinPlace ℚ) (f : P.abv (x:ℚ)≠1) : 0< ord P (x:ℤ) :=
    ord_strict (by exact_mod_cast h.xp.ne' : (x:ℤ)≠0)
      (by rw [Int.cast_natCast];exact f : P.abv (((x:ℤ):ℚ))≠1)
  rcases h.caseOf with ⟨t,_,rfl,g⟩|g
  · refine ⟨.left .other,fun P le bad => ?_⟩
    have p : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
    have co : x.Coprime 2 := by
      apply g.px.coprime_iff_not_dvd.mpr
      intro d
      have k := Nat.le_of_dvd (by decide : 0<2) d
      have := g.xbig
      omega
    have tw : P.abv (2:ℚ)=1 := by simpa using unit_nat (z P bad) (by decide) co
    rw [Pays,point,factor,Nat.cast_mul,mul_div_cancel_right₀ _ p,SigmaCargo.point,
      SigmaCargo.factor,fee_zero (v:=P.place) (unit_nat (z P bad) g.ap g.xc),
      add_zero,map_neg_eq_map,tw,Real.log_one]
    exact le
  refine ⟨.right .other,fun P le bad => ?_⟩
  rw [Pays,point,factor,SigmaDuet.point,SigmaDuet.factor,
    fee_zero (v:=P.place) (unit_nat (z P bad) g.ap g.xc),add_zero,
    map_neg_eq_map,map_one,Real.log_one]
  exact le

#print axioms fallback
end
end SigmaReef
