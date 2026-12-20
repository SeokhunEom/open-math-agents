import SigmaQuarticMarkEliminate

/-! The eliminated octic has leading coefficient of valuation one and reduces to the fourth power. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

lemma geo_deg : geo.natDegree=4 := by unfold geo;compute_degree!

lemma geo_lc : geo.leadingCoeff=1 := by
  rw [←coeff_natDegree,geo_deg]
  simp [geo,coeff_X_pow,coeff_X,coeff_one]

lemma pin_top (a : 0< A) : (pin A T).natDegree=8 ∧ (pin A T).leadingCoeff=A+1 := by
  have k : ((C T-X)*derivative geo-geo).natDegree ≤ 4 := by
    exact (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (by
        have z : (C T-X).natDegree ≤ 1 := by compute_degree!
        have b := natDegree_derivative_lt (by rw [geo_deg];decide : geo.natDegree≠0)
        rw [geo_deg] at b
        omega)) geo_deg.le)
  have l : (C (A+1)*geo^2).natDegree = 8 := by
    rw [natDegree_C_mul (by omega : A+1≠0),natDegree_pow,geo_deg]
  have e : pin A T = C (A+1)*geo^2+((C T-X)*derivative geo-geo) := by
    unfold pin
    rw [map_add,map_one]
    ring
  rw [e,leadingCoeff_add_of_degree_lt' (degree_lt_degree (lt_of_le_of_lt k (by omega))),
    natDegree_add_eq_left_of_natDegree_lt (by omega),l,leadingCoeff_mul,leadingCoeff_C,
    leadingCoeff_pow,geo_lc,one_pow,mul_one]
  trivial

lemma pin_red (a : Odd A) (t : Odd T) : red (pin A T)=X^4 := by
  have h : (C A+1)*geo^2+(1-X)*derivative geo-geo =
      (C A+1)*geo^2-5*X^4 := by
    simp only [geo,map_add,derivative_X_pow,derivative_X,derivative_one]
    norm_num
    ring
  have e : pin A T = (C A+1)*geo^2-5*X^4+(C T-1)*derivative geo := by
    unfold pin
    linear_combination h
  rw [e]
  simp only [map_add,map_mul,map_sub,map_pow,red_C,red_X,map_one,map_ofNat,
    ZMod.intCast_eq_one_iff_odd.mpr a,ZMod.intCast_eq_one_iff_odd.mpr t]
  linear_combination ((red geo)^2-3*X^4)*zerotwo

#print axioms geo_deg
#print axioms geo_lc
#print axioms pin_top
#print axioms pin_red
end
end SigmaQuarticMark
