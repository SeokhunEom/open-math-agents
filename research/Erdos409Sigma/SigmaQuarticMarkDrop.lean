import SigmaQuarticMarkMonomials

/-! Taking two derivatives after multiplying by one minus the variable pins any fourth root at zero. -/

namespace SigmaQuarticMark
noncomputable section
open Polynomial
open scoped Classical
variable {u v A T d : ℤ} {F G H B D : ℤ[X]}
local notation "Z₂" => ZMod 2

lemma power_drop {n : ℕ} (p : G^(n+1) ∣ F) : G^n ∣ derivative F := by
  obtain ⟨T,rfl⟩ := p
  rw [derivative_mul,derivative_pow,Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _)

lemma fourth_drop (i : Irreducible G) (p : 0< G.natDegree)
    (n : v≠0) (h : G^4 ∣ row A T u v) : G ∣ X := by
  let s := u*(A+1)-v*T
  have e : (1-X)*row A T u v=(C s+C v*X)*(1-X^5)-C u*(1-X) := by
    unfold row geo s
    simp only [map_sub,map_add,map_mul,map_one]
    ring
  have k : G^4 ∣ (1-X)*row A T u v := dvd_mul_of_dvd_right h _
  have g : G^2 ∣ derivative (derivative ((1-X)*row A T u v)) :=
    power_drop (n:=2) (power_drop (n:=3) k)
  have z : derivative (derivative ((1-X)*row A T u v)) =
      -(20*C s*X^3+30*C v*X^4) := by
    rw [e]
    simp only [map_sub,map_add,derivative_mul,derivative_one,derivative_C,
      derivative_X_pow,derivative_X,map_natCast,derivative_natCast,derivative_zero]
    norm_num
    ring
  rw [z] at g
  have b := drop g
  have r : derivative (-(20*C s*X^3+30*C v*X^4))= -(60*C s*X^2+120*C v*X^3) := by
    simp only [map_neg,map_add,derivative_mul,derivative_ofNat,derivative_C,
      derivative_X_pow,map_natCast]
    norm_num
    ring
  rw [r] at b
  have y := (dvd_pow_self _ (by decide : 2≠0)).trans g
  have f : G ∣ C (30*v)*X^4 := by
    rw [show C (30*v)*X^4 =
        3* (-(20*C s*X^3+30*C v*X^4))-X* (-(60*C s*X^2+120*C v*X^3)) by
      rw [map_mul,map_ofNat]
      ring]
    exact dvd_sub (dvd_mul_of_dvd_right y _) (dvd_mul_of_dvd_right b _)
  apply i.prime.dvd_of_dvd_pow (n:=4)
  apply (i.prime.dvd_or_dvd f).resolve_left
  intro c
  have q := natDegree_le_of_dvd c (C_ne_zero.mpr (by exact mul_ne_zero (by decide) n))
  rw [natDegree_C] at q
  omega

#print axioms power_drop
#print axioms fourth_drop
end
end SigmaQuarticMark
