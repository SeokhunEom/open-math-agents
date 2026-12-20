import SigmaAccordRow
import SigmaDuetTransport

/-! Ordinary divisor charts stay nonzero for either type of input. -/

namespace SigmaAccord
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

namespace Row
variable (h : Row w N x a c y b)
include h

lemma xp : 0< x := h.px.pos
lemma ap : 0< a := h.xp.trans h.xa

lemma quotient : (1:ℚ)< a/(x:ℚ) := by
  rw [one_lt_div (Nat.cast_pos.mpr h.xp)]
  exact_mod_cast h.xa

lemma nz : cross (x:ℚ) ((a:ℚ)/x)≠0 := by
  have l : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
  rcases h.caseOf with ⟨t,_,rfl,v⟩|v
  · rw [Nat.cast_mul,mul_div_cancel_right₀ _ l,cast_cross]
    exact Int.cast_ne_zero.mpr v.nz
  intro e
  have g : (x:ℚ)^2*(2*x+1)=(a:ℚ)*(x+2) := by
    unfold cross at e
    field_simp at e
    linear_combination e
  have t : x^2*(2*x+1)=a*(x+2) := by exact_mod_cast g
  have b : x∣a*(x+2) := by rw [←t];exact dvd_mul_of_dvd_left (dvd_pow_self x (by decide : 2≠0)) _
  have z : x∣2 := (Nat.dvd_add_right (dvd_refl x)).mp (v.xc.dvd_of_dvd_mul_left b)
  exact (Nat.le_of_dvd (by decide : 0<2) z).not_gt ((by decide : 2<256).trans h.xbig)

lemma disc_pos : (0:ℚ)< SigmaCargo.disc (c:ℚ) (c*((a:ℚ)/x*x^2)) := by
  have e : (x:ℚ)≠0 := by exact_mod_cast h.xp.ne'
  have le : c≤ c*(a*x) := Nat.le_mul_of_pos_right _ (mul_pos h.ap h.xp)
  have lo : 256≤ c*(a*x) := h.xbig.le.trans ((Nat.le_mul_of_pos_left _ h.ap).trans
    (Nat.le_mul_of_pos_left _ h.cp))
  have v := (SigmaCargo.bound (Int.natCast_nonneg c) (by exact_mod_cast le : (c:ℤ)≤↑(c*(a*x)))
    (by exact_mod_cast lo)).1
  rw [show ((a:ℚ)/x*x^2)=(a:ℚ)*x by field_simp]
  unfold SigmaCargo.disc at v ⊢
  push_cast at v
  exact_mod_cast v
end Row

#print axioms Row.quotient
#print axioms Row.nz
#print axioms Row.disc_pos
end
end SigmaAccord
