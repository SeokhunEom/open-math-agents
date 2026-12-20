import SigmaCargoCell

/-! The common valuation cutoff is linear in the exponent of the height bound. -/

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

namespace Cell
variable (h0 : Cell w N x a c y b)
include h0

lemma lo : 256≤ c*(a*x^2) := by
  have t := Nat.le_self_pow (by decide : 2≠0) x
  exact h0.xbig.le.trans (t.trans ((Nat.le_mul_of_pos_left _ h0.ap).trans
    (Nat.le_mul_of_pos_left _ h0.cp)))

lemma le : c≤ c*(a*x^2) := Nat.le_mul_of_pos_right _ (mul_pos h0.ap (pow_pos h0.xp 2))

lemma upper : 228*(c*(a*x^2))^6 < y^(3*(2*w)+1) := by
  have e : (c*(a*x^2))^2≤ N^(2*w) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left h0.cap _
  have z := SigmaTall.magnitude h0.level h0.high e
  rw [←pow_mul] at z
  exact z

lemma cast : (invariant c (c*(a*x^2)):ℤ)=disc (c:ℤ) (↑(c*(a*x^2)):ℤ) :=
  (size h0.le h0.lo).2.2

lemma inv_pos : 0< invariant c (c*(a*x^2)) := (size h0.le h0.lo).1

lemma inv_bound : invariant c (c*(a*x^2))< y^(3*(2*w)+1) := by
  apply lt_of_le_of_lt ((size h0.le h0.lo).2.1.trans _) h0.upper
  exact Nat.mul_le_mul_left 228 (Nat.pow_le_pow_right ((by decide : 0<256).trans_le h0.lo)
    (by decide : 4≤6))

lemma cut_info (z : Bool) :
    (A z x c:ℤ)=cut z (x:ℤ) (c:ℤ) ∧ (B z x c:ℤ)=grad z (x:ℤ) (c:ℤ) ∧
    0< A z x c ∧ 0< B z x c ∧ A z x c< y^(3*(2*w)+1) := by
  obtain ⟨p,q,h⟩ := cut_bound h0.xbig.le h0.cp h0.ap z
  have k : (A z x c:ℤ)=cut z (x:ℤ) (c:ℤ) := Int.toNat_of_nonneg p.le
  have l : (B z x c:ℤ)=grad z (x:ℤ) (c:ℤ) := Int.toNat_of_nonneg q.le
  rw [←k] at p h
  rw [←l] at q
  refine ⟨k,l,by exact_mod_cast p,by exact_mod_cast q,?_⟩
  have u : A z x c≤228*(c*(a*x^2))^2 := by exact_mod_cast h
  apply lt_of_le_of_lt (u.trans _) h0.upper
  exact Nat.mul_le_mul_left 228 (Nat.pow_le_pow_right ((by decide : 0<256).trans_le h0.lo)
    (by decide : 2≤6))
end Cell

#print axioms Cell.upper
#print axioms Cell.inv_bound
#print axioms Cell.cut_info
end
end SigmaCargo
