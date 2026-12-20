import SigmaDuetLengths

/-! Orders of the exceptional polynomial and the constant invariant give bounded positive powers. -/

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
namespace Cell
variable (h : Cell w M x a c y b)
include h

lemma large : 256 ≤ x*a := h.xbig.le.trans (Nat.le_mul_of_pos_right _ h.ap)

lemma upper : 228*(c*(x*a)^2)^6 < y^(3*(2*w)+1) := by
  have e : (c*(x*a)^2)^2≤ M^(2*w) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left h.cap _
  have z := SigmaTall.magnitude h.level h.high e
  rw [←pow_mul] at z
  exact z

lemma sizes (z : Bool) : A z x a< y^(3*(2*w)+1) ∧ I z c (x*a)< y^(3*(2*w)+1) := by
  have s : x*a≤ c*(x*a)^2 := (Nat.le_self_pow (by decide : 2≠0) _).trans
    (Nat.le_mul_of_pos_left _ h.cp)
  have p := (show 0<256 by decide).trans_le (h.large.trans s)
  exact ⟨((measures h.xp h.xa z).2.2.2.2.trans
      (Nat.mul_le_mul (by decide : 6≤228) (s.trans (Nat.le_self_pow (by decide : 6≠0) _)))).trans_lt h.upper,
    ((invariant h.cp h.large z).2.2.trans (Nat.mul_le_mul (by decide : 9≤228)
      (Nat.pow_le_pow_right p (by decide : 2≤6)))).trans_lt h.upper⟩

lemma orders (d : y∣(charge (x:ℤ) (a:ℤ) (c:ℤ)).natAbs) :
    ∃ (z : Bool) (j k : Fin (3*(2*w)+1)), PowerPart y (A z x a) j ∧
      PowerPart y (I z c (x*a)) k ∧ y.Coprime (k.val*B z x a) ∧ y∣A z x a := by
  obtain ⟨z,f,g,t⟩ := h.exceptional d
  obtain ⟨l,r,p,_,_⟩ := measures h.xp h.xa z
  obtain ⟨w₀,w₁,_⟩ := invariant h.cp h.large z
  rw [←l,Int.natCast_dvd_natCast] at f
  rw [←r,Int.natCast_dvd_natCast] at g
  rw [←w₀,Int.natCast_dvd_natCast] at t
  obtain ⟨j,e⟩ := exists_part h.py p f (h.sizes z).1
  obtain ⟨k,u⟩ := exists_part h.py w₁ t (h.sizes z).2
  have v : y.Coprime k.val := by
    apply h.py.coprime_iff_not_dvd.mpr
    intro q
    have a' := Nat.le_of_dvd u.1 q
    have b' := h.room.trans_lt h.high
    omega
  exact ⟨z,j,k,e,u,v.mul_right (h.py.coprime_iff_not_dvd.mpr g),f⟩
end Cell

#print axioms Cell.sizes
#print axioms Cell.orders
end
end SigmaDuet
