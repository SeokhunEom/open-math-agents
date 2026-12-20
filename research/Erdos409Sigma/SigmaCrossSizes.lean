import SigmaCrossCost

/-! A second height bound for cubic charts complements the quadratic one. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

def cubic (e N : ℕ) := Nat.nthRoot e (N^(3*e-1))

lemma cubic_spec (v : 0<e) : a≤cubic e N ↔ a^e ≤ N^(3*e-1) :=
  Nat.le_nthRoot_iff v.ne'

lemma Edge.cubic (h : Edge d e N q a r b) (w : d<e) : a ≤ SigmaCross.cubic e N := by
  have p := h.1.src.scale
  rw [cubic_spec (by omega)]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p e)
  rw [←pow_add]
  have t := Nat.mul_le_mul_left (a^e) (Nat.pow_le_pow_left h.1.dst.la.le e)
  rw [←mul_pow a b] at t
  exact t.trans (h.2.trans (Nat.pow_le_pow_right p (by omega)))

lemma Edge.choose (h : Edge d e N q a r b) (w : d<e) :
    a≤high e N ∨ b≤high e N := by
  have p := h.1.src.scale
  rw [high_spec (by omega),high_spec (by omega)]
  by_contra! c
  have t := Nat.mul_lt_mul_of_lt_of_lt c.1 c.2
  rw [←pow_add,←mul_pow] at t
  exact t.not_ge (h.2.trans (Nat.pow_le_pow_right p (by omega)))

def ceiling (e N n : ℕ) := Nat.nthRoot e (N^(n*e-1))

lemma ceiling_spec (v : 0<e) : a≤ceiling e N n ↔ a^e ≤ N^(n*e-1) :=
  Nat.le_nthRoot_iff v.ne'

#print axioms cubic_spec
#print axioms Edge.cubic
#print axioms Edge.choose
#print axioms ceiling_spec
end
end SigmaCross
