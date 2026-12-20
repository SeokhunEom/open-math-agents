import SigmaHeavyBalanced

/-! A block with less than one doubling has many subintervals of small total relative increase. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Quiet (M : ℕ) (x : ℕ → ℕ) (b L j : ℕ) : Prop :=
  M*(x (b+j*L+L)-x (b+j*L)) < x (b+j*L)

lemma sum_blocks (s : Chain x) (M b L k : ℕ) :
    k*x b+M*x b ≤ M*x (b+k*L)+((range k).filter (Quiet M x b L)).card*x b := by
  induction k with
  | zero => simp
  | succ k ih =>
    have z := s.inc.monotone (Nat.le_add_right b (k*L))
    have q := Nat.mul_le_mul_left M (s.inc.monotone (Nat.le_add_right (b+k*L) L))
    rw [Nat.succ_mul k L,←Nat.add_assoc,Nat.succ_mul,range_add_one,filter_insert]
    by_cases g : Quiet M x b L k
    · rw [ite_eq_left g,card_insert_of_notMem (by simp),Nat.succ_mul]
      omega
    rw [ite_eq_right g]
    unfold Quiet at g
    rw [Nat.mul_sub] at g
    omega

lemma blocks (s : Chain x) (m : 0< M) (r : x (b+2*M*L)<2*x b) :
    M < ((range (2*M)).filter (Quiet M x b L)).card := by
  have a := sum_blocks s M b L (2*M)
  have h := Nat.mul_lt_mul_of_pos_left r m
  rw [←mul_assoc,mul_comm M 2] at h
  by_contra! e
  have t := Nat.mul_le_mul_right (x b) e
  omega

lemma space (g : 8≤ H) (k : ℕ) :
    H*(2*H^k*(3*H+3)) ≤ H^(k+3) := by
  calc
    _ = H^(k+1)*(2*(3*H+3)) := by rw [pow_succ];ring
    _ ≤ H^(k+1)*H^2 := Nat.mul_le_mul_left _ (by nlinarith)
    _ = _ := (pow_add H (k+1) 2).symm

#print axioms sum_blocks
#print axioms blocks
#print axioms space
end
end SigmaHeavy
