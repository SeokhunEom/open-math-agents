import SigmaHeavyCount

/-! Within a block with less than a doubling, at least half the subintervals contribute qualifying positions. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def Test (M L : ℕ) (x : ℕ → ℕ) (c : ℕ) :=
  M*(x (c+L)-x c)< x c → 1 ≤ hits M x c (c+L)

lemma cost (s : Chain x) (g : b≤ i) (f : Test M L x i) :
    x b+M*x i ≤ M*x (i+L)+hits M x i (i+L)*x b := by
  have m := s.inc.monotone (Nat.le_add_right i L)
  have p := Nat.mul_le_mul_left M m
  by_cases e : M*(x (i+L)-x i)< x i
  · have y := Nat.mul_le_mul_right (x b) (f e)
    rw [one_mul] at y
    omega
  rw [Nat.mul_sub] at e
  have := s.inc.monotone g
  omega

lemma tally (s : Chain x) (f : ∀ i< k,Test M L x (b+i*L)) :
    k*x b+M*x b ≤ M*x (b+k*L)+hits M x b (b+k*L)*x b := by
  induction k with
  | zero => simp [hits]
  | succ k ih =>
    have a := ih fun i h => f i (Nat.lt_succ_of_lt h)
    have y := cost s (Nat.le_add_right _ _) (f k (Nat.lt_succ_self _))
    rw [Nat.succ_mul k L,←Nat.add_assoc,join (Nat.le_add_right _ (k*L))
      (Nat.le_add_right _ L),Nat.add_mul (hits _ _ _ _) _ _,Nat.succ_mul]
    omega

lemma frequent (s : Chain x) (m : 0< M) (r : x (b+2*M*L)<2*x b)
    (f : ∀ i<2*M,Test M L x (b+i*L)) :
    M < hits M x b (b+2*M*L) := by
  have a := tally s f
  have h := Nat.mul_lt_mul_of_pos_left r m
  rw [←mul_assoc,mul_comm M 2] at h
  by_contra! e
  have t := Nat.mul_le_mul_right (x b) e
  omega

#print axioms cost
#print axioms tally
#print axioms frequent
end
end SigmaHeavy
