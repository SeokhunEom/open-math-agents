import SigmaTrioOrbit
import SigmaWakeFourth

/-! The exact divisor sum at a product of three distinct primes with weights one, two and two. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}

lemma three (pa : a.Prime) (pq : q.Prime) (pr : r.Prime)
    (e : a≠q) (f : a≠r) (h : q≠r) :
    σ 1 (a*(q*r)^2)=(a+1)*(q^2+q+1)*(r^2+r+1) := by
  have g := (Nat.coprime_primes pa pq).mpr e
  have s := (Nat.coprime_primes pa pr).mpr f
  have v := (Nat.coprime_primes pq pr).mpr h
  have m := (s.mul_left (v.pow_left 2)).pow_right 2
  rw [mul_pow,←mul_assoc,isMultiplicative_sigma.map_mul_of_coprime m,
    step_formula pa pq g,sigma_one_apply_prime_pow pr]
  simp only [sum_range_succ,sum_range_zero]
  ring

lemma square (pa : a.Prime) (pq : q.Prime) (pr : r.Prime)
    (e : a≠q) (f : a≠r) (h : q≠r) (g : x i=a*(q*r)^2)
    (s : Chain x) (v : x (i+1)=b*y^2) :
    b*y^2+1=(a+1)*(q^2+q+1)*(r^2+r+1) := by
  rw [←v,s.edge,g,three pa pq pr e f h]

#print axioms three
#print axioms square
end
end SigmaSail
