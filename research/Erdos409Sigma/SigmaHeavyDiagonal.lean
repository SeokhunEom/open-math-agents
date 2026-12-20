import SigmaHeavySeventh

/-! The distinguished prime cannot coincide with either prime in the square part. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma fourth_forbidden (s : Chain x) (i : ℕ) : ¬4∣σ 1 (x i) := by
  have h := s.allowed (i+1) (x (i+1)) 1 (by simp) (by simp)
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rw [←s.edge]
  omega

lemma third_forbidden (s : Chain x) (i : ℕ) : ¬3∣σ 1 (x i) :=
  no_three (by have := s.gt i;omega)
    (by rw [←s.edge,Nat.add_sub_cancel];exact s.allowed _)

lemma power_five (p : a.Prime) (v : a%12=1) : 3∣σ 1 (a^5) := by
  have t : a%3=1 := by omega
  have z : (a:ZMod 3)=1 := by rw [←ZMod.natCast_mod a 3,t,Nat.cast_one]
  rw [sigma_one_apply_prime_pow p,←ZMod.natCast_eq_zero_iff]
  simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,z,Nat.cast_zero,one_pow]
  decide

lemma power_three (p : a.Prime) (v : a%12=1) : 4∣σ 1 (a^3) := by
  have t : a%4=1 := by omega
  have z : (a:ZMod 4)=1 := by rw [←ZMod.natCast_mod a 4,t,Nat.cast_one]
  rw [sigma_one_apply_prime_pow p,←ZMod.natCast_eq_zero_iff]
  simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,z,Nat.cast_zero,one_pow]
  decide

lemma diagonal (s : Chain x) (p : a.Prime) (r : v.Prime) (h : a%12=1) :
    x i ≠ a*(a*v)^2 := by
  intro z
  by_cases t : a=v
  · subst v
    apply third_forbidden s i
    rw [z,show a*(a*a)^2=a^5 by ring]
    exact power_five p h
  apply fourth_forbidden s i
  rw [z,show a*(a*v)^2=a^3*v^2 by ring,
    isMultiplicative_sigma.map_mul_of_coprime
      ((((Nat.coprime_primes p r).mpr t).pow_left 3).pow_right 2)]
  exact dvd_mul_of_dvd_left (power_three p h) _

#print axioms power_five
#print axioms power_three
#print axioms diagonal
end
end SigmaHeavy
