import SigmaHeavyDiagonal

/-! With two different squared primes each is minus one modulo three. A fourth power has the same residue if the next value is rough. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

lemma sigma_two (q : u.Prime) (h : u%3=1) : 3∣σ 1 (u^2) := by
  have z : (u:ZMod 3)=1 := by rw [←ZMod.natCast_mod u 3,h,Nat.cast_one]
  rw [sigma_one_apply_prime_pow q,←ZMod.natCast_eq_zero_iff]
  simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,z,Nat.cast_zero,one_pow]
  decide

lemma residue (s : Chain x) (m : 3< u) (p : a.Prime) (q : u.Prime) (r : v.Prime)
    (h : a%12=1) (z : x i=a*(u*v)^2) (d : u≠v ∨ ¬3∣x (i+1)) : u%3=2 := by
  have t : a≠u := by rintro rfl;exact diagonal s p r h z
  have f : ¬3∣u := by
    intro g
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three q).mp g
    omega
  by_contra! bad
  have rem : u%3=1 := by omega
  by_cases e : u=v
  · subst v
    apply d.resolve_left (by simp)
    have b : σ 1 (x i)%3=1 := by
      rw [z,show a*(u*u)^2=a*u^4 by ring,isMultiplicative_sigma.map_mul_of_coprime
        (((Nat.coprime_primes p q).mpr t).pow_right 4),Nat.mul_mod]
      have va : σ 1 a=a+1 := by
        simpa [sum_range_succ,add_comm] using
          (show σ 1 (a^1) = ∑ j ∈ range (1+1), a^j from sigma_one_apply_prime_pow p)
      have g : σ 1 (u^4)%3=2 := by
        have c : (u:ZMod 3)=1 := by rw [←ZMod.natCast_mod u 3,rem,Nat.cast_one]
        have y : (↑(σ 1 (u^4)):ZMod 3)=2 := by
          rw [sigma_one_apply_prime_pow q]
          simp only [sum_range_succ,sum_range_zero,Nat.cast_add,Nat.cast_pow,c,Nat.cast_zero,one_pow]
          decide
        simpa only [ZMod.val_natCast,show (2:ZMod 3).val=2 by decide] using congrArg ZMod.val y
      rw [va,g,show (a+1)%3=2 by omega]
    rw [←s.edge] at b
    omega
  apply third_forbidden s i
  rw [z,mul_pow,show a*(u^2*v^2)=u^2*(a*v^2) by ring,
    isMultiplicative_sigma.map_mul_of_coprime
      ((((Nat.coprime_primes p q).mpr t).symm.mul_right
        (((Nat.coprime_primes q r).mpr e).pow_right 2)).pow_left 2)]
  exact dvd_mul_of_dvd_left (sigma_two q rem) _

#print axioms sigma_two
#print axioms residue
end
end SigmaHeavy
