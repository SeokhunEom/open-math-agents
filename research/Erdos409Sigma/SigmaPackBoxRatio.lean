import SigmaProductGrowthEventual

/-! A bounded multiple bounds both the reduced denominator and the absolute value. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset
open scoped Classical
variable {m n r d B K : ℕ} {I : Type} [Fintype I]

def small (B : ℕ) (x : ℚ) := ∃ m : ℕ,m ≤ B ∧ x=m

def controlled (B K : ℕ) (x : ℚ) :=
  x.den ≤ K ∧ |x| ≤ ((K^2*B:ℕ):ℚ)

lemma scaled {x : ℚ} {z : ℤ} (p : 0 < m) (h : m ≤ K) (g : z.natAbs ≤ K^2*B)
    (v : (m:ℚ)*x=z) : controlled B K x := by
  have w : x=(m:ℚ)⁻¹*z := by rw [←v,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p.ne')]
  constructor
  · have t := Rat.mul_den_dvd (m:ℚ)⁻¹ (z:ℚ)
    rw [Rat.inv_natCast_den_of_pos p,Rat.den_intCast,mul_one,←w] at t
    exact (Nat.le_of_dvd p t).trans h
  have a : |(z:ℚ)| ≤ ((K^2*B:ℕ):ℚ) := by
    rw [←Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast g
  rw [←v,abs_mul] at a
  exact (le_mul_of_one_le_left (abs_nonneg x) ((show (1:ℚ) ≤ m by exact_mod_cast p).trans
    (le_abs_self _))).trans a

#print axioms scaled
end
end SigmaPackBox
