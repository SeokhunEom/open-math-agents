import SigmaHashHarmonic

/-! The sum of reciprocal primes in the power interval stays bounded away from zero uniformly in the base. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}

lemma supply (m : ℕ) (hm : 0 < m) :
    ∀ᶠ D : ℕ in atTop, 1 ≤ 64*((m:ℝ)+1)*
      ∑ p ∈ primes ((16^D)^m) ((16^D)^(m+1)),(p:ℝ)⁻¹ := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 block
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 1] with D hD b
  let E := D*m
  have e : D ≤ E := Nat.le_mul_of_pos_right _ hm
  have u (n : ℕ) (hn : n ≤ D) : (n:ℝ) ≤ 64*((m:ℝ)+1)*D*
      (harmonic (16^(E+n)) - harmonic (16^E)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have z := ha (E+n) (by omega)
      have t : 0 ≤ harmonic (16^(E+n+1)) - harmonic (16^(E+n)) := by
        rw [difference (Nat.pow_le_pow_right (by decide) (by omega))]
        positivity
      have v : ((E+n:ℕ):ℝ)+1 ≤ ((m:ℝ)+1)*D := by
        exact_mod_cast (show E+n+1 ≤ (m+1)*D by rw [Nat.add_mul,one_mul,mul_comm]; omega)
      have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v
        (by norm_num : (0:ℝ) ≤ 64)) t
      rw [Nat.cast_succ,←Nat.add_assoc]
      linarith [ih (by omega)]
  have w := u D le_rfl
  rw [←difference (Nat.pow_le_pow_right (by positivity) (by omega)),←pow_mul,←pow_mul,
    Nat.mul_add,Nat.mul_one]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by positivity)
  unfold E at w
  linarith

#print axioms supply
end
end SigmaSieveHash
