import SigmaTinyRatio

/-! A numerator dividing a prime times a small integer is small up to the prime. -/

namespace SigmaTiny
noncomputable section
open Filter Finset
open scoped Classical
variable {K L a q d m : ℕ} {t y : ℚ}

lemma split (p : q.Prime) (u : y≠0) (h : y.num.natAbs ∣ q*d)
    (b : 0 < d) (e : d ≤ K) (w : y.den ≤ K) :
    Thin K y ∨ Thin K (y/q) := by
  have pos : 0 < y.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr u)
  by_cases v : q ∣ y.num.natAbs
  · right
    obtain ⟨m,z⟩ := v
    rw [z] at pos h
    have j := Nat.dvd_of_mul_dvd_mul_left p.pos h
    refine ⟨m,y.den,(Nat.pos_of_mul_pos_left pos),(Nat.le_of_dvd b j).trans e,y.den_pos,w,?_⟩
    have s := signed y
    rw [z,Nat.cast_mul] at s
    have q₀ : (q:ℚ) ≠ 0 := by exact_mod_cast p.ne_zero
    rcases s with s|s
    · left
      conv_lhs => rw [s,mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ q₀]
    right
    conv_lhs => rw [s,neg_div,mul_div_assoc,mul_comm,mul_div_cancel_right₀ _ q₀]
  left
  have f := (p.coprime_iff_not_dvd.mpr v).symm.dvd_of_dvd_mul_left h
  exact ⟨_,_,pos,(Nat.le_of_dvd b f).trans e,y.den_pos,w,signed y⟩

#print axioms split
end
end SigmaTiny
