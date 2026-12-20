import SigmaIndexJump

/-! A rational unit avoids the prime in both numerator and denominator. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


def Safe (L : ℕ) (r : ℚ) := ∀ p : ℕ,p.Prime → L< p → padicNorm p r=1

lemma unit (h : padicNorm p r=1) : ¬p∣r.num.natAbs ∧ ¬p∣r.den := by
  have b : padicNorm p r.num=padicNorm p r.den := by
    have a := congrArg (padicNorm p) (div_eq_iff
      (show (r.den:ℚ)≠0 from Nat.cast_ne_zero.mpr r.den_ne_zero) |>.mp (Rat.num_div_den r))
    rwa [padicNorm.mul,h,one_mul] at a
  have t : ¬p∣r.num.natAbs ↔ ¬p∣r.den := by
    rw [←Int.natCast_dvd,←padicNorm.int_eq_one_iff,←padicNorm.nat_eq_one_iff,b]
  have e : ¬p∣r.num.natAbs := by
    intro a
    have w := r.reduced
    exact (Fact.out : p.Prime).not_dvd_one (w.gcd_eq_one ▸ Nat.dvd_gcd a (not_not.mp (mt t.mpr (not_not.mpr a))))
  exact ⟨e,t.mp e⟩

lemma Safe.prime (h : Safe L r) (a : Q.Prime) (t : L< Q) :
    r.num.natAbs.Coprime Q ∧ r.den.Coprime Q := by
  have : Fact Q.Prime := ⟨a⟩
  have e := unit (h Q a t)
  exact ⟨(a.coprime_iff_not_dvd.mpr e.1).symm,(a.coprime_iff_not_dvd.mpr e.2).symm⟩

lemma clear_ratio (r : ℚ) : (r.den:ℚ)*r = r.num := by
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr r.den_ne_zero)).mp (Rat.num_div_den r) |>.symm

#print axioms unit
#print axioms Safe.prime
#print axioms clear_ratio
end
end SigmaIndex
