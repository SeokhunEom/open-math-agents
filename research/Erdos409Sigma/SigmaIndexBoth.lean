import SigmaIndexRough
import SigmaIndexUnit

/-! A competing prime state forces both parts of a relative multiplier to divide the index ratio. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}


lemma bottom (h : Safe L r) (q : Q.Prime) (t : L< Q)
    (v : ∀ z,T z → S z) (s : Rich B S) (u : Bounded B y) (o : S y)
    (m : Integral x T) (z : form x y=r*Q) :
    r.den ∣ index B T / index B S := by
  have a : (r.den:ℤ).natAbs.Coprime (r.num*Q).natAbs := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact r.reduced.symm.mul_right (h.prime q t).2
  apply gain v s u o m a
  rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,z,←mul_assoc,clear_ratio]

lemma top (h : Safe L r) (q : Q.Prime) (t : L< Q)
    (v : ∀ z,T z → S z) (s : Rich B S) (u : Bounded B y) (o : S y)
    (m : Integral x T) (z : r^2*form x y=Q) :
    r.num.natAbs ∣ index B T / index B S := by
  have a : (r.num^2).natAbs.Coprime ((r.den:ℤ)^2*Q).natAbs := by
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact ((r.reduced.pow_right 2).mul_right (h.prime q t).1).pow_left 2
  apply dvd_trans _ (gain v s u o m a (by
    rw [Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_natCast,
      ←clear_ratio r,mul_pow,mul_assoc,z]))
  rw [Int.natAbs_pow]
  exact dvd_pow_self _ (by decide : 2≠0)

#print axioms bottom
#print axioms top
end
end SigmaIndex
