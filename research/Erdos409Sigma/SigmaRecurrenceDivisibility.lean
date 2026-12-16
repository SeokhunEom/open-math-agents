import SigmaRecurrencePeriod

/-! Control multiplicities by the degree. The extra factor of X handles a possible zero eigenvalue. -/

namespace SigmaRecurrence
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

def factor (d : ℕ) : ℚ[X] := X*(X^(period d)-1)

lemma factor_ne (d : ℕ) : factor d ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  simpa using X_pow_sub_C_ne_zero (show 0 < period d from Nat.factorial_pos _) (1:ℚ)

lemma divides (h : f≠0) (v : f.natDegree ≤ d)
    (g : ∀ z : ℂ,aeval z f=0 → ∀ i : ℕ,0 < i → i ≤ tests d → z^i ∈ Pool d) :
    f ∣ factor d ^ d := by
  let a := algebraMap ℚ ℂ
  apply (map_dvd_map' a).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero h)
  rw [Polynomial.map_pow,roots_pow,Multiset.le_iff_count]
  intro z
  rw [Multiset.count_nsmul]
  by_cases b : z ∈ (f.map a).roots
  · have e : aeval z f=0 := by
      rw [←eval_map_algebraMap]
      exact (mem_roots'.mp b).2
    have m : z∈((factor d).map a).roots := by
      apply (mem_roots (map_ne_zero (factor_ne _))).mpr
      change eval z ((factor d).map (algebraMap ℚ ℂ))=0
      rw [eval_map_algebraMap,factor,map_mul,aeval_X,map_sub,aeval_X_pow,map_one]
      by_cases t : z=0
      · rw [t,zero_mul]
      rw [periodic t (g z e),sub_self,mul_zero]
    exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (v.trans (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr m)))))
  rw [Multiset.count_eq_zero.mpr b]
  exact Nat.zero_le _

#print axioms factor_ne
#print axioms divides
end
end SigmaRecurrence
