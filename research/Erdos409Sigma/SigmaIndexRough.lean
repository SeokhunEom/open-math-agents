import SigmaIndexCancel

/-! Count divisors avoiding a prescribed initial segment of the primes. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


def Rough (k d : ℕ) := ∀ p : ℕ,p.Prime → p<2^k → ¬p∣d

def options (k n : ℕ) := n.divisors.filter (Rough k)

theorem count (k : ℕ) (h : n≠0) : (options k n).card^k ≤ n := by
  let f p := if p<2^k then ({0} : Finset ℕ) else range (n.factorization p+1)
  let E (d : ℕ) (p : ℕ) (_ : p∈n.primeFactors) := d.factorization p
  have a : (options k n).card ≤ (n.primeFactors.pi f).card := by
    apply card_le_card_of_injOn E
    · intro d w
      obtain ⟨m,t⟩ := mem_filter.mp w
      have u := (Nat.mem_divisors.mp m).1
      have e := (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero h u) h).mpr u
      apply Finset.mem_pi.mpr
      intro p hp
      dsimp [f,E]
      split
      · rename_i b
        exact mem_singleton.mpr (Nat.factorization_eq_zero_of_not_dvd
          (t _ (Nat.prime_of_mem_primeFactors hp) b))
      exact mem_range.mpr (Nat.lt_succ_of_le (e _))
    intro i u j v w
    have c := (Nat.mem_divisors.mp (mem_filter.mp u).1).1
    have d := (Nat.mem_divisors.mp (mem_filter.mp v).1).1
    have t : i.factorization=j.factorization := by
      ext p
      by_cases z : p∈n.primeFactors
      · exact congrFun (congrFun w p) z
      have a := Nat.primeFactors_mono c h
      have b := Nat.primeFactors_mono d h
      exact (Finsupp.notMem_support_iff.mp (show p∉i.factorization.support from mt (@a p) z)).trans
        (Finsupp.notMem_support_iff.mp (show p∉j.factorization.support from mt (@b p) z)).symm
    exact (Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero h c)).symm.trans
      ((congrArg (fun r : ℕ →₀ ℕ => r.prod (· ^ ·)) t).trans
        (Nat.prod_factorization_pow_eq_self (ne_zero_of_dvd_ne_zero h d)))
  apply (Nat.pow_le_pow_left a k).trans
  rw [card_pi,←Finset.prod_pow]
  apply le_trans _ (Nat.prod_factorization_pow_eq_self h).le
  rw [Nat.prod_factorization_eq_prod_primeFactors]
  apply Finset.prod_le_prod
  intro p hp
  unfold f
  split
  · rw [card_singleton,one_pow]
    exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  rename_i b
  rw [card_range]
  apply (Nat.pow_le_pow_left (show n.factorization p+1≤2^n.factorization p from Nat.lt_two_pow_self) k).trans
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (not_lt.mp b) _

#print axioms count
end
end SigmaIndex
