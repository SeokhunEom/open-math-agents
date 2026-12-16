import SigmaAffineSize

/-! An integer root far beyond a short table of small values forces a polynomial identity. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}

lemma grid (P : ℤ[X]) (d : P.natDegree < k)
    (e : ∀ i : Fin k, P.eval (i.val:ℤ)=0) : P=0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P _ e (by simpa using d)
  intro a b h
  change (a.val:ℤ)=(b.val:ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

lemma far_root (d : P.natDegree < k) (z : P.eval q=0)
    (e : ∀ i : Fin k, |P.eval (i.val:ℤ)| + (i.val:ℤ) < q) : P=0 := by
  apply grid P d
  intro i
  have v := sub_dvd_eval_sub q (i.val:ℤ) P
  rw [z,zero_sub,dvd_neg] at v
  apply Int.eq_zero_of_abs_lt_dvd v
  have := e i
  omega

lemma size_root (d : P.natDegree < 8) (z : P.eval q=0) (p : R^(k+1) ≤ q)
    (hk : 0 < k) (e : ∀ i : Fin 8,Size R k (P.eval (i.val:ℤ))) : P=0 := by
  apply far_root d z
  intro i
  have hi := (e i).big
  have ht := (e i).bound
  have hh : 8 ≤ R^k := hi.trans (le_self_pow₀ (e i).lo hk.ne')
  rw [pow_succ] at p
  have g : 8*R^k ≤ R^k*R :=
    (mul_comm (8:ℤ) _).le.trans (mul_le_mul_of_nonneg_left hi (by omega))
  omega

#print axioms grid
#print axioms far_root
#print axioms size_root
end
end SigmaAffineLift
