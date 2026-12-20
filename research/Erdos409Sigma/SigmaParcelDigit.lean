import Mathlib

/-! A digit width and one natural number can be recovered from the parity pattern of a positive code. -/

namespace SigmaParcel
noncomputable section
variable {n m k j : ℕ}

def width (n : ℕ) := Nat.log 2 (n+1)+1

def pair (n k : ℕ) := 2^width n*(2*(n+2^width n*k)+1)

lemma bits (n : ℕ) : n<2^width n ∧ 2^width n ≤ 2*(n+1) := by
  refine ⟨lt_trans (Nat.lt_succ_self n) (Nat.lt_pow_succ_log_self (by decide) (n+1)),?_⟩
  rw [width,pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

lemma order (e : 2^n*(2*k+1)=2^m*(2*j+1)) : n≤ m := by
  by_contra! w
  obtain ⟨z,h⟩ := Nat.exists_eq_add_of_le (show m+1≤ n from w)
  rw [h,pow_add,pow_succ,mul_assoc,mul_assoc] at e
  have p := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^m) e
  omega

lemma decode (e : pair n k=pair m j) : n=m ∧ k=j := by
  have w : width n=width m := le_antisymm (order e) (order e.symm)
  unfold pair at e
  rw [←w] at e
  have b := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^width n) e
  have a : n+2^width n*k=m+2^width n*j := by omega
  have h := congrArg (· % 2^width n) a
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (bits _).1,Nat.mod_eq_of_lt (w.symm ▸ (bits m).1)] at h
  subst m
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel a)⟩

#print axioms width
#print axioms pair
#print axioms bits
#print axioms order
#print axioms decode
end
end SigmaParcel
