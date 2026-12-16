import SigmaHashIterate

/-! Fit the auxiliary base between two consecutive powers at the original level and compare triangular exponents. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

lemma triangular (r : ℕ) : 2*width r = r*(r+1) := by
  induction r with
  | zero => simp [width]
  | succ r ih => rw [width]; linarith

lemma length (a : ℕ) :
    ∃ r : ℕ,0 < r ∧ (need r+2)*a ≤ width r*(a+1) ∧ (r+1)*a ≤ need r := by
  let r := 8*(a+1)
  have u := triangular r
  have l : (2*r+4)*a ≤ width r := by
    unfold r at *
    nlinarith
  refine ⟨r,by unfold r; omega,?_,?_⟩
  · unfold need
    linarith
  unfold need
  nlinarith

lemma sandwich (K T : ℕ) (h : 0 < K) :
    ∀ᶠ N : ℕ in atTop, ∃ n ≥ T, (base n)^K ≤ N ∧ N ≤ (base n)^(K+1) := by
  let U := 16^K
  have u : 1 < U := one_lt_pow₀ (by decide) h.ne'
  filter_upwards [eventually_ge_atTop (U^(max T K))] with N t
  let n := Nat.log U N
  have w : max T K ≤ n := Nat.le_log_of_pow_le u t
  have z : N ≠ 0 := (lt_of_lt_of_le (by positivity) t).ne'
  refine ⟨n,by omega,?_,?_⟩
  · have y := Nat.pow_log_le_self U z
    change (16^K)^n ≤ N at y
    rw [base,←pow_mul,mul_comm,pow_mul]
    exact y
  have y : N < U^(n+1) := (Nat.log_lt_iff_lt_pow u z).mp (Nat.lt_succ_self n)
  refine y.le.trans ?_
  unfold U base
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_add,mul_add,mul_comm K n]
  omega

#print axioms triangular
#print axioms length
#print axioms sandwich
end
end SigmaSieveHash
