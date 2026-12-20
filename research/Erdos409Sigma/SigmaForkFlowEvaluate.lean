import SigmaCrossGrowthTight

/-! Apply the finite Taylor substitution to one square and a constant difference. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

variable [CharZero K]

lemma eval_pair {j' : ℕ} (e : A*(x*y^2)-B*(b*r^2)=c) (h : D A=0) (j : D B=0)
    (k : D c=0) (px : D^[m] x=0) (py : D^[n] y=0) (pb : D^[i] b=0)
    (pr : D^[j'] r=0) (s : K) (v : value D s b=0) :
    A*(value D s x*(value D s y)^2)=c := by
  have u := congrArg (value D s) e
  have l := kill_mul px (kill_sq py)
  have m' := kill_mul pb (kill_sq pr)
  rw [eval_sub _ (kill_mul (first h) l) (kill_mul (first j) m'),eval_fixed _ k,
    eval_const _ h l,eval_const _ j m',eval_mul _ px (kill_sq py),
    eval_mul _ pb (kill_sq pr),eval_sq _ py,v,zero_mul,mul_zero,sub_zero] at u
  exact u

omit [CharZero K] in
lemma closed_eval {R : Subring K} (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (h : ∀ i : ℕ, D^[i] x∈R) (k : D^[n] x=0) (hs : t∈R) :
    value D t x∈R := by
  rw [eval_at _ k]
  apply R.sum_mem
  intro j _
  rw [term,div_eq_mul_inv]
  exact R.mul_mem (R.mul_mem (R.pow_mem hs _) (h _)) (iR _ (Nat.factorial_pos _))

#print axioms eval_pair
#print axioms closed_eval
end
end SigmaForkFlow
