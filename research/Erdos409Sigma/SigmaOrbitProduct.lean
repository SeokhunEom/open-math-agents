import SigmaOrbitTaylor
import SigmaOrbitRectangle

/-! The finite Taylor substitution preserves products of elements with terminating series. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma kill_mul (h : D^[n] x=0) (k : D^[m] y=0) : D^[n+m] (x*y)=0 := by
  rw [leibniz]
  apply sum_eq_zero
  intro i _
  by_cases b : n ≤ i
  · rw [after h b,mul_zero,zero_mul]
  rw [after k (show m ≤ n+m-i by omega),mul_zero]

variable [CharZero K]

lemma coefficient (i j : ℕ) (x y v : K) :
    v^(i+j)*(((i+j).choose i:K)*x*y)/(i+j).factorial =
    (v^i*x/i.factorial)*(v^j*y/j.factorial) := by
  have a : (i.factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have b : (j.factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have c : ((i+j).factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have d : ((i+j).choose i:K)*(i.factorial:K)*j.factorial=(i+j).factorial := by
    have u := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at u
    exact_mod_cast u
  rw [pow_add,div_mul_div_comm,div_eq_div_iff c (mul_ne_zero a b),←d]
  ring

lemma term_mul (D : Derivation F K K) (v x y : K) (k : ℕ) :
    term D v (x*y) k = ∑ i∈range (k+1),term D v x i*term D v y (k-i) := by
  rw [term,leibniz,mul_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have p := coefficient i (k-i) (D^[i] x) (D^[k-i] y) v
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at p
  exact p

lemma eval_mul (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x*y)=value D v x*value D v y := by
  rw [eval_at v (kill_mul hx hy),eval_at v hx,eval_at v hy,
    rectangle (cutoff hx v) (cutoff hy v)]
  exact sum_congr rfl (fun i _ => term_mul _ _ _ _ _)

#print axioms kill_mul
#print axioms coefficient
#print axioms term_mul
#print axioms eval_mul
end
end SigmaOrbit
