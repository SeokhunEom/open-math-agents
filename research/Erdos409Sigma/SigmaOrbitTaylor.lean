import SigmaOrbitLeibniz

/-! A finite Taylor evaluation used on elements killed by an iterate of the derivation. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

def term (D : Derivation F K K) (c x : K) (i : ℕ) : K := c^i * D^[i] x / i.factorial

def value (D : Derivation F K K) (c x : K) : K := ∑ᶠ i : ℕ,term D c x i

lemma after (h : D^[n] x=0) (l : n ≤ m) : D^[m] x=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,Function.iterate_add_apply,h,Function.iterate_fixed D.map_zero]

lemma cutoff (h : D^[n] x=0) (c : K) (i : ℕ) (l : n ≤ i) : term D c x i=0 := by
  rw [term,after h l,mul_zero,zero_div]

lemma eval_sum (h : ∀ i ≥ n,term D v x i=0) :
    value D v x = ∑ i∈range n,term D v x i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun e => hi (h _ e))

lemma eval_at (v : K) (h : D^[n] x=0) :
    value D v x = ∑ i∈range n,term D v x i := eval_sum (cutoff h v)

lemma eval_fixed (v : K) (f : D x=0) : value D v x=x := by
  rw [eval_at v (show D^[1] x=0 from f)]
  simp [term]

lemma eval_linear (v : K) (f : D (D x)=0) : value D v x=x+v*D x := by
  rw [eval_at v (show D^[2] x=0 from f)]
  simp [sum_range_succ,term]

lemma eval_add (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x+y)=value D v x+value D v y := by
  have a := after hx (le_max_left n m)
  have b := after hy (le_max_right n m)
  rw [eval_at v (show D^[max n m] (x+y)=0 by rw [iter_add,a,b,zero_add]),
    eval_at v a,eval_at v b,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [term,term,term,iter_add,mul_add,add_div]

lemma eval_sub (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x-y)=value D v x-value D v y := by
  have a := after hx (le_max_left n m)
  have b := after hy (le_max_right n m)
  rw [eval_at v (show D^[max n m] (x-y)=0 by rw [iter_sub,a,b,sub_zero]),
    eval_at v a,eval_at v b,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [term,term,term,iter_sub,mul_sub,sub_div]

#print axioms after
#print axioms cutoff
#print axioms eval_sum
#print axioms eval_at
#print axioms eval_fixed
#print axioms eval_linear
#print axioms eval_add
#print axioms eval_sub
end
end SigmaOrbit
