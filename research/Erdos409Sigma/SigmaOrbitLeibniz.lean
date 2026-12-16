import SigmaOrbitSpace

/-! Binomial formula for ordinary iterates of a derivation. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma iter_add (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x+y)=D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

lemma iter_sub (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x-y)=D^[n] x - D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]

lemma iter_fixed (h : D x=0) (n : ℕ) (y : K) :
    D^[n] (x*y)=x*D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,D.leibniz,h,mul_zero,
      add_zero,smul_eq_mul]

lemma leibniz (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x*y) = ∑ i∈range (n+1), (n.choose i:K)*D^[i] x*D^[n-i] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f (i : ℕ) := (n.choose i:K)*D^[i+1] x*D^[n-i] y
    let g (i : ℕ) := (n.choose i:K)*D^[i] x*D^[n+1-i] y
    rw [Function.iterate_succ_apply',ih,map_sum]
    have step : ∀ i∈range (n+1),
        D ((n.choose i:K)*D^[i] x*D^[n-i] y) = f i+g i := by
      intro i hi
      have e := mem_range.mp hi
      dsimp only [f,g]
      rw [show n+1-i=(n-i)+1 by omega]
      simp only [Function.iterate_succ_apply',D.leibniz,smul_eq_mul,D.map_natCast]
      ring
    rw [sum_congr rfl step,sum_add_distrib,sum_range_succ f,sum_range_succ' g,
      sum_range_succ _ (n+1),sum_range_succ' _ n]
    have mid : ∑ i∈range n,f i + ∑ i∈range n,g (i+1) =
        ∑ i∈range n, ((n+1).choose (i+1):K)*D^[i+1] x*D^[n+1-(i+1)] y := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [f,g]
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
      ring
    rw [show _ + f n + (_ + g 0) = (∑ i∈range n,f i) + (∑ i∈range n,g (i+1)) +
          g 0 + f n by abel,mid]
    simp only [g,f,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,Nat.sub_self,
      Nat.sub_zero]

#print axioms iter_add
#print axioms iter_sub
#print axioms iter_fixed
#print axioms leibniz
end
end SigmaOrbit
