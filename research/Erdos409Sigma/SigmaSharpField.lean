import Mathlib

/-! A derivation preserves the elements algebraic over a field on which its values are controlled. -/

namespace SigmaSharp
noncomputable section
open IntermediateField Polynomial
open scoped Classical
variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable {B K : IntermediateField F L} {x : L} {D : Derivation F L L}

lemma adjoin_values {S : Set L} (s : adjoin F S ≤ K)
    (p : ∀ y∈S,D y∈K) (h : x∈adjoin F S) : D x∈K := by
  induction h using IntermediateField.adjoin_induction with
  | mem y hy => exact p y hy
  | algebraMap y => rw [D.map_algebraMap];exact zero_mem _
  | add _ _ _ _ a b => rw [map_add];exact add_mem a b
  | inv y h f =>
    rw [D.leibniz_inv,smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem (s h)) _)) f
  | mul y z h k a b =>
    rw [D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem (s h) b) (mul_mem (s k) a)

lemma evaluate_mem (s : B≤K) (h : x∈K) (p : Polynomial B) : aeval x p∈K := by
  induction p using Polynomial.induction_on' with
  | add _ _ a b => rw [map_add];exact add_mem a b
  | monomial n a => rw [aeval_monomial];exact mul_mem (s a.property) (pow_mem h n)

lemma remainder_mem (d : ∀ y∈B,D y∈K) (h : x∈K) (p : Polynomial B) :
    D (aeval x p)-aeval x (derivative p)*D x∈K := by
  induction p using Polynomial.induction_on' with
  | add p q a b =>
    rw [map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm]
    exact add_mem a b
  | monomial n a =>
    simp only [aeval_monomial,derivative_monomial,Derivation.leibniz,
      Derivation.leibniz_pow,smul_eq_mul,map_mul,map_natCast]
    convert mul_mem (pow_mem h n) (d _ a.property) using 1
    change _=x^n*D (algebraMap B L a)
    ring

lemma preserve [CharZero L] (s : B≤K) (d : ∀ y∈B,D y∈K)
    (h : x∈K) (a : IsAlgebraic B x) : D x∈K := by
  let p := minpoly B x
  have e : aeval x p=0 := minpoly.aeval B x
  have t := remainder_mem d h p
  rw [e,map_zero,zero_sub,neg_mem_iff] at t
  have n := (minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero e
  have b := div_mem t (evaluate_mem s h (derivative p))
  rwa [mul_div_cancel_left₀ _ n] at b

#print axioms adjoin_values
#print axioms preserve
end
end SigmaSharp
