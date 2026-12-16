import SigmaTiltBound

/-! The extra variable records the total degree of each individual term. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

lemma put_term (v : K →+* S) (w : Bool → S) (z : S) (j : ℕ) (e : Bool →₀ ℕ) (a : K) :
    put v w z (monomial j (MvPolynomial.monomial e a)) =
    v a * (w true^e true * w false^e false)*z^j := by
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,put_X,put_C,MvPolynomial.eval₂Hom_monomial,
    e.prod_fintype _ (fun _ => pow_zero _),Fintype.prod_bool]

lemma inflate_term (j : ℕ) (e : Bool →₀ ℕ) (a : K) :
    inflate (monomial j (MvPolynomial.monomial e a)) =
      monomial (j+e true+e false) (MvPolynomial.monomial e a) := by
  rw [inflate,put_term,←C_mul_X_pow_eq_monomial,MvPolynomial.monomial_eq,
    e.prod_fintype _ (fun _ => pow_zero _),Fintype.prod_bool]
  simp only [RingHom.comp_apply,map_mul,map_pow,pow_add,mul_pow]
  ring

#print axioms put_term
#print axioms inflate_term
end
end SigmaTilt
