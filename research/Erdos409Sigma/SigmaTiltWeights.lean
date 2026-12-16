import SigmaTiltTerm

/-! Reading an individual coefficient after inserting the total degree. -/

namespace SigmaTilt
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {K L S : Type} [Field K] [Field L] [CommRing S]

theorem extract (f : Form K) (j : ℕ) (e : Bool →₀ ℕ) :
    ((inflate f).coeff (j+e true+e false)).coeff e=(f.coeff j).coeff e := by
  have ad (p q : Plane K) : (p+q).coeff e=p.coeff e+q.coeff e := rfl
  induction f using Polynomial.induction_on' with
  | add p q a b => simp only [map_add,coeff_add,ad,a,b]
  | monomial k p =>
    induction p using MvPolynomial.induction_on' with
    | add p q a b =>
      simp only [map_add,coeff_add,ad,a,b]
    | monomial u a =>
      rw [inflate_term,coeff_monomial,coeff_monomial]
      by_cases h : u=e
      · subst u
        simp
      split_ifs <;> simp [h]

theorem weights {f : Form K} {d j : ℕ} {e : Bool →₀ ℕ}
    (h : (inflate f).natDegree ≤ d) (a : (f.coeff j).coeff e ≠ 0) :
    j+e true+e false ≤ d := by
  rw [←extract] at a
  exact (le_natDegree_of_ne_zero (fun b => a (by rw [b];simp))).trans h

#print axioms extract
#print axioms weights
end
end SigmaTilt
