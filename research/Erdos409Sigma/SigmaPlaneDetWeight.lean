import SigmaPlaneDetTriangle

/-! Any injection into pairs of exponents pays at least the explicit triangular cost. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

omit [DecidableEq ι] in
lemma weight (g : 6*t+n*(n+1)*(n+2) ≤ 6*Fintype.card ι*n) : Weight ι t := by
  intro e h
  have j : Fintype.card ι*n ≤ (∑ i,(n-order (e i))) + ∑ i,order (e i) := by
    rw [←sum_add_distrib,←card_univ,←smul_eq_mul,←sum_const]
    apply sum_le_sum
    intro i _
    omega
  rw [mul_assoc 6] at g
  have y := deficit h n
  omega

abbrev limit (r n : ℕ) := (6*r*n-n*(n+1)*(n+2))/6

omit [DecidableEq ι] in
lemma cap (n : ℕ) : Weight ι (limit (Fintype.card ι) n) := by
  by_cases h : n*(n+1)*(n+2) ≤ 6*Fintype.card ι*n
  · apply weight (n:=n)
    unfold limit
    omega
  intro _ _
  rw [limit,Nat.sub_eq_zero_of_le (not_le.mp h).le,Nat.zero_div]
  exact Nat.zero_le _

#print axioms weight
#print axioms cap
end
end SigmaPlaneDet
