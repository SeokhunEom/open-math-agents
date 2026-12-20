import SigmaPitchChord

/-! A pair is algebraically independent if its monomials are linearly independent. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaRank (ld_mul)
open IntermediateField
variable {K : Type} [Field K] [CharZero K] {s : ℚ} {q r a z : K}
variable (δ : Derivation ℚ K K)
open Finset MvPolynomial
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {E : IntermediateField ℚ K} {c : K}

abbrev Keys := Unit ⊕ Unit
abbrev Index := Keys →₀ ℕ

def pair (q r : K) := Sum.elim (fun _ : Unit => q) (fun _ : Unit => r)

def term (q r : K) (i : Index) := q^(i (.inl ()))*r^(i (.inr ()))

omit [CharZero K] in
lemma evaluate {F : Type} [Field F] [Algebra F K] (i : Index) (b : F) :
    aeval (pair q r) (monomial i b)=b • term q r i := by
  rw [aeval_monomial,Finsupp.prod_fintype _ _ (by intro j;exact pow_zero _),
    Fintype.prod_sum_type,Algebra.smul_def]
  simp [pair,term]

omit [CharZero K] in
lemma criteria {F : Type} [Field F] [Algebra F K] (h : LinearIndependent F (term q r)) :
    AlgebraicIndependent F (pair q r) := by
  apply algebraicIndependent_iff.mpr
  intro p e
  have z : ∑ i∈p.support,p.coeff i • term q r i=0 := by
    conv_lhs => arg 2; ext i; rw [←evaluate]
    rw [←map_sum,support_sum_monomial_coeff]
    exact e
  have k := linearIndependent_iff'.mp h p.support (fun i => p.coeff i) z
  apply MvPolynomial.ext
  intro i
  change p.coeff i=0
  by_contra v
  exact v (k _ (mem_support_iff.mpr v))

#print axioms evaluate
#print axioms criteria
end
end SigmaPitch
