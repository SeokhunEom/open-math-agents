import SigmaPitchMonomials

/-! An irrational constant slope separates all monomial eigenvalues. -/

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

def frequency (c : K) (i : Index) := (i (.inl ()):K)+i (.inr ())*c

lemma unique (h : ∀ s : ℚ,c≠(s:K)) : Function.Injective (frequency c) := by
  intro i j e
  unfold frequency at e
  have b : i (.inr ())=j (.inr ()) := by
    by_contra n
    have t : (i (.inr ()):K)-(j (.inr ()):K)≠0 := sub_ne_zero.mpr (by exact_mod_cast n)
    apply h (((j (.inl ()):ℚ)-i (.inl ()))/((i (.inr ()):ℚ)-j (.inr ())))
    rw [Rat.cast_div,Rat.cast_sub,Rat.cast_sub,Rat.cast_natCast,Rat.cast_natCast,
      Rat.cast_natCast,Rat.cast_natCast,eq_div_iff t]
    linear_combination e
  rw [b,add_left_inj] at e
  ext a
  rcases a with (_|_)
  · exact_mod_cast e
  exact b

lemma eigen (hq : q≠0) (hr : r≠0) (a : δ q=q) (b : ld δ r=c) (i : Index) :
    δ (term q r i)=frequency c i*term q r i := by
  have z : ld δ (term q r i)=frequency c i := by
    rw [term,ld_mul δ (pow_ne_zero _ hr) (pow_ne_zero _ hq),ld_pow δ hq,ld_pow δ hr,b,
      show ld δ q=1 by rw [ld,a,div_self hq],mul_one,frequency]
  exact (div_eq_iff (show term q r i≠0 from mul_ne_zero (pow_ne_zero _ hq) (pow_ne_zero _ hr))).mp z

#print axioms unique
#print axioms eigen
end
end SigmaPitch
