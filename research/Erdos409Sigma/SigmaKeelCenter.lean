import SigmaKeelTranslation

/-! The normalized second coefficient is additive under multiplication. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

def center (P : ℤ[X]) : ℚ := (P.nextCoeff:ℚ)/P.leadingCoeff

def change (P : ℤ[X]) : ℚ :=
  if P.natDegree=1 then 1/(P.leadingCoeff:ℚ) else 0

lemma center_mul (p : P≠0) (q : Q≠0) : center (P*Q)=center P+center Q := by
  have a := leadingCoeff_ne_zero.mpr p
  have b := leadingCoeff_ne_zero.mpr q
  have h : (P.leadingCoeff:ℚ)≠0 := Int.cast_ne_zero.mpr a
  have k : (Q.leadingCoeff:ℚ)≠0 := Int.cast_ne_zero.mpr b
  unfold center
  rw [leadingCoeff_mul,←coeff_one_reverse,reverse_mul (mul_ne_zero a b),mul_coeff_one,
    coeff_zero_reverse,coeff_zero_reverse,coeff_one_reverse,coeff_one_reverse]
  push_cast
  field_simp
  ring

lemma center_pow (p : P≠0) (k : ℕ) : center (P^k)=(k:ℚ)*center P := by
  induction k with
  | zero => simp [center,nextCoeff]
  | succ k ih =>
    rw [pow_succ,center_mul (pow_ne_zero _ p) p,ih,Nat.cast_succ]
    ring

lemma center_zero (d : P.natDegree=0) : center P=0 := by
  rw [center,nextCoeff_eq_zero.mpr (.inl d),Int.cast_zero,zero_div]

#print axioms center
#print axioms change
#print axioms center_mul
#print axioms center_pow
#print axioms center_zero
end
end SigmaKeel
