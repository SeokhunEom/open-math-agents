import SigmaKeelShift

/-! Repeated translation along the overlapping trace realizes integer progressions in all divisors. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

theorem cycle (b : Trace w I a Y 5 m y) (v : k*h+j≤ m+1) (q : 2≤ y)
    (d : |z|≤(y:ℤ)) (e : path w I h=taylor z I) :
    path w I (k*h+j)=taylor ((k:ℤ)*z) (path w I j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,add_comm (k*h),add_assoc] at v ⊢
    rw [follow b v q d e,ih (by omega),taylor_taylor,Nat.cast_succ,add_mul,one_mul,add_comm z]

lemma progression (b : Trace w I a Y 5 m y) (v : k*h+j≤ m+1) (q : 2≤ y)
    (d : |z|≤(y:ℤ)) (e : path w I h=taylor z I) (p : P∣path w I j)
    (l : P.natDegree=1) :
    eval (a:ℤ) P+(k:ℤ)*(P.leadingCoeff*z)∣(Y (k*h+j):ℤ) := by
  have t := (b.state _ v).value
  rw [cycle b v q d e,taylor_eval] at t
  have u₀ : eval ((a:ℤ)+k*z) P=eval (a:ℤ) P+(k:ℤ)*(P.leadingCoeff*z) := by
    have j := eq_X_add_C_of_natDegree_le_one l.le
    rw [←l,←leadingCoeff] at j
    conv_lhs => rw [j,eval_add,eval_mul,eval_X,eval_C,eval_C]
    conv_rhs => lhs;rw [j,eval_add,eval_mul,eval_X,eval_C,eval_C]
    ring
  rw [←t,←u₀]
  exact eval_dvd p

#print axioms cycle
#print axioms progression
end
end SigmaKeel
