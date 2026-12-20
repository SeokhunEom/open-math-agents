import SigmaKeelCenterGeom

/-! At most three reciprocal slopes contribute to the change in the normalized coefficient of a quintic. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

def extra (Q R : ℤ[X]) := if R=1 ∨ Q=R then (0:ℚ) else change R

lemma part_center (q : (L:ℤ)< eval t Q) (r : R=1 ∨ (L:ℤ)< eval t R) :
    center (part Q R)=center ((Q*R)^2)+change Q+extra Q R := by
  unfold part extra
  split
  next h =>
    rw [ite_eq_left (Or.inl h),h,mul_one,center_series q (by decide),add_zero]
  next h =>
    split
    next v =>
      rw [ite_eq_left (Or.inr v),←v,←sq,←pow_mul,center_series q (by decide),add_zero]
    next y =>
      have u₀ := r.resolve_left h
      have a := geom_gain q 2
      have b := geom_gain u₀ 2
      rw [ite_eq_right (not_or.mpr ⟨h,y⟩),center_mul a.finish b.finish,
        center_series q (by decide),center_series u₀ (by decide),mul_pow,center_mul a.start b.start]
      ring

theorem center_step (a : (L:ℤ)< eval t A) (q : (L:ℤ)< eval t Q)
    (r : R=1 ∨ (L:ℤ)< eval t R) (v : 1<(input A Q R).natDegree) :
    center (output A Q R)=center (input A Q R)+change A+change Q+extra Q R := by
  have b := add_unit a
  have p := part_gain q r
  have d : 1<((A+1)*part Q R).natDegree := by rw [(b.mul p).degree];exact v
  rw [output,center_sub d,center_mul b.finish p.finish,center_add,part_center q r,
    input,center_mul b.start p.start]
  ring

#print axioms extra
#print axioms part_center
#print axioms center_step
end
end SigmaKeel
