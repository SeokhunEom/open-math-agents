import SigmaAffineWitness

/-! A power margin below cubic cofactor height removes the cubic coefficient from the lifted chart. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
set_option exponentiation.threshold 5000

lemma Model.drop (m : Model R q a x f) (p : R^2048 ≤ q)
    (h : 0 ≤ a) (d : R^600*a ≤ q^3) : f 3=0 := by
  have b := m.den.big
  have g : R^513 < q := high b p (by decide)
  have n : 8*R^512 ≤ R^513 := by
    rw [pow_succ' R 512]
    exact mul_le_mul_of_nonneg_right b (pow_nonneg m.den.pos.le _)
  have large : 1 ≤ q := (one_le_pow₀ m.den.lo).trans p
  have hi : 8 * |x*a| ≤ q^3 := by
    rw [abs_mul,abs_of_nonneg h,←mul_assoc]
    apply le_trans _ d
    apply mul_le_mul_of_nonneg_right _ h
    exact ((mul_le_mul_of_nonneg_left m.den.bound (by decide : (0:ℤ) ≤ 8)).trans n).trans
      (pow_le_pow_right₀ m.den.lo (by decide : 513 ≤ 600))
  have y : 8*(R^512*q^2) < q^3 := by
    rw [←mul_assoc,pow_succ' q 2]
    exact mul_lt_mul_of_pos_right (n.trans_lt g) (by positivity)
  have z : |f 3*q^3| < q^3 := by
    have t : f 3*q^3=x*a-low f q := by
      rw [←m.value,eval_cubic,low];ring
    rw [t,sub_eq_add_neg]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_neg]
    linarith [low_est m.coef large (le_refl 2),show 0<q^3 by positivity]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ q^3 by positivity)] at z
  by_contra e
  have l := abs_pos.mpr e
  exact z.not_ge (le_mul_of_one_le_left (by positivity) (by omega))

lemma Model.deg (m : Model R q a x f) (p : R^2048 ≤ q)
    (h : 0 ≤ a) (d : R^600*a ≤ q^3) : (cubic f).natDegree ≤ 2 := by
  rw [cubic,m.drop p h d,map_zero,zero_mul,add_zero]
  compute_degree!

#print axioms Model.drop
#print axioms Model.deg
end
end SigmaAffineLift
