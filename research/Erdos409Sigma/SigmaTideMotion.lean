import SigmaTideSum

/-! One transition moves each complex root within distance three of a root of the preceding integral polynomial. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

lemma left : A∣input A Q R := dvd_mul_right .. 
lemma mid : Q∣input A Q R := dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right ..) (by decide : 2≠0)) _
lemma last : R∣input A Q R := dvd_mul_of_dvd_right (dvd_pow (dvd_mul_left ..) (by decide : 2≠0)) _

lemma avoids (a : 2≤‖value w A‖) (p : 3≤‖value w Q‖) (e : R=1 ∨ 3≤‖value w R‖) :
    value w (output A Q R)≠0 := by
  have c := norm_sub_norm_le (value w A) (-1)
  rw [norm_neg,norm_one,sub_neg_eq_add] at c
  have k : 1≤‖value w A+1‖ := by linarith only [a,c]
  intro v
  rw [output,map_sub,map_mul,map_add,map_one,sub_eq_zero] at v
  have b := (part_bound p e).trans (le_mul_of_one_le_left (norm_nonneg _) k)
  rw [←norm_mul,v,norm_one] at b
  norm_num at b

theorem motion (h : Safe (input A Q R) z r)
    (a : 2≤ eval t A) (p : 3≤ eval t Q) (e : R=1 ∨ 3≤ eval t R) :
    Safe (output A Q R) z (r-3) := by
  intro w c
  have f := le_sub_iff_add_le.mp c
  exact avoids ((h.dvd left).size (t:=t) f (by norm_num) (by exact_mod_cast a))
    ((h.dvd mid).size (t:=t) f le_rfl (by exact_mod_cast p))
    (e.imp_right fun d => (h.dvd last).size (t:=t) f le_rfl (by exact_mod_cast d))

#print axioms left
#print axioms mid
#print axioms last
#print axioms avoids
#print axioms motion
end
end SigmaTide
