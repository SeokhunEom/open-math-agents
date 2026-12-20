import SigmaTideDisk

/-! Restrict the root-free disk and compare polynomial values at integral and complex arguments. -/

namespace SigmaTide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {P Q R A B F G : ℤ[X]} {z w : ℂ} {r s : ℝ} {t u : ℤ} {k j n m : ℕ}

lemma Safe.inner (h : Safe P z r) (b : ‖z-w‖+s≤ r) : Safe P w s := by
  intro v e
  apply h
  have c := norm_sub_le (z-w) (v-w)
  rw [sub_sub_sub_cancel_right,norm_sub_rev v w] at c
  exact c.trans ((add_le_add_right e _).trans b)

lemma value_cast (t : ℤ) (P : ℤ[X]) : value t P=((eval t P:ℤ):ℂ) :=
  eval₂_at_apply (Int.castRingHom ℂ) _

lemma Safe.size (h : Safe P z r) (b : ‖z-w‖+3≤ r) {a : ℝ} (l : a≤3) (v : a≤((eval t P:ℤ):ℝ)) :
    a≤‖value w P‖ := by
  by_cases e : P.natDegree=0
  · have f := eq_C_of_natDegree_eq_zero e
    rw [f,eval_C] at v
    rw [f]
    change a≤‖eval₂ (Int.castRingHom ℂ) w (C _)‖
    rw [eval₂_C]
    change a≤‖((P.coeff 0):ℂ)‖
    rw [Complex.norm_intCast]
    exact v.trans (le_abs_self _)
  exact l.trans ((h.inner b).lower e (by norm_num))

#print axioms Safe.inner
#print axioms value_cast
#print axioms Safe.size
end
end SigmaTide
