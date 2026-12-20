import SigmaPadAccurate

/-! An approximate left inverse detects the largest coefficient. -/

namespace SigmaPad
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}
open SigmaPeak
variable {V : (I → ℚ) → Prop} {w : I → ℚ} {s : Finset I}

variable {P : I → Fin (m+1) → ℚ}

def err (P : I → Fin (m+1) → ℚ) (J : ℕ → I → ℚ) (i j : I) :=
  (∑ n,P i n * J n j) - if i=j then 1 else 0

def Left (p : ℕ) (P : I → Fin (m+1) → ℚ) (J : ℕ → I → ℚ) :=
  ∀ i j,padicNorm p (err P J i j)<1

lemma defect (P : I → Fin (m+1) → ℚ) (J : ℕ → I → ℚ) (e : I → ℚ) (i : I) :
    form e (err P J i)=form (P i) (fun n => coeff J e n)-e i := by
  simp only [err,form,coeff,mul_sub,sum_sub_distrib,mul_sum]
  rw [sum_comm]
  congr 1
  · apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp

theorem Left.big (h : Left p P J) (e : I → ℚ) (i : I) (d : e i≠0)
    (v : ∀ j,padicNorm p (e j)≤ padicNorm p (e i)) :
    padicNorm p (e i) ≤ padicNorm p (form (P i) (fun n => coeff J e n)) := by
  have a := lt_of_le_of_ne (padicNorm.nonneg (p:=p) (e i)) (padicNorm.nonzero d).symm
  have y : padicNorm p (form e (err P J i))< padicNorm p (e i) := by
    apply padicNorm.sum_lt' _ a
    intro j _
    rw [padicNorm.mul]
    exact (mul_le_mul_of_nonneg_right (v j) (padicNorm.nonneg _)).trans_lt
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left (h i j) a)
  rw [defect] at y
  let z := form (P i) (fun n => coeff J e n)
  have t : padicNorm p (e i)≤ max (padicNorm p z) (padicNorm p (z-e i)) := by
    conv_lhs => rw [←sub_sub_cancel z (e i)]
    exact subBound (le_max_left _ _) (le_max_right _ _)
  exact (le_max_iff.mp t).resolve_right y.not_ge

#print axioms defect
#print axioms Left.big
end
end SigmaPad
