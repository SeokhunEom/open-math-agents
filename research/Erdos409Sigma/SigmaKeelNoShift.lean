import SigmaKeelSteep

/-! Five times a nonzero shift cannot be paid for by at most three reciprocal slopes per position. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

theorem no_shift (b : Trace w I a Y 5 m y) (g : Segment L m Y) (e : SigmaTrio.Distinct M B₀ (Y 0))
    (d : I.natDegree=5) (v : h*h≤ m) (q : 2≤ y) (i : 0< h) (u₀ : h≤ L) (s : h≤ y)
    (c : path w I h=taylor z I) : z=0 := by
  have k := (Nat.le_mul_of_pos_left h i).trans (v.trans (Nat.le_succ m))
  have t := distance b g e d k c zero_le_one (fun _ _ P _ => change_le P)
  have f : |z|≤(y:ℤ) := by
    have n : |(z:ℚ)|≤ h := by linarith only [t,Nat.cast_nonneg (α:=ℚ) h]
    rw [←Int.cast_abs] at n
    exact (show |z|≤(h:ℤ) by exact_mod_cast n).trans (by exact_mod_cast s)
  by_contra w₀
  have o : 0< |(z:ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr w₀)
  have h₀ : 0<(h:ℚ) := by exact_mod_cast i
  have r : ∀ j< h,∀ P : ℤ[X],P∣path w I j → |change P|≤|(z:ℚ)|/h := by
    intro j l P h'
    by_cases a : P.natDegree=1
    · exact narrow i (steep b g v q u₀ f c w₀ l h' a)
    rw [change,ite_eq_right a,abs_zero]
    positivity
  have a₀ := distance b g e d k c (by positivity) r
  rw [mul_left_comm,mul_div_cancel₀ _ h₀.ne'] at a₀
  linarith only [a₀,o]

#print axioms no_shift
end
end SigmaKeel
