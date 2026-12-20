import SigmaKeelIterate
import SigmaKeelResidues

/-! Rough values force every translated linear factor to advance by at least the gap per cycle. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma steep (b : Trace w I a Y 5 m y) (g : Segment L m Y)
    (v : h*h≤ m) (q : 2≤ y) (u₀ : h≤ L) (d : |z|≤(y:ℤ)) (e : path w I h=taylor z I)
    (r : z≠0) (f : j< h) (p : P∣path w I j) (l : P.natDegree=1) :
    (h:ℤ)≤|P.leadingCoeff*z| := by
  have s := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0< P.natDegree by omega))
  have w₀ := mul_ne_zero s r
  by_contra! t
  obtain ⟨k,i,n⟩ := residue (eval (a:ℤ) P) w₀
  have y₀ : k*h+j≤ m := by
    have w := Nat.mul_le_mul_right h (show k+1≤ h by omega)
    rw [Nat.succ_mul] at w
    omega
  have z₀ := n.trans (progression b (y₀.trans (Nat.le_succ _)) q d e p l)
  have v₀ := Int.natAbs_dvd_natAbs.mpr z₀
  rw [Int.natAbs_natCast] at v₀
  have a₀ := abs_pos.mpr w₀
  have u₁ := (g _ y₀).1 _ (by omega) v₀
  omega

lemma narrow (v : 0< h) (t : (h:ℤ)≤|P.leadingCoeff*z|) :
    |change P|≤|(z:ℚ)|/h := by
  have a : (0:ℚ)< h := by exact_mod_cast v
  unfold change
  split
  next e =>
    have b := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0< P.natDegree by omega))
    have c : 0< |(P.leadingCoeff:ℚ)| := abs_pos.mpr (Int.cast_ne_zero.mpr b)
    rw [abs_div,abs_one,div_le_div_iff₀ c a,one_mul,mul_comm,←abs_mul,←Int.cast_mul,←Int.cast_abs]
    exact_mod_cast t
  rw [abs_zero]
  positivity

#print axioms steep
#print axioms narrow
end
end SigmaKeel
