import SigmaKeelRun

/-! The allowed growth interval contains only the unit ratio when the denominator is small. -/

namespace SigmaKeel
noncomputable section
open Polynomial Finset SigmaTide
open scoped Classical
variable {P Q R A B F G I S T : ℤ[X]} {L k j n m d h : ℕ} {t u z w : ℤ}
variable {U V W : Prop} {r s : ℚ}
open SigmaHeavy (Rough)
open SigmaFoam (Trace Segment path path_zero path_succ up)
variable {Y : ℕ → ℕ} {B₀ M a y : ℕ}

lemma Rate.rigid (a : Rate L k r) (e : k*(r.den+1)< L) : r=1 := by
  by_contra w
  have h := lt_of_le_of_ne a.lo (Ne.symm w)
  have q : 0<(r.den:ℚ) := by exact_mod_cast r.den_pos
  have t : (r.den:ℚ)< r.num := by
    rw [←Rat.den_mul_eq_num]
    exact lt_mul_of_one_lt_right q h
  have i : (r.den:ℤ)< r.num := by exact_mod_cast t
  have g : (r.den:ℚ)+1≤ r.num := by exact_mod_cast (show (r.den:ℤ)+1≤ r.num by omega)
  have l : (k:ℚ)*(r.den+1)< L := by exact_mod_cast e
  have b : 0≤(L:ℚ)-k := by nlinarith only [l,mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) q.le]
  have y := mul_le_mul_of_nonneg_left a.hi q.le
  rw [←mul_assoc,Rat.den_mul_eq_num] at y
  nlinarith only [l,(mul_le_mul_of_nonneg_right g b).trans y]

lemma Rate.fifth (d₀ : d≤5) (a : Rate L k (r^d)) (e : k*(r.den^5+1)< L) :
    r^d=1 := by
  apply a.rigid
  rw [Rat.den_pow]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.pow_le_pow_right r.den_pos d₀) _)) e

lemma fifth_one (h : r^5=1) : r=1 :=
  (show Odd 5 from ⟨2,rfl⟩).pow_injective (h.trans (one_pow _).symm)

#print axioms Rate.rigid
#print axioms Rate.fifth
#print axioms fifth_one
end
end SigmaKeel
