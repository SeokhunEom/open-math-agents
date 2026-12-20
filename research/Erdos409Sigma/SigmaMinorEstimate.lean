import SigmaMinorHeight
import SigmaMinorCramer
import SigmaMinorInteger

/-! A box of independent integer witnesses bounds coefficients at every prime. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

def mat (H : Matrix I I ℤ) := (Int.castRingHom ℚ).mapMatrix H

lemma determinant (H : Matrix I I ℤ) : (mat H).det = H.det := by
  rw [mat,←RingHom.map_det]
  rfl

theorem estimate (e : H.det≠0) (h : ∀ i j,(H i j).natAbs ≤ B)
    (w : ∀ i,padicNorm p (form x ((mat H).row i))≤1) (j : I) :
    padicNorm p (x j) ≤ (cap I B:ℚ) := by
  have g (i) : padicNorm p ((mat H *ᵥ x) i)≤1 := by
    rw [mulVec,dotProduct_comm]
    exact w i
  have v : padicNorm p (((mat H).updateCol j (mat H *ᵥ x)).det)≤1 := by
    apply integral
    intro i k
    rw [updateCol_apply]
    split
    · exact g i
    exact padicNorm.of_int _
  rw [replace,determinant,padicNorm.mul] at v
  have t : (0:ℚ)< H.det.natAbs := by exact_mod_cast Int.natAbs_pos.mpr e
  have s := (mul_le_mul_of_nonneg_right (lower e) (padicNorm.nonneg _)).trans v
  rw [inv_mul_le_iff₀ t,mul_one] at s
  exact s.trans (by exact_mod_cast height h)

#print axioms determinant
#print axioms estimate
end
end SigmaMinor
