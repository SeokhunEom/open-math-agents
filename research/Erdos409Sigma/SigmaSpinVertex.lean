import SigmaContactAlternatives

/-! The largest surviving weight of a one-variable power list is unique. -/

namespace SigmaSpin
noncomputable section
open SigmaContact
open scoped Classical
variable {A Q T : Prop} {s c a : ℚ} {n m k : ℕ} {i j : Cube 2}

def topPower (A : Prop) (n : ℕ) (s : ℚ) := if A ∧ 0< s then n else 0

lemma top_le : topPower A n s≤ n := by unfold topPower; split <;> omega

lemma top_ok : topPower A n s=0 ∨ A := by
  unfold topPower
  split
  · exact .inr (by tauto)
  exact .inl rfl

lemma top_pos (g : A) (h : 0< s) (e : 0< n) : 0< topPower A n s :=
  by simpa [topPower,g,h] using e

lemma top_weight (g : s≠0) (h : k≤ n) (e : k=0 ∨ A) :
    (k:ℚ)*s ≤ topPower A n s*s ∧
    ((k:ℚ)*s = topPower A n s*s → k=topPower A n s) := by
  refine ⟨?_,fun a => Nat.cast_injective (mul_right_cancel₀ g a)⟩
  unfold topPower
  split
  next w => exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) w.2.le
  next w =>
    rcases e with e|e
    · rw [e]
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt fun t => w ⟨e,t⟩)

def survives (A Q T : Prop) (i : Cube 2) :=
  (i.1.val=0 ∨ A) ∧ (i.2.1.val=0 ∨ Q) ∧ (i.2.2.val=0 ∨ T)

def peak (A Q T : Prop) (c s : ℚ) : Cube 2 :=
  (⟨topPower A 1 (c*(-2*(1+s))),Nat.lt_succ_iff.mpr (top_le.trans (by decide))⟩,
   ⟨topPower Q 2 c,Nat.lt_succ_iff.mpr top_le⟩,
   ⟨topPower T 2 (c*s),Nat.lt_succ_iff.mpr top_le⟩)

lemma survives_peak (A Q T : Prop) (c s : ℚ) : survives A Q T (peak A Q T c s) :=
  ⟨top_ok,top_ok,top_ok⟩

#print axioms top_le
#print axioms top_ok
#print axioms top_pos
#print axioms top_weight
#print axioms survives_peak
end
end SigmaSpin
