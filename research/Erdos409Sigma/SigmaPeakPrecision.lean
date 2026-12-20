import SigmaPeakCubic
import SigmaPeakBounds

/-! A finite test for integrality and a common bound for the later coefficients. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

open Nat
def Test (p m : ℕ) (J : ℕ → I → ℚ) (e : I → ℚ) :=
  ∀ n ≤ m,padicNorm p (coeff J e n) ≤ 1

structure Precision (p m : ℕ) (J : ℕ → I → ℚ) (B : ℚ) : Prop where
  pos : 1≤B
  short : ∀ (e : I → ℚ) (c : ℚ),0≤c → (∀ n ≤ m,padicNorm p (coeff J e n) ≤ c) → Box p e (B*c)
  tail : ∀ n, m < n → n≤3*m → Box p (J n) (B⁻¹)

lemma Precision.long (v : Precision p m J B) (t : 0≤c)
    (h : ∀ n ≤ m,padicNorm p (coeff J e n) ≤ c) :
    ∀ n ≤ 3*m,padicNorm p (coeff J e n) ≤ c := by
  intro n hn
  by_cases a : n ≤ m
  · exact h n a
  have s : 0<B := zero_lt_one.trans_le v.pos
  exact (box_form (v.short e c t h) (v.tail n (lt_of_not_ge a) hn)
    (mul_nonneg s.le t) (inv_nonneg.mpr s.le)).trans (by rw [mul_comm B,mul_inv_cancel_right₀ s.ne'])

lemma Precision.test (v : Precision p m J B) (u : Test p m J e) :
    Box p e B ∧ Test p (3*m) J e :=
  ⟨by simpa only [mul_one] using v.short e 1 zero_le_one u,v.long zero_le_one u⟩

lemma Test.add (u : Test p m J e) (v : Test p m J f) : Test p m J (e+f) := by
  intro i hi
  rw [coeff,form_add]
  exact bound (u i hi) (v i hi)

lemma conv_le (h : ∀ j≤ m,padicNorm p (x j)≤1) (t : ∀ j≤ m,padicNorm p (y j)≤1) :
    ∀ j≤ m,padicNorm p (conv x y j)≤1 := by
  intro j hj
  apply padicNorm.sum_le' _ zero_le_one
  intro i hi
  have a := (HasAntidiagonal.mem_antidiagonal.mp hi).trans_le hj
  rw [padicNorm.mul]
  exact (mul_le_mul_of_nonneg_right (h _ (by omega)) (padicNorm.nonneg _)).trans (by
    rw [one_mul]
    exact t _ (by omega))

lemma Test.tri (u : Test p m J e) (v : Test p m J f) (w : Test p m J g) (h : n≤ m) :
    padicNorm p (form (tensor e f g) (cube J n)) ≤ 1 := by
  rw [eval]
  exact conv_le (conv_le u v) w n h

#print axioms Precision.long
#print axioms Precision.test
#print axioms Test.add
#print axioms conv_le
#print axioms Test.tri
end
end SigmaPeak
