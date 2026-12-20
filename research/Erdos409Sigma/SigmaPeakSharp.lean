import SigmaPeakMaximum
import SigmaPeakCubic

/-! A dominant convolution coefficient at the sum of the first maxima. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

open Nat

lemma First.split (hx : First p n x j) (hy : First p n y k)
    (px : 0 < padicNorm p (x j)) (py : 0 < padicNorm p (y k))
    {a b : ℕ} (t : a+b ≤ n) (s : a < j ∨ b < k) :
    padicNorm p (x a*y b) < padicNorm p (x j)*padicNorm p (y k) := by
  rw [padicNorm.mul]
  rcases s with e|e
  · exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (hy.bound b (by omega)) (padicNorm.nonneg _))
      (mul_lt_mul_of_pos_right (hx.strict a e) py)
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (hx.bound a (by omega)) (padicNorm.nonneg _))
    (mul_lt_mul_of_pos_left (hy.strict b e) px)

lemma First.atSum (hx : First p n x j) (hy : First p n y k)
    (px : 0 < padicNorm p (x j)) (py : 0 < padicNorm p (y k)) (s : j+k≤n) :
    padicNorm p (conv x y (j+k)) = padicNorm p (x j)*padicNorm p (y k) := by
  unfold conv
  rw [←padicNorm.mul]
  apply peak (i:=(j,k)) (HasAntidiagonal.mem_antidiagonal.mpr rfl)
  · rw [padicNorm.mul]
    exact mul_pos px py
  rintro ⟨a,b⟩ h w
  have z : a+b=j+k := HasAntidiagonal.mem_antidiagonal.mp h
  change padicNorm p (x a*y b) < padicNorm p (x j*y k)
  rw [padicNorm.mul (x j)]
  apply hx.split hy px py (z.trans_le s)
  simp only [ne_eq,Prod.mk.injEq] at w
  omega

lemma First.mul (hx : First p n x j) (hy : First p n y k)
    (px : 0 < padicNorm p (x j)) (py : 0 < padicNorm p (y k)) (s : j+k≤n) :
    First p n (conv x y) (j+k) := by
  have eq := hx.atSum hy px py s
  refine ⟨s,?_,?_⟩
  · intro i hi
    rw [eq]
    apply padicNorm.sum_le' _ (mul_pos px py).le
    intro t ht
    have z := (HasAntidiagonal.mem_antidiagonal.mp ht).trans_le hi
    rw [padicNorm.mul]
    exact mul_le_mul (hx.bound _ (by omega)) (hy.bound _ (by omega))
      (padicNorm.nonneg _) px.le
  intro i hi
  rw [eq]
  apply padicNorm.sum_lt' _ (mul_pos px py)
  intro t ht
  have z := (HasAntidiagonal.mem_antidiagonal.mp ht).trans_lt hi
  exact hx.split hy px py (z.le.trans s) (by omega)

#print axioms First.split
#print axioms First.atSum
#print axioms First.mul
end
end SigmaPeak
