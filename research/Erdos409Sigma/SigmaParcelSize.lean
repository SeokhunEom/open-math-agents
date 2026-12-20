import SigmaParcelDigit

/-! Packing a preceding integer increases the logarithm of the code by at most a constant and twice its logarithmic size. -/

namespace SigmaParcel
noncomputable section
open Real (log)

lemma low (n k : ℕ) : 0< pair n k := by unfold pair;positivity

lemma size (n k : ℕ) : pair n k+1 ≤ 8*(n+1)^2*(k+1) := by
  let B := 2^width n
  obtain ⟨p,h⟩ : n< B ∧ B≤2*(n+1) := bits n
  have g : 2*(n+B*k)+1 < 2*B*(k+1) := by nlinarith
  calc
    _ ≤ B*(2*B*(k+1)) := Nat.mul_lt_mul_of_pos_left g (by omega : 0< B)
    _ = 2*B^2*(k+1) := by ring
    _ ≤ 2*(2*(n+1))^2*(k+1) := by gcongr
    _ = _ := by ring

def length (n : ℕ) := Real.log ((n+1:ℕ):ℝ)

lemma cap (n k : ℕ) : length (pair n k) ≤ Real.log 8 + 2*length n + length k := by
  have b : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
  have w : (0:ℝ) < ((k+1:ℕ):ℝ) := by positivity
  unfold length
  have e := Real.log_le_log (by positivity : (0:ℝ) < ((pair n k+1:ℕ):ℝ))
    (Nat.cast_le.mpr (size n k))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) w.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Nat.cast_ofNat] at e
  exact e

#print axioms low
#print axioms size
#print axioms length
#print axioms cap
end
end SigmaParcel
