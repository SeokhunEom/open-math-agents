import SigmaPeakSharp
import SigmaPeakPrecision

/-! Two output rows produce a peak among the first three times as many coefficients. -/

namespace SigmaPeak
noncomputable section
open Filter Finset SigmaProbes
open scoped Classical
variable {p m n j k : ℕ} [Fact p.Prime] {c d B : ℚ} {I : Type} [Fintype I]
variable {x y z : ℕ → ℚ} {e f g a b q r o : I → ℚ} {J : ℕ → I → ℚ}

lemma Precision.first (h : Precision p m J B) (a : padicNorm p (form e (J 0))=1) :
    ∃ j ≤ m,First p (3*m) (coeff J e) j ∧
      1 ≤ padicNorm p (coeff J e j) ∧ Box p e (B*padicNorm p (coeff J e j)) := by
  obtain ⟨j,v⟩ := SigmaPeak.first p m (coeff J e)
  have pn := padicNorm.nonneg (p:=p) (coeff J e j)
  refine ⟨j,v.le,⟨by have := v.le;omega,h.long pn v.bound,v.strict⟩,?_,h.short e _ pn v.bound⟩
  rw [←a]
  exact v.bound 0 (Nat.zero_le _)

lemma tensor_peak (u : First p (3*m) (coeff J b) j) (v : First p (3*m) (coeff J r) k)
    (s : 1 ≤ padicNorm p (coeff J b j)) (t : 1 ≤ padicNorm p (coeff J r k))
    (a : j≤ m) (d : k≤ m) :
    padicNorm p (form (tensor b r r) (cube J (j+k+k))) =
      padicNorm p (coeff J b j)*padicNorm p (coeff J r k)*padicNorm p (coeff J r k) := by
  rw [eval]
  have i := zero_lt_one.trans_le s
  have l := zero_lt_one.trans_le t
  have h : j+k≤3*m := by omega
  have eq := u.atSum v i l h
  rw [(u.mul v i l h).atSum v (eq.symm ▸ mul_pos i l) l (by omega),eq]

#print axioms Precision.first
#print axioms tensor_peak
end
end SigmaPeak
