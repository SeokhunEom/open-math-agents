import SigmaFlatCoverCount

/-! Absorb any fixed trimming loss into a slightly weaker power saving. -/

namespace SigmaFlatCover
noncomputable section
open Finset Filter Module
open scoped Classical
variable {I V : Type} [AddCommGroup V] [Module ℚ V]
variable {E : I → V →ₗ[ℚ] ℚ} {x : V} {S T : Finset I} {L D B n m : ℕ}
variable {A U : Finset (Finset I)}

def threshold (N K : ℕ) := Nat.nthRoot (K+1) (N^K)+1

lemma trigger {K N : ℕ} (h : threshold N K ≤ m) : N^K ≤ m^(K+1) := by
  exact (not_le.mp (fun g => (not_lt_of_ge ((Nat.le_nthRoot_iff (by omega)).mpr g)) h)).le

lemma allowance (K L : ℕ) :
    ∀ᶠ N : ℕ in atTop,(threshold N K * L)^(2*K+1+1) < N^(2*K+1) := by
  filter_upwards [eventually_gt_atTop ((2*L)^(2*K+1+1)),eventually_gt_atTop 0] with N h p
  let B := Nat.nthRoot (K+1) (N^K)
  have r : 1 ≤ B := (Nat.le_nthRoot_iff (by omega)).mpr (by rw [one_pow];exact Nat.one_le_pow _ _ p)
  have g : B^(K+1) ≤ N^K := (Nat.le_nthRoot_iff (by omega)).mp le_rfl
  have t : threshold N K * L ≤ B*(2*L) := by
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (show B+1 ≤ B*2 by omega)
  apply (Nat.pow_le_pow_left t _).trans_lt
  rw [mul_pow,pow_succ N (2*K)]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right ((2*L)^(2*K+1+1)) (show B^(2*K+1+1) ≤ N^(2*K) by
    rw [show 2*K+1+1=(K+1)*2 by omega,mul_comm 2 K,pow_mul,pow_mul]
    exact Nat.pow_le_pow_left g _))
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

#print axioms trigger
#print axioms allowance
end
end SigmaFlatCover
