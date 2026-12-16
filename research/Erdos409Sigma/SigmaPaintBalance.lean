import SigmaPaintVolume

/-! Minimize the positive integral volume to obtain a single balanced coloring for every subset. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]
variable [Fintype I] [Fintype T]

lemma balance (g : T × J ≃ I) (R : Matrix I J ℤ) (h : 0 < volume g R) :
    ∃ P : Matrix I J ℤ, Same R P ∧
      ∀ S : Finset I, S.card ≤ Fintype.card T * modRank P S := by
  let D := fun v : ℕ => 0 < v ∧ ∃ P : Matrix I J ℤ, Same R P ∧ volume g P = v
  have e : ∃ v, D v := ⟨_,h,R,fun _ => Iff.rfl,rfl⟩
  obtain ⟨a,P,l,r⟩ := Nat.find_spec e
  have p : 0 < volume g P := r.symm ▸ a
  refine ⟨P,l,fun S => ?_⟩
  obtain ⟨Q,k,b,v,w⟩ := step g P S
  have c : 0 < volume g Q := by
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at w
    exact (Nat.mul_pos (by positivity) p).ne w
  have j : volume g P ≤ volume g Q := by
    rw [r]
    exact Nat.find_min' e ⟨c,Q,fun f => (l f).trans (v f),rfl⟩
  have i : 2^S.card ≤ (2 : ℕ)^(k*Fintype.card T) :=
    Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ j).trans w.le) p
  have d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp i
  rw [mul_comm k] at d
  exact d.trans (Nat.mul_le_mul_left _ b)

#print axioms balance
end
end SigmaPaint
