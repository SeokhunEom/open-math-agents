import SigmaFourthGrowthEventual

/-! A geometric mean bound on adjacent cofactors controls each input prime relative to the next base. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}

def Edge (d e N q a r b : ℕ) := SigmaThreeMin.Step N q a r b ∧
  (a*b)^e ≤ N^(2*(e+d))

lemma Edge.cost (h : Edge d e N q a r b) :
    (a*q)^e ≤ N^(e+d)*r^e := by
  have g := h.1.eq
  unfold SigmaThreeMin.phi at g
  have m : a*q^2 ≤ b*r^2 := by nlinarith only [g]
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  calc
    _ = (a*(a*q^2))^e := by rw [←pow_mul,mul_comm e,pow_mul];congr 1;ring
    _ ≤ (a*(b*r^2))^e := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ m) e
    _ = (a*b)^e*(r^e)^2 := by rw [←mul_assoc,mul_pow,←pow_mul,mul_comm 2,pow_mul]
    _ ≤ _ := by
      rw [mul_pow (N^(e+d)),←pow_mul N,mul_comm (e+d)]
      exact Nat.mul_le_mul_right _ h.2

lemma Edge.variable (h : Edge d e N q a r b) (w : d < e) :
    a^e ≤ N^(e-1)*r^e ∧ q^e ≤ N^(e-1)*r^e := by
  have f (x y : ℕ) (k : N<y) (b : (x*y)^e ≤ N^(e+d)*r^e) :
      x^e ≤ N^(e-1)*r^e := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos h.1.src.scale e)
    rw [mul_right_comm,←pow_add]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left k.le e)).trans ?_
    rw [←mul_pow]
    exact b.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h.1.src.scale (by omega)))
  exact ⟨f a q h.1.src.lq h.cost,f q a h.1.src.la (by rw [mul_comm];exact h.cost)⟩

#print axioms Edge.cost
#print axioms Edge.variable
end
end SigmaCross
