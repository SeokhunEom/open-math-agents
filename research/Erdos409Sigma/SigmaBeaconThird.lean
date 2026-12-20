import SigmaBeaconIntegral

/-! Two algebraic coordinates of a multiplicative triple determine the third algebraically. -/

namespace SigmaBeacon
noncomputable section
open SigmaSpin SigmaContact
open scoped Classical
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation ℂ Γ)
variable {a b c x y z A Q R : ℂ} {s : ℚ} {p q r L i j : ℕ}

lemma companion (g : Same x y) (t : IsAlgebraic ℚ x) : IsAlgebraic ℚ y := by
  obtain ⟨i,j,_,k,l⟩ := g
  exact IsAlgebraic.of_pow k (l ▸ t.pow i)

lemma reciprocal (e : x*y=1) (h : IsAlgebraic ℚ x) : IsAlgebraic ℚ y := by
  rw [show y=x⁻¹ by exact eq_inv_of_mul_eq_one_right e]
  exact h.inv

lemma fill_one (e : source a b c=1) (h : IsAlgebraic ℚ a) (k : IsAlgebraic ℚ b) :
    IsAlgebraic ℚ c := by
  rw [source,mul_pow,←mul_assoc] at e
  exact IsAlgebraic.of_pow (by decide : 0<2) (reciprocal e (h.mul (k.pow 2)))

lemma fill_two (e : source a b c=1) (h : IsAlgebraic ℚ b) (k : IsAlgebraic ℚ c) :
    IsAlgebraic ℚ a := by
  rw [source,mul_comm] at e
  exact reciprocal e ((h.mul k).pow 2)

#print axioms companion
#print axioms reciprocal
#print axioms fill_one
#print axioms fill_two
end
end SigmaBeacon
