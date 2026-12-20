import SigmaSpinConstantZero
import SigmaSpinNoStable

/-! The surviving monomials are exactly the ones supported on local units. -/

namespace SigmaSpin
noncomputable section
open SigmaContact Filter OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog SigmaVojta
open scoped Classical
open SigmaPlace
open SigmaGenericPair (variableAt)
open SigmaLookup (rate rate_top)
open SigmaLocalization (weight drop weigh valuation)
open Real (log)
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {m n : ℕ} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
variable (h : Sample u D s a q r y)

lemma vanish_mul (v : Vanishes u y x) (m : z∈place u y) :
    Vanishes u y (x*z) := by
  unfold Vanishes
  rw [mul_div_right_comm]
  exact mul_mem v m

lemma local_unit (p : ∀ᶠ i in u,(y i).Prime) (g : x∈place u y) :
    ¬Vanishes u y x ↔ invertible u y x := by
  constructor
  · intro h
    refine ⟨?_,g,?_⟩
    · rintro rfl
      apply h
      unfold Vanishes
      rw [zero_div];exact zero_mem _
    by_contra b
    exact h (fall_mem p b g)
  exact fun h => h.residue p

lemma product (p : ∀ᶠ i in u,(y i).Prime) (g : x∈place u y) (b : z∈place u y) :
    ¬Vanishes u y (x*z) ↔ (¬Vanishes u y x ∧ ¬Vanishes u y z) := by
  constructor
  · exact fun t => ⟨fun v => t (vanish_mul v b),fun v => t (mul_comm z x ▸ vanish_mul v g)⟩
  exact fun t => ((local_unit p g).mp t.1 |>.mul ((local_unit p b).mp t.2)).residue p

lemma powering (p : ∀ᶠ i in u,(y i).Prime) (g : x∈place u y) (n : ℕ) :
    ¬Vanishes u y (x^n) ↔ (n=0 ∨ ¬Vanishes u y x) := by
  induction n with
  | zero =>
    rw [pow_zero,local_unit p (one_mem _)]
    simp [invertible]
  | succ n ih =>
    rw [pow_succ,product p (pow_mem g _) g,ih]
    simp
    exact Or.inr

#print axioms vanish_mul
#print axioms local_unit
#print axioms product
#print axioms powering
end
end SigmaSpin
