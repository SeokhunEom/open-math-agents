import SigmaExcludeImpossible

/-! A fixed multiple of a subpower list fits the weaker root. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma price {z : ℕ} (k : ℕ) (r : C^(k*2)≤n) (e : z^(k*2)≤n) :
    (C*z)^k≤n := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_pow,sq n]
  exact Nat.mul_le_mul r e

lemma listed (h : Small u N plain c) (d : ℕ) :
    ∃ V : ℕ → Finset I,(∀ C : ℕ,∀ᶠ n in atTop,(C*(V n).card)^d≤n) ∧
      ∀ᶠ i in u,c i∈V (N i) := by
  obtain ⟨V,w,e⟩ := h (d*2)
  refine ⟨fun n => V n (),fun C => ?_,e⟩
  filter_upwards [w,eventually_ge_atTop (C^(d*2))] with n a b
  exact price d b (a ())

lemma cheap (h : 0<n) (r : m*(s*(C+1)*d+1)≤d*((C+1)*n)) :
    s*m<n := by
  by_contra! y
  have z : 0 < m := by by_contra! t;rw [show m=0 by omega,mul_zero] at y;omega
  have f := Nat.mul_le_mul_right ((C+1)*d) y
  nlinarith only [f,z,r]

#print axioms price
#print axioms listed
#print axioms cheap
end
end SigmaGaps
