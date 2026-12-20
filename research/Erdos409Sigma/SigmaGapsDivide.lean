import SigmaGapsWide

/-! Dividing the level by a subpower natural number preserves the logarithmic scale. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma divide (p : 0<d) (h : d≤n) : n ≤ (2*d)*(n/d) := by
  have e : 1 ≤ n/d := Nat.div_pos h p
  have f := Nat.mod_add_div n d
  have g := Nat.mod_lt n p
  rw [mul_assoc]
  have := Nat.le_mul_of_pos_right d (show 0 < n/d from e)
  omega

lemma near (p : 0<d) (h : d≤n) (a : (2*d)^(k+1)≤n) :
    n^k ≤ (n/d)^(k+1) := by
  have v := divide p h
  have y : (2*d)^k≤n/d := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2*d)
    rw [←pow_succ']
    exact a.trans v
  apply (Nat.pow_le_pow_left v k).trans
  rw [mul_pow,pow_succ']
  exact Nat.mul_le_mul_right _ y

abbrev cut (N a : ℕ → ℕ) := fun i => N i/(a i+1)

lemma cuts (L : Tendsto N u atTop) (x : Dash u N a) (k : ℕ) :
    ∀ᶠ i in u,N i^k ≤ cut N a i^(k+1) := by
  have y := x.succ L
  filter_upwards [y 1,(SigmaRange.const L 2).mul y (k+1)] with i g h
  rw [pow_one] at g
  exact near (Nat.succ_pos _) g h

#print axioms divide
#print axioms near
#print axioms cuts
end
end SigmaGaps
