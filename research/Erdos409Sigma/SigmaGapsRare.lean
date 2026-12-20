import SigmaGapsPrice

/-! A short label cannot erase a fixed power saving. -/

namespace SigmaGaps
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}

lemma few {T : Finset ℕ} (h : 1<n)
    (p : (s*m)^((k+1)*2)≤n) (q : T.card ≤ m*Nat.nthRoot (k+1) (n^k)) :
    s*T.card<n := by
  let z := Nat.nthRoot (k+1) (n^k)
  have e : z^(k+1)≤n^k := Nat.pow_nthRoot_le (.inl (Nat.succ_ne_zero k))
  apply (Nat.mul_le_mul_left s q).trans_lt
  rw [←mul_assoc]
  apply lt_of_not_ge
  intro f
  have g := Nat.pow_le_pow_left f ((k+1)*2)
  change _ ≤ (s*m*z)^((k+1)*2) at g
  rw [mul_pow,pow_mul z] at g
  have y := g.trans (Nat.mul_le_mul p (Nat.pow_le_pow_left e 2))
  rw [←pow_mul,←pow_succ'] at y
  exact (Nat.pow_lt_pow_right h (by omega : k*2+1<(k+1)*2)).not_ge y

#print axioms few
end
end SigmaGaps
