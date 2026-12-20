import SigmaBayBudget

/-! Shrinking the level by a subpower factor preserves the fifth-power upper exponent. -/

namespace SigmaBay
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
open SigmaGaps (Population first pos cut)
open SigmaVojta.Orbit (Chain)
open SigmaSail (Sample Shape Possible)
open SigmaHeavy (Rough)
open SigmaFoam (Segment)
variable {u : Ultrafilter ℕ} {V H K W p x a b y z h m E G : ℕ → ℕ}
variable {k n d j : ℕ} {l : Tendsto V u atTop}
variable {I : Type} {c : ℕ → I}
variable {P : ℕ → Prop}

lemma change (s : Sample u x V H K p) (c : Close u V W) (k f : ℕ) :
    ∀ᶠ i in u,(f*x (p i))^k≤ W i^(5*k+1) := by
  obtain ⟨E,d,q⟩ := fifth s
  have b := (SigmaRange.const s.top f).mul d
  filter_upwards [q,b (k*2),c.near (5*(k*2)+1)] with i a v t
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,←pow_mul,show (5*k+1)*2=5*(k*2)+1+1 by omega]
  have h : f*x (p i)≤ V i^5*(f*E i) :=
    (Nat.mul_le_mul_left f a).trans_eq (by ring)
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow,←pow_mul]
  exact (Nat.mul_le_mul_left _ v).trans (by rw [←pow_succ];exact t)

#print axioms change
end
end SigmaBay
