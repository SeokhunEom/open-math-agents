import SigmaBayChange
import SigmaBayAllowance

/-! Every subpower horizon at a sampled start is a rough boundary segment after a close change of level. -/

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
open SigmaQuota (degree degree_pos)
variable {T R B X : ℕ}

theorem segment (s : Sample u x V H K p) (g : Dash u V m) :
    ∃ W,Close u V W ∧ ∀ᶠ i in u,Segment (W i) (m i) (orbit x p i) := by
  obtain ⟨W,c,v⟩ := slow s g
  refine ⟨W,c,?_⟩
  filter_upwards [v,change s c degree 4,change s c 1 2,c.top.eventually
    (eventually_ge_atTop 256)] with i t d b l
  rw [pow_one] at b
  have r : 2*x (p i)≤ W i^7 := b.trans (Nat.pow_le_pow_right (by omega) (by decide))
  obtain ⟨B,z,w⟩ := allowance (by omega : 1≤ W i) d
  have f (j : ℕ) (h : j≤ m i+1) : Shape (W i) B (x (p i+j)) := by
    obtain ⟨y,e⟩ := t j (by omega)
    have g : Rough (W i) (x (p i+j+1)) := by
      rw [Nat.add_assoc]
      exact (t (j+1) (by omega)).1
    exact ⟨y,SigmaHeavy.classify s.chain (by omega) y g (e.trans r) (e.trans w)⟩
  intro j h
  refine ⟨(t j (by omega)).1,?_⟩
  unfold orbit
  rw [←Nat.add_assoc]
  exact SigmaSail.adjacent s.chain l ((t j (by omega)).2.trans r) z
    (f _ (by omega)) (by rw [Nat.add_assoc];exact f _ (by omega))

#print axioms segment
end
end SigmaBay
