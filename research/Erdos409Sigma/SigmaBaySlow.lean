import SigmaBayCharge

/-! Each subpower interval has only large prime factors after replacing the level by an asymptotically equal power. -/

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

abbrev orbit (x p : ℕ → ℕ) (i j : ℕ) := x (p i+j)

lemma slow (s : Sample u x V H K p) (g : Dash u V m) :
    ∃ W,Close u V W ∧ ∀ᶠ i in u,∀ j≤ m i+2,
      Rough (W i) (orbit x p i j) ∧ orbit x p i j≤2*x (p i) := by
  let L i := m i+3
  have t : Dash u V L := g.add (SigmaRange.const s.top 3) s.top
  have q := charge s t (.of_forall fun i => by unfold L;omega)
  have c := SigmaGaps.close s.top q
  refine ⟨_,c,?_⟩
  filter_upwards [SigmaGaps.shorter s.top q,c.top.eventually (eventually_ge_atTop 1)] with i h b
  have k := SigmaGaps.slow (zero_lt_one.trans (s.chain.gt (p i))) h
  intro j e
  have y : j< L i := by unfold L;omega
  have v : x (p i+L i)-x (p i)< x (p i) := (Nat.le_mul_of_pos_left _ b).trans_lt k
  have u₀ := s.chain.inc.monotone (Nat.add_le_add_left y.le (p i))
  exact ⟨SigmaHeavy.rough s.chain y k,by unfold orbit;omega⟩

#print axioms orbit
#print axioms slow
end
end SigmaBay
