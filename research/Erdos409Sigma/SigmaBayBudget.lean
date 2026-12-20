import SigmaFoamRecover
import SigmaQuintEventual

/-! The first sampled input admits an upper bound by the fifth power of the level times a subpower factor. -/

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

abbrev origin (x p : ℕ → ℕ) := fun i => x (p i)

lemma pow_dash (g : Dash u V m) (d : ℕ) : Dash u V (fun i => m i^d) := by
  intro k
  simpa only [pow_mul] using g (d*k)

lemma fifth (s : Sample u x V H K p) :
    ∃ E : ℕ → ℕ,Dash u V E ∧ ∀ᶠ i in u,origin x p i≤ V i^5*E i := by
  refine ⟨_,pow_dash s.short 80,?_⟩
  filter_upwards [s.runs] with i h
  obtain ⟨a,q,r,_,_,_,_,_,_,_,_,_,_,m,_,n,_,y,z⟩ := h.triple
  let B := H i^(K i+16)
  change x (p i)≤_
  rw [z,s.scale]
  calc
    _ ≤ B*(B*B)^2 := Nat.mul_le_mul m.le (Nat.pow_le_pow_left (Nat.mul_le_mul n.le y.le) _)
    _ = (H i^K i)^5*H i^80 := by
      unfold B
      rw [pow_add]
      ring

#print axioms origin
#print axioms pow_dash
#print axioms fifth
end
end SigmaBay
