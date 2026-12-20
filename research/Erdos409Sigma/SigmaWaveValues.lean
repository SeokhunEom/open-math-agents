import SigmaWaveBasis
import SigmaSailOrbit

/-! Every observed divisor at a fixed position has bounded size in the encoded scale. -/

namespace SigmaWave
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain constants)
open SigmaLookup (lookup Short Small mem_lookup)
open SigmaGenericPair (variableAt)
open SigmaWidePath (Tables)
variable {u : Ultrafilter ℕ} {M L R : ℕ → ℕ} {l : Tendsto M u atTop}
variable {X : Type} {f : ℕ → X} {k : ℕ} {C : ℕ → Finset ℕ} {j n : ℕ}
variable {r : Tendsto R u atTop}
open IntermediateField
open OAI.NumberTheory.Transcendence.Fields
open SigmaTri (cl field)
open SigmaLookup (rate_top)
open SigmaBox (Natural locus)
variable {T S : Set (U u)} {x : U u} {I : Type} {z : I → U u}
open SigmaSail (Track All Recovery Observed Possible Sample Interior states)
open SigmaUltralog (N)
variable {Y : ℕ → ℕ → ℕ} {v p H K m : ℕ → ℕ}

def Values (u : Ultrafilter ℕ) (Y : ℕ → ℕ → ℕ) :=
  {x : U u | ∃ (j : ℕ) (v : ℕ → ℕ),N u v=x ∧ ∀ᶠ i in u,v i∣Y j i}

lemma observed : Observed u Y⊆Values u Y := by
  intro x h
  obtain ⟨j,p,t,w⟩ := Set.mem_iUnion.mp h
  exact ⟨j,p,t,w.mono fun _ y => y.2⟩

lemma positive {b c t : ℕ} (h : Possible b c t) : 0< c := by
  obtain ⟨a,q,r,y,g,e⟩ := h
  have r₀ : 0< r := e.pr.elim (fun k => k.symm ▸ Nat.one_pos) (fun j => j.pos)
  rw [e.input]
  exact Nat.mul_pos e.pa.pos (pow_pos (Nat.mul_pos e.pq.pos r₀) 2)

lemma Level.natural (a : Level u M L R) (s : Track u M Y) (g : x∈Values u Y) :
    Natural u R x := by
  obtain ⟨j,v,rfl,h⟩ := g
  refine ⟨v,?_,rfl⟩
  filter_upwards [s j,h,a.lower] with i w t b
  refine (Nat.le_of_dvd (positive w) t).trans (w.size.trans ?_)
  have y := Nat.pow_le_pow_left b 5
  rw [←pow_mul] at y
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by
    intro g
    have m := w.size
    rw [g] at m
    exact (positive w).not_ge (by simpa using m))) (by decide : 8≤2*5)).trans y

#print axioms observed
#print axioms positive
#print axioms Level.natural
end
end SigmaWave
