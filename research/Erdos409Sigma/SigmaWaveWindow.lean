import SigmaWaveValues

/-! Each interior point of the quintic sample has a finite linear basis drawn from actual divisors at fixed offsets. -/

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

def Compressed (l : Tendsto M u atTop) (Y : ℕ → ℕ → ℕ) :=
  ∀ k,∃ L,Short (k+1) u M L ∧ Linear l L (Values u Y)

lemma compress (l : Tendsto M u atTop) (s : Track u M Y) (e : Recovery l Y) :
    Compressed l Y := by
  intro k
  obtain ⟨T,L,g,h,y,w⟩ := e k
  obtain ⟨R,a⟩ := Level.exists l y
  refine ⟨L,y,linear l a g (fun _ t => a.natural s (observed (h t)))
    (fun _ t => a.natural s t) ?_⟩
  rintro _ ⟨i,v,rfl,b⟩
  exact w i v b

theorem window (s : Sample u v M H K p) (e : Interior u H m) :
    Compressed s.top (states v p m) :=
  compress s.top (s.track e) (s.recover e)

#print axioms Compressed
#print axioms compress
#print axioms window
end
end SigmaWave
