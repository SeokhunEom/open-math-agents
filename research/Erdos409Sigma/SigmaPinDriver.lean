import SigmaPinSafe
import SigmaDriverApply

/-! Turn the prediction into a correct driver with one sequence of instructions for all short offsets. -/

namespace SigmaPin
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaGenericPair (variableAt)
open SigmaTables (constants plain)
open SigmaLookup (Short lookup on_label)
open SigmaWidePath (Tables)
open SigmaTiny (Thin)
variable {u : Ultrafilter ℕ} {N K L : ℕ → ℕ} {l : Tendsto N u atTop}
variable {T : Set (U u)} {x y z : U u} {a q : ℕ → ℕ} {k : ℕ}
open SigmaPackBox (Low Fit width)
open SigmaTri (field)
open SigmaQuint (Window origin node here Offset)
variable {d : ℕ} {A Q : ℕ → ℕ → ℕ} {j : Offset u N}
open SigmaTri (val source)
open SigmaQuint (pick next Captures zero)
variable {I : Type} {Z : I → U u}
open SigmaShortRank (Robust Spans promote)
open SigmaBox (Preserves locus Natural)

open SigmaCorrespondence (Step phi)
variable {j' : Offset u N}
open SigmaLookup (Small)
open SigmaProbes (sample lift form tables determined)
variable [Fintype I] {o y₁ y₂ : ℕ → I → ℚ} {r : ℕ → ℚ}
open SigmaProbes (Fresh)
open SigmaForecast (Vec Duo Machine Setup state)
open SigmaProbes (equation)
open SigmaForecast (Source Tested point readAt InBox transition)
variable {b m : ℕ} {C : ℕ → Machine I b} {e f g : ℕ → Duo I}
open SigmaRange (Dash)
variable {a₀ : ℕ → ℕ}
open SigmaRepeat (Seed Returns Pattern)
open SigmaForecast (Program)
variable {D : ℕ → ℕ → Duo I}
open SigmaIndex (Ratio Safe)
open SigmaDriver (Large Edge Correct)

lemma correct (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) :
    Correct u N (limit N d) Z (select (limit N d) C) (fun i => (C i).laws)
      (fun i => (C i).one) A Q := by
  intro j b e a h
  obtain ⟨f,t,g⟩ := z.predict w m₀ c s b a h
  refine ⟨f,t,?_⟩
  filter_upwards [g,rootBound l w.pos m₀] with i p r
  exact ⟨p.1,p.2.1,p.2.2.ratio r⟩

lemma largeAt (w : Window u N d A Q) (t : Dash u N a₀) :
    ∀ᶠ i in u,Large (limit N d i) (A i (a₀ i)) (Q i (a₀ i)) := by
  filter_upwards [w.chain ⟨a₀,t⟩] with i p
  obtain ⟨a,q,_,_,r,b,g,_⟩ := p.1 (a₀ i) (Nat.le_succ _)
  exact ⟨a,q,b,g,r⟩

theorem Frame.program (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4≤ m) (c : Isolated l (width m N) (field l T : Set (U u))) :
    ∃ D,∀ b,Dash u N b → Program l b Z A Q D := by
  obtain ⟨b,C,s⟩ := z.setup w (show m≠0 by omega)
  obtain ⟨e,a,p⟩ := z.seedRow w s
  have t : Tendsto (limit N d) u atTop := (SigmaQuint.top w.pos).comp l
  have r : Small u N plain (limit N d) := SigmaLookup.table u N plain fun n _ => SigmaQuint.floor d n
  exact SigmaDriver.run l z.free (z.bounded w) s.valid (s.listed.map Machine.one)
    (one s.one) a p t r (fun _ h => largeAt w h) (listed s r) (correct z w m₀ c s)

#print axioms correct
#print axioms largeAt
#print axioms Frame.program
end
end SigmaPin
