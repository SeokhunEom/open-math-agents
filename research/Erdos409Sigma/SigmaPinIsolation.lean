import SigmaPinDriver
import SigmaTinyLabel
import SigmaTinyGap

/-! Two short integers suffice to force a narrow element of the common field to be a constant. -/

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

omit [Fintype I] in
lemma Frame.isolated (z : Frame l A Q T k Z) (w : Window u N d A Q) :
    Isolated l (width (SigmaTiny.order k) N) (field l T : Set (U u)) := by
  intro x h e
  obtain ⟨a,q,p,r,g⟩ := e.label l
  have m := SigmaTiny.label p r
  have v : x∈Tables l := SigmaTiny.read z.stable (one_mem (field l T)) h m g
  have b := SigmaBox.generators (w.series l) z.captured
  exact ⟨SigmaBox.algebraic_small l b h,v⟩

theorem exclude (d : ℕ) : SigmaHarvest.Exclude d := by
  intro u N A Q l w r
  obtain ⟨T,k,I,i,Z,z⟩ := frame l w
  have t : 4≤ SigmaTiny.order k := by unfold SigmaTiny.order;omega
  obtain ⟨_,p⟩ := z.program w t (z.isolated w)
  exact z.impossible w r p

#print axioms Frame.isolated
#print axioms exclude
end
end SigmaPin
