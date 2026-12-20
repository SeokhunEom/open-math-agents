import SigmaHarvestReduction
import SigmaMinorWitness

/-! The sampled row basis is integral and the true initial state comes from a listed instruction. -/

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

lemma Frame.bounded (z : Frame l A Q T k Z) (w : Window u N d A Q) :
    ∀ᶠ i in u,SigmaMinor.Bounded (N i^5) (sample Z i) := by
  filter_upwards [eventually_all.mpr (z.low w)] with i h
  intro j
  obtain ⟨a,b,y⟩ := h j
  refine ⟨a,by rw [Int.natAbs_natCast];exact b,?_⟩
  rw [Int.cast_natCast]
  exact y

lemma Frame.seedRow (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (s : Setup l (box N) m Z C) :
    ∃ e : ℕ → Duo I, Small u N plain e ∧
      ∀ᶠ i in u,readAt (e i) (sample Z i) (A i 0) (Q i 0) := by
  obtain ⟨e,t,p,_⟩ := s.offer (z.initial w)
  exact ⟨e,t,(SigmaForecast.read e Z A Q 0).mp p⟩

lemma nonzero {v : ℚ} {M : ℕ} (p : Thin M v) : v≠0 := by
  obtain ⟨a,b,h,_,g,_,e⟩ := p
  rcases e with rfl|rfl
  · exact (by positivity : (0:ℚ)< a/(b:ℚ)).ne'
  exact neg_ne_zero.mpr (by positivity : (0:ℚ)< a/(b:ℚ)).ne'

#print axioms Frame.bounded
#print axioms Frame.seedRow
#print axioms nonzero
end
end SigmaPin
