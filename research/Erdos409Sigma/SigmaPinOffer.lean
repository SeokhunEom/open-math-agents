import SigmaPinData
import SigmaRangeShort

/-! A listed representation of the current pair gives a listed representation of the true successor. -/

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

abbrev inc (l : Tendsto N u atTop) (j : Offset u N) : Offset u N :=
  ⟨fun i => j.val i+1,SigmaRange.Dash.succ j.property l⟩

lemma Frame.future (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : Source l (box N) m Z)
    (a : Small u N plain e) (h : state Z e=point u A Q j.val) :
    InBox l (box N) Z (point u A Q (inc l j).val) := by
  have g := pair l w j
  have f := pair l w (inc l j)
  have a₁ : form (lift u (fun i => (e i).1)) Z=here A j := congrArg Prod.fst h
  have q₁ : form (lift u (fun i => (e i).2)) Z=here Q j := congrArg Prod.snd h
  have p : here A j∈SigmaQuint.span l Z := by
    rw [←a₁]
    apply v.descend (a.map Prod.fst)
    rw [a₁]
    exact (natural g.1).bounded l
  have r : here Q j∈SigmaQuint.span l Z := by
    rw [←q₁]
    apply v.descend (a.map Prod.snd)
    rw [q₁]
    exact (natural g.2).bounded l
  have t := z.basis.move w z.captured p r (inc l j).property
  exact ⟨⟨t.1,f.1⟩,t.2,f.2⟩

#print axioms Frame.future
end
end SigmaPin
