import SigmaPinTrue

/-! Every accepted listed successor represents the actual successor up to one narrow rational scaling. -/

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

def Relates (Z : I → U u) (l : Tendsto N u atTop) (m : ℕ) (g f : ℕ → Duo I) :=
  ∃ t∈constants l,Narrow u (width m N) t ∧ (state Z g).2=t*(state Z f).2 ∧
    (state Z f).1=t^2*(state Z g).1

lemma Frame.trial (z : Frame l A Q T k Z) (w : Window u N d A Q)
    (m₀ : 4≤ m) (c : Isolated l (width m N) (field l T : Set (U u)))
    (s : Setup l (box N) m Z C) (a : Small u N plain e) (h : state Z e=point u A Q j.val)
    (r : state Z f=point u A Q (inc l j).val)
    (b : Small u N plain g) (p : ∀ᶠ i in u,Allows (limit N d i) (C i) (e i) (g i)) :
    Relates Z l m g f := by
  have v := z.source w (show m≠0 by omega)
  have t := z.future w v a h
  have x := v.good s (b.map Prod.fst) (p.mono fun _ y => y.1)
  have y := v.good s (b.map Prod.snd) (p.mono fun _ y => y.2.1)
  have o := eligible v s (b.map Prod.snd) (rootBound l w.pos m₀) (p.mono fun _ y => y.2.2.1)
  have e₀ := (s.transfer a b).mpr (p.mono fun _ y => y.2.2.2)
  rw [h] at e₀
  unfold Relates
  rw [r]
  exact z.compare (j:=j) (j':=inc l j) (x:=(state Z g).1) (y:=(state Z g).2)
    w c (fun _ => rfl) t.2.1 y.1 e₀ o x.2 y.2

#print axioms Frame.trial
end
end SigmaPin
