import SigmaPinRank

/-! Find a finite basis among the observations and a fixed width testing all small linear dependencies. -/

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

structure Frame (l : Tendsto N u atTop) (A Q : ℕ → ℕ → ℕ) (T : Set (U u)) (k : ℕ)
    (Z : I → U u) : Prop where
  captured : Captures l A Q T
  stable : Robust l (field l T : Set (U u)) k
  basis : SigmaQuint.Basis l A Q T Z
  free : LinearIndependent (Tables l) Z

theorem frame (l : Tendsto N u atTop) (w : Window u N d A Q) :
    ∃ (T : Set (U u)) (k : ℕ) (I : Type) (_ : Fintype I) (Z : I → U u),
      Frame l A Q T k Z := by
  have s := w.series l
  obtain ⟨T,h⟩ := s.closed l
  obtain ⟨k,e⟩ := robust l h.finite (SigmaBox.generators s h)
  obtain ⟨I,i,Z,f⟩ := SigmaQuint.basis w h (preserve e)
  exact ⟨T,k,I,i,Z,h,e,f,list_free w h f⟩

lemma Frame.low (f : Frame l A Q T k Z) (w : Window u N d A Q) :
    ∀ t,Low u (box N) (Z t) := fun t => (inside w f.captured f.basis t).2

lemma Frame.inside (f : Frame l A Q T k Z) (w : Window u N d A Q)
    (v : x∈SigmaQuint.span l Z) : x∈field l T :=
  f.basis.inside w f.captured v

#print axioms frame
#print axioms Frame.low
#print axioms Frame.inside
end
end SigmaPin
