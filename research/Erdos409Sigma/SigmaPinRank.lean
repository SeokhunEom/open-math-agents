import SigmaPinPair
import SigmaShortRankStable

/-! Promote independence over the constant field to independence for every sufficiently short list. -/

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

lemma robust (l : Tendsto N u atTop) (fin : T.Finite) (h : ∀ x∈T,Natural u N x) :
    ∃ k,Robust l (field l T : Set (U u)) k := by
  obtain ⟨z,p,_⟩ := SigmaBox.enumerate fin h
  apply SigmaShortRank.robust (z:=variableAt u ∘ z)
  intro x g
  rw [p]
  exact g

lemma preserve (e : Robust l (field l T : Set (U u)) k) :
    Preserves l (locus l T) k := by
  intro I J c X f m g
  rw [linearIndependent_iff_finset_linearIndependent] at g ⊢
  intro s
  exact e.preserve (fun i => (f i.val).1) m
    (promote l (fun i => (f i.val).2.bounded l) (g s))

lemma list_free (w : Window u N d A Q) (h : Captures l A Q T)
    (f : SigmaQuint.Basis l A Q T Z) : LinearIndependent (Tables l) Z :=
  promote l (fun i => (SigmaQuint.row_locus w h (f.holds i)).2.bounded l) f.free

#print axioms robust
#print axioms preserve
#print axioms list_free
end
end SigmaPin
