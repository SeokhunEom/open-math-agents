import SigmaQuintBasis

/-! An observed input in the span forces both coordinates of the next state into the span. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaTables (Broad constants)
open SigmaSieve (Chain)
open SigmaRank (Cell)
open SigmaTri (Series val source field)
open SigmaGenericPair (variableAt)
open SigmaVojta (U)
variable {A Q : ℕ → ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaBox (locus Natural)
variable {T : Set (U u)} {j : Offset u N} {x₀ : U u}
variable {I : Type} {Z : I → U u}

lemma Basis.one (e : Basis l A Q T Z) : (1 : U u)∈span l Z := e.covers _ (.inl rfl)

lemma Basis.beginAt (e : Basis l A Q T Z) (h : Captures l A Q T) :
    here A (zero l)∈span l Z ∧ here Q (zero l)∈span l Z :=
  ⟨e.covers _ (.inr ⟨_,first h,.inl rfl⟩),e.covers _ (.inr ⟨_,first h,.inr rfl⟩)⟩

lemma Basis.inside (e : Basis l A Q T Z) (w : Window u N d A Q) (h : Captures l A Q T)
    (a : x₀∈span l Z) : x₀∈field l T :=
  SigmaBox.combination (fun i => row_locus w h (e.holds i)) a

lemma Basis.move (e : Basis l A Q T Z) (w : Window u N d A Q) (h : Captures l A Q T)
    (a : here A j∈span l Z) (q : here Q j∈span l Z)
    (b : ∀ k : ℕ,∀ᶠ i in u,(j.val i+1)^k ≤ N i) :
    val u (next A) j∈span l Z ∧ val u (next Q) j∈span l Z := by
  have y : node A Q j∈field l T := SigmaBox.state (e.inside w h q) (e.inside w h a)
  let t : Offset u N := ⟨fun i => j.val i+1,b⟩
  have v : node A Q t∈field l T := (h.step j y).2.2
  exact ⟨e.covers _ (.inr ⟨_,v,.inl rfl⟩),e.covers _ (.inr ⟨_,v,.inr rfl⟩)⟩

#print axioms Basis.one
#print axioms Basis.beginAt
#print axioms Basis.inside
#print axioms Basis.move
end
end SigmaQuint
