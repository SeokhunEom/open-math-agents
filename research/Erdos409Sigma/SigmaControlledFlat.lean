import SigmaControlledMinimum
import SigmaControlledDichotomy
import SigmaControlledEnumerate

/-! Use minimal rank and the triangular obstruction to extract a clean pair. -/

namespace SigmaControlled
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : SigmaCorrespondence.Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}
open SigmaCorrespondence (Axes phi flow compare_flow Separates Step generated Compatible implicit_value)
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {s s' : L}
variable {P : Route F} {u v p h : ℤ} {W : Submodule F L}

def Flat (P : Route F) (W : Submodule F L) (n : ℕ) (t : ℤ) (k : ℕ) :=
  hull P t k ≤ W ∧ ∀ u : ℤ,t ≤ u → u+n ≤ t+k → hull P u n = W

lemma Flat.exists (a : ∃ d,Frequent P d) :
    ∃ n : ℕ,2 ≤ n ∧ ∀ k : ℕ,∃ (t : ℤ) (W : Submodule F L),
      FiniteDimensional F W ∧ t+k ≤ 0 ∧ Flat P W n t k := by
  obtain ⟨d,n,w,h,z⟩ := minimum a
  refine ⟨n,h,?_⟩
  intro k
  obtain ⟨t,j,W,inst,r,e⟩ := w k
  refine ⟨t,W,inst,j,e,?_⟩
  intro u a b
  exact Submodule.eq_of_le_of_finrank_le ((nested P a b).trans e) (r.trans (z u (b.trans j)))

lemma Flat.clean (b : Types P) (n : ℕ) :
    ∃ k : ℕ,∀ (t : ℤ) (W : Submodule F L), Flat P W n t k → Good P n t k := by
  obtain ⟨d,_,h⟩ := P.limit (Fin n × Bool)
  obtain ⟨k,_,r⟩ := b.dichotomy n d
  refine ⟨k,?_⟩
  intro t W a
  rcases r t with g|g
  · exact g
  obtain ⟨u,l,w,f,v,c⟩ := g
  exfalso
  apply h (fun i => f i.val) (list P u n) (fun i => v i.val)
  · intro i
    rw [range,← hull,a.2 u l w]
    exact a.1 (Submodule.subset_span (c i.val i.isLt).1)
  · exact fun j i => (c i.val i.isLt).2.1 _ (samples P u n j)
  · exact fun j i l => (c j.val j.isLt).2.2.1 i.val l
  exact fun j => (c j.val j.isLt).2.2.2

#print axioms Flat.exists
#print axioms Flat.clean
end
end SigmaControlled
