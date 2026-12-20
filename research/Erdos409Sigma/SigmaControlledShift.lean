import SigmaControlledAfter

/-! Minimal rank and the triangular obstruction force an exact shift across the origin. -/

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

def Shift (G : SigmaCorrespondence.Graph L) (P : Route F) (p : ℕ) :=
  0 < p ∧ G.Fixes F ∧ ∀ i : ℤ,-(p : ℤ) ≤ i → Match G P i (i+p)

theorem shift (a : ∃ d,Frequent P d) (b : Types P) :
    ∃ (G : SigmaCorrespondence.Graph L) (p : ℕ),Shift G P p ∧ ∃ W : Submodule F L,
      FiniteDimensional F W ∧ ∀ i : ℤ,0 ≤ i → Inside P W i := by
  obtain ⟨n,h,r⟩ := Flat.exists a
  obtain ⟨k,y⟩ := Flat.clean b n
  obtain ⟨t,W,inst,e,d⟩ := r k
  obtain ⟨u,p,m,i,l,j,o,z,G,f,g⟩ := y t W d
  have I (v : ℤ) (a : u ≤ v) (b : v < u+p+m+1) : Inside P W v := by
    have q := hull_mem (P:=P) (i.trans a) (b.trans_le o)
    exact ⟨d.1 q.1,d.1 q.2⟩
  have s : Stable G P W := by
    apply stable f (d.2 u i (by omega))
    intro v a b
    have q := g (v-u).toNat (by omega)
    rw [show u+((v-u).toNat : ℤ)=v by omega] at q
    exact ⟨_,q,I _ (by omega) (by omega)⟩
  have c : Known G P W u p (m+1) := by
    constructor
    · intro v a b
      have q := g v.toNat (by omega)
      rwa [Int.toNat_of_nonneg a] at q
    exact fun v a b => I _ (by omega) (by omega)
  refine ⟨G,p.toNat,⟨by omega,f,?_⟩,W,inst,fun v a => (c.after l z f s v (by omega)).2⟩
  intro v q
  rw [show (p.toNat : ℤ)=p by omega]
  exact (c.after l z f s v (by omega)).1

#print axioms shift
end
end SigmaControlled
