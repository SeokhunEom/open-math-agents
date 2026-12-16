import SigmaExtendedSeed
import SigmaExtendedMinimum
import SigmaExtendedPrepared

/-! The lift of one matching preserves every subsequent pair. -/

namespace SigmaExtended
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

theorem shift [CharZero L] (a : ∃ d,Frequent P d) (b : Types P) :
    ∃ (G : SigmaCorrespondence.Graph L) (p : ℕ),Shift G P p ∧ ∃ W : Submodule F L,
      FiniteDimensional F W ∧ ∀ i : ℤ,0 ≤ i → Inside P W i := by
  obtain ⟨d,m,w,h,z⟩ := minimum a
  obtain ⟨n,y⟩ := b.prepared m
  obtain ⟨t,j,W,inst,r,e⟩ := w n
  obtain ⟨u,p,i,l,k,G,f,ready,g⟩ := y t
  have E : hull P u m = W :=
    Submodule.eq_of_le_of_finrank_le ((nested P i (by omega)).trans e)
      (r.trans (z u (by omega)))
  have I (v : ℤ) (a : u ≤ v) (b : v < u+p+m) : Inside P W v := by
    have q := hull_mem (P:=P) (i.trans a) (b.trans_le k)
    exact ⟨e q.1,e q.2⟩
  have s : Stable G P W := by
    apply stable f E
    intro v a b
    have q := g (v-u).toNat (by omega)
    rw [show u+((v-u).toNat : ℤ)=v by omega] at q
    exact ⟨_,q,I _ (by omega) (by omega)⟩
  have c : Seed G P W u p :=
    ⟨by simpa using g 0 (by omega),by simpa using g 1 (by omega),
      (fun v a b => I v a (by omega)),ready⟩
  refine ⟨G,p.toNat,⟨by omega,f,?_⟩,W,inst,fun v a => (c.after s f l v (by omega)).2⟩
  intro v q
  rw [show (p.toNat : ℤ)=p by omega]
  exact (c.after s f l v (by omega)).1

#print axioms shift
end
end SigmaExtended
