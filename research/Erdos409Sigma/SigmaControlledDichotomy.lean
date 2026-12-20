import SigmaControlledFaults

/-! Descend through repeated blocks until height control holds or arbitrarily many bad rows accumulate. -/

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

theorem Types.dichotomy (e : Types P) (n d : ℕ) :
    ∃ k : ℕ,n ≤ k ∧ ∀ t : ℤ, Good P n t k ∨ Faults P n d t k := by
  induction d with
  | zero =>
    refine ⟨n,le_rfl,fun t => .inr ⟨t,le_rfl,le_rfl,0,0,?_⟩⟩
    intro j a
    omega
  | succ d ih =>
    obtain ⟨m,j,l⟩ := ih
    obtain ⟨k,h⟩ := e.repeat (m+1)
    refine ⟨k+n,by omega,?_⟩
    intro t
    obtain ⟨u,p,a,b,c,G,f,r⟩ := h t
    rcases l u with w|w
    · exact .inl (w.up a (by omega))
    by_cases z : Clean P (Interval P u m) (Interval P u (p.toNat+m+1))
    · exact .inl ⟨u,p,m,a,b,j,by omega,z,G,f,fun i h => r i (by omega)⟩
    unfold Clean at z
    push Not at z
    obtain ⟨g,s,y,v,q⟩ := z
    exact .inr (w.up a (by omega) g y (sub P a (by omega) v) s q)

#print axioms Types.dichotomy
end
end SigmaControlled
