import SigmaExtendedTypes

/-! Either a long constant stretch exists or enough blocks start with nonconstant scales. -/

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

lemma Types.prepared (h : Types P) (m : ℕ) :
    ∃ n : ℕ,∀ t : ℤ,∃ u p : ℤ,t ≤ u ∧ 2 ≤ p ∧ u+p+m ≤ t+n ∧
      ∃ G : SigmaCorrespondence.Graph L,G.Fixes F ∧ Ready G P u (u+p) ∧ ∀ i : ℕ,i < m → Match G P (u+i) (u+p+i) := by
  obtain ⟨C,inst,tag,k⟩ := h m
  let := Fintype.ofFinite C
  let b := Fintype.card C
  obtain ⟨a₀,r⟩ := h.repeat m
  let D := a₀+2
  refine ⟨D*b+a₀+m,?_⟩
  intro t
  let lo (i : ℕ) : ℤ := t+↑(D*i)
  have mono {i j : ℕ} (p : i≤j) : lo i ≤ lo j := by
    unfold lo
    gcongr
  have high (i : Fin (b+1)) : lo i.val ≤ t+↑(D*b) := mono (by omega)
  have low (i : Fin (b+1)) : t ≤ lo i.val := by unfold lo;omega
  by_cases v : ∃ i : Fin (b+1),∀ j,lo i.val ≤ j → j < lo i.val+a₀ → P.S j∈F
  · obtain ⟨i,h⟩ := v
    obtain ⟨u,p,l,d,e,G,f,g⟩ := r (lo i.val)
    refine ⟨u,p,(low i).trans l,d,by have := high i;omega,G,f,Or.inr (Or.inr ?_),g⟩
    exact fun j s w => h j (l.trans s) (by omega)
  push Not at v
  choose s l r₁ q₁ using v
  obtain ⟨x,y,a,w⟩ := Fintype.exists_ne_map_eq_of_card_lt (tag ∘ s)
    (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
  obtain ⟨i,j,d,q⟩ : ∃ i j,i < j ∧ tag (s i)=tag (s j) := by
    rcases lt_or_gt_of_ne a with l|l
    · exact ⟨x,y,l,w⟩
    exact ⟨y,x,l,w.symm⟩
  have gap : lo i.val+a₀+2 ≤ lo j.val := by
    have A := mono (i:=i.val+1) (j:=j.val) d
    unfold lo at A ⊢
    rw [Nat.mul_succ,Nat.cast_add] at A
    unfold D at A ⊢
    omega
  obtain ⟨G,f,w⟩ := k _ _ q
  refine ⟨s i,s j-s i,(low i).trans (l i),by have := l j;have := r₁ i;omega,
    by have := high j;have := r₁ j;omega,G,f,Or.inr (Or.inl (q₁ i)),?_⟩
  rw [show s i+(s j-s i)=s j by omega]
  exact w

#print axioms Types.prepared
end
end SigmaExtended
