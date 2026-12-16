import SigmaHashIntervals

/-! Iterate the single-prime selection over disjoint power intervals, combining the equations by the Chinese remainder theorem. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

def Selection (x : I → H → ℕ) (h : H) (B r d k : ℕ) : Prop :=
  ∃ (Q : ℕ) (J : Type) (_ : Fintype J) (g : J ↪ I),
    Range B r Q ∧ Fintype.card I ≤ 8^r*Q*Fintype.card J ∧
    Sparse (x ∘ g) d k ∧ (Q = 1 ∨ Eqn Q h (x ∘ g))

lemma empty (x : I → H → ℕ) (h : H) (B d k : ℕ) (s : Sparse x d k) :
    Selection x h B 0 d k :=
  ⟨1,I,inferInstance,Function.Embedding.refl I,unit_range _,by simp,s,Or.inl rfl⟩

lemma append {J : Type} [Fintype J] (x : I → H → ℕ) (h : H) {Q r d : ℕ}
    (b : 1 < B) (g : J ↪ I) (q : Range B r Q)
    (t : Fintype.card I ≤ 8^r*Q*Fintype.card J)
    (v : Q = 1 ∨ Eqn Q h (x ∘ g)) (w : Cut (x ∘ g) h B (r+1) d k) :
    Selection x h B (r+1) d k := by
  obtain ⟨p,L,l,f,u,a,s,y⟩ := w
  obtain ⟨c,z⟩ := extend b q u
  refine ⟨Q*p,L,l,f.trans g,z,t.trans ?_,s,Or.inr ?_⟩
  · refine (Nat.mul_le_mul_left _ a).trans ?_
    exact le_of_eq (by ring)
  rcases v with e|v
  · rw [e,one_mul]
    exact y
  obtain ⟨j,o,m,n,i,r⟩ := v
  exact merge ⟨j,o,m,n,i,fun t => r (f t)⟩ y c

theorem iterate (h : H) (dim : 2 ≤ Fintype.card H)
    (E r d k : ℕ) (hk : 0 < k) :
    ∃ D L, ∀ᶠ n : ℕ in atTop, ∀ {I : Type} [Fintype I] (x : I → H → ℕ),
      Function.Injective x → (∀ i j,x i j ≤ (base n)^E) →
      (base n)^need r ≤ Fintype.card I → Sparse x D L → Selection x h (base n) r d k := by
  induction r generalizing d k with
  | zero =>
    exact ⟨d,k,Eventually.of_forall (fun _ _ _ x _ _ _ s => empty x h _ d k s)⟩
  | succ r ih =>
    obtain ⟨D,L,a⟩ := once h dim E (r+1) d k (Nat.succ_pos _) hk
    obtain ⟨D',L',u⟩ := ih D (L+1) (Nat.succ_pos _)
    refine ⟨D',L',?_⟩
    filter_upwards [base_large 8,a,u] with n b w v
    intro I inst x xi m c s
    have z : (base n)^need r ≤ Fintype.card I :=
      (Nat.pow_le_pow_right (by omega : 0 < base n)
        (by unfold need; rw [width]; omega)).trans c
    obtain ⟨Q,J,l,g,q,t,y,e⟩ := v x xi m z s
    have t0 : Sparse (x ∘ g) D L :=
      fun q hq hn => (Nat.mul_le_mul_right _ (Nat.le_succ L)).trans (y q hq hn)
    have t1 := w (x ∘ g) (xi.comp g.injective) (fun i => m (g i)) (remainder b q c t) t0
    exact append x h (by omega) g q t e t1

#print axioms empty
#print axioms append
#print axioms iterate
end
end SigmaSieveHash
