import SigmaCofactorPool

/-! Three marks in a five-transition chain with four small cofactors force a common sparse pair. -/

namespace SigmaCofactor
noncomputable section
open scoped Classical
open Filter Finset Polynomial
open SigmaTurning (Frame Run Record Scale total Cubic)
open SigmaRigidPaths (Matches Rigid Seen charts Nonlinear OnAny Three)
open SigmaAtlas (Bidegree Residues)
open SigmaSieve (Chain)
variable {N B i j k n : ℕ} {Z : ℕ → Frame} {q a : ℕ → ℕ}
variable {P : ℚ[X]} {L : Finset (ℕ → Frame)} {D : Finset (Polynomial (ℤ[X]))}

set_option exponentiation.threshold 1024 in
lemma marked_cover (n : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀ D : Finset (Polynomial (ℤ[X])),D.card^384≤N → (∀ P∈D,Bidegree n P) →
      ∃ E : Finset (ℕ × ℕ),E.card^96≤N^95 ∧
        ∀ a q,Chain N 5 a q → (∀ i≤3,a i^3≤N^5) →
          (∀ i≤2,OnAny D (q i) (a i)) → ∃ i≤3,(q i,a i)∈E := by
  filter_upwards [SigmaRigidPaths.family 3 32 n (by decide) (by decide),
    SigmaTurning.scales 1,eventually_ge_atTop (4^96)] with N f h b
  obtain ⟨B,_,s⟩ := h
  intro D l d
  obtain ⟨_,J,L,_,p,m,_,t⟩ := f D l d
  have r := pool_bound s m b
  have y : J.card^96 ≤ N^94 := by
    have a := Nat.pow_le_pow_left p 2
    rw [←pow_mul,←pow_mul] at a
    exact a
  refine ⟨J∪pool B L,?_,?_⟩
  · have z : (max J.card (pool B L).card)^96≤N^94 := by
      rcases le_total J.card (pool B L).card with w|w
      · rwa [max_eq_right w]
      rwa [max_eq_left w]
    have c : (J∪pool B L).card≤2*max J.card (pool B L).card :=
      (card_union_le _ _).trans (by omega)
    apply (Nat.pow_le_pow_left c 96).trans
    rw [mul_pow]
    simpa only [←pow_succ'] using Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by decide : 2≤4) _).trans b) z
  intro a q v w g
  have e : Run N 5 q a := by
    refine ⟨?_,v.2⟩
    intro i hi
    obtain ⟨a,q,_,_,_,y,x,e⟩ := v.1 i hi
    exact ⟨q,a,x,y,e⟩
  have y : Residues q := ⟨(v.1 1 (by decide)).2.2.2.2.1,(v.1 2 (by decide)).2.2.2.2.1⟩
  obtain ⟨i,u,hit|path⟩ := t q a e y g
  · exact ⟨i,by omega,mem_union_left _ hit⟩
  obtain ⟨j,x,o⟩ := pool_mem s path (fun j _ => w (i+j) (by omega))
  exact ⟨i+j,by omega,mem_union_right _ o⟩

#print axioms marked_cover
end
end SigmaCofactor
