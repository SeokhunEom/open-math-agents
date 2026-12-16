import SigmaPaintLoss

/-! Discard at most half of a sufficiently spread finite family. On the remainder, a finite palette controls every polynomial of the prescribed degree. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}
variable [Fintype I] {T : Type} [Fintype T]

def Sparse (x : I → H → ℕ) (D k : ℕ) : Prop :=
  ∀ p : MvPolynomial H ℚ, p ∈ restrictDegree H ℚ D → p ≠ 0 →
    k * (univ.filter fun i => aeval (point (x i)) p = 0).card ≤ Fintype.card I

theorem compress [Nonempty I] (x : I → H → ℕ) (k : ℕ)
    (w : k*Fintype.card H*d ≤ c) (h : Sparse x (d+c) 2) :
    ∃ (J : Type) (_ : Fintype J) (g : J ↪ I) (V : J → Cube H (d+c) → F),
      Fintype.card I ≤ 2*Fintype.card J ∧ Cover (x ∘ g) d k V := by
  obtain ⟨T,g,b,p,hp,hn,z⟩ := pack x (d+c)
  have r := h p hp hn
  have a : Fintype.card {i // i ∉ Set.range g} ≤
      (univ.filter fun i => aeval (point (x i)) p = 0).card := by
    rw [Fintype.card_subtype]
    apply Finset.card_le_card
    intro i m
    exact mem_filter.mpr ⟨mem_univ _,z ⟨i,(mem_filter.mp m).2⟩⟩
  rw [Fintype.card_subtype_compl,←Fintype.card_congr (Equiv.ofInjective g g.injective)] at a
  have y : Fintype.card I ≤ 2*Fintype.card (T × Cube H (d+c)) := by omega
  have : Nonempty T := by
    have e := Fintype.card_pos (α := I)
    rw [Fintype.card_prod] at y
    apply Fintype.card_pos_iff.mp
    by_contra! u
    rw [Nat.eq_zero_of_le_zero u,zero_mul,mul_zero] at y
    omega
  have e : 0 < volume (Equiv.refl (T × Cube H (d+c))) (grid (d+c) (x ∘ g)) := by
    apply Int.natAbs_pos.mpr
    exact Finset.prod_ne_zero_iff.mpr fun t _ => b t
  obtain ⟨V,l⟩ := hull (x ∘ g) (Equiv.refl _) e k (loss _ _ _ _ w)
  exact ⟨_,inferInstance,g,V,y,l⟩

#print axioms compress
end
end SigmaPaint
