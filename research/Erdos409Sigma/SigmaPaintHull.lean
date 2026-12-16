import SigmaPaintPack

/-! A bounded degree hypersurface is covered by whole color classes with a uniform size bound. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}
variable [Fintype I] {T : Type} [Fintype T]

def Cover (x : I → H → ℕ) (d k : ℕ) (V : I → T) : Prop :=
  ∀ p : MvPolynomial H ℚ, p ∈ restrictDegree H ℚ d → p ≠ 0 →
    ∃ A : Set T, (∀ i, aeval (point (x i)) p = 0 → V i ∈ A) ∧
      k * (univ.filter fun i => V i ∈ A).card ≤ Fintype.card I

set_option maxHeartbeats 480000 in
lemma hull [Nonempty T] (x : I → H → ℕ) (g : T × Cube H (d+c) ≃ I)
    (h : 0 < volume g (grid (d+c) x)) (k : ℕ)
    (w : k * ((d+c+1)^Fintype.card H - (c+1)^Fintype.card H) ≤
      (d+c+1)^Fintype.card H) :
    ∃ V : I → Cube H (d+c) → F, Cover x d k V := by
  obtain ⟨V,u⟩ := palette g _ h
  refine ⟨V,fun p hp hn => ?_⟩
  let S := univ.filter (fun i => aeval (point (x i)) p = 0)
  let A : Set (Cube H (d+c) → F) := V '' (S : Set I)
  let B := univ.filter (fun i => V i ∈ A)
  have b : V '' (B : Set I) ⊆ V '' (S : Set I) := by
    rintro _ ⟨i,t,rfl⟩
    exact (mem_filter.mp t).2
  have y := defect (fun i : S => x i) p hp hn (fun i => (mem_filter.mp i.property).2) c
  rw [Matrix.rank_eq_finrank_span_row] at y
  have a : Set.range ((grid (d+c) (fun i : S => x i)).map (Int.castRingHom ℚ)).row =
      old (grid (d+c) x) '' (S : Set I) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,i.property,rfl⟩
    rintro ⟨i,t,rfl⟩
    exact ⟨⟨_,t⟩,rfl⟩
  rw [a] at y
  have l := (Submodule.finrank_mono (Submodule.span_mono (R := F) b)).trans (u S).2
  have m := (u B).1.trans (Nat.mul_le_mul_left _ (l.trans (Nat.le_sub_of_add_le y)))
  refine ⟨A,fun i hi => ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩,?_⟩
  rw [←Fintype.card_congr g,Fintype.card_prod,cube_card]
  refine (Nat.mul_le_mul_left k m).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ w

#print axioms hull
end
end SigmaPaint
