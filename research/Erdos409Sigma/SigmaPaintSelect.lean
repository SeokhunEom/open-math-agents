import SigmaPaintDefect

/-! Either one polynomial vanishes on the whole family or a subset of the points is an interpolation basis. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

def Thin (x : I → H → ℕ) (D : ℕ) : Prop :=
  ∃ p : MvPolynomial H ℚ, p ∈ restrictDegree H ℚ D ∧ p ≠ 0 ∧ Zeros x p

lemma select [Finite I] (x : I → H → ℕ) (D : ℕ) :
    Thin x D ∨ ∃ f : Cube H D ↪ I, ((grid D x).submatrix f id).det ≠ 0 := by
  by_cases h : ((grid D x).map (Int.castRingHom ℚ)).rank < Fintype.card (Cube H D)
  · exact Or.inl (deficient x h)
  right
  let V := old (grid D x)
  let A := Set.range V
  have t : finrank ℚ (Submodule.span ℚ A) = Fintype.card (Cube H D) := by
    rw [←show Set.range V = A from rfl]
    exact (Matrix.rank_eq_finrank_span_row _).symm.trans
      (le_antisymm (Matrix.rank_le_card_width _) (le_of_not_gt h))
  obtain ⟨v,hv,_,u⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ A
  choose f hf using hv
  let e := Fintype.equivFinOfCardEq t.symm
  have l : V ∘ f ∘ e = v ∘ e := funext fun j => hf (e j)
  have a : LinearIndependent ℚ (V ∘ f ∘ e) := l.symm ▸ u.comp e e.injective
  have b : Function.Injective (f ∘ e) := Function.Injective.of_comp a.injective
  refine ⟨⟨f ∘ e,b⟩,?_⟩
  let R := (grid D x).submatrix (f ∘ e) id
  have z : LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix R).row := a
  have k := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp z)
  rw [←RingHom.map_det] at k
  exact fun w => k.ne_zero (by change R.det = 0 at w; rw [w,map_zero])

#print axioms select
end
end SigmaPaint
