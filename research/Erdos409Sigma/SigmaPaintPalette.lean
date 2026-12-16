import SigmaPaintTransfer

/-! The finite palette respects every rational rank and gives a uniform bound on the size of each flat. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]
variable [Fintype I] [Fintype T]

def old (R : Matrix I J ℤ) : I → J → ℚ :=
  (R.map (Int.castRingHom ℚ)).row

omit [Fintype I] in
lemma lift (P R : Matrix I J ℤ) (e : Same R P) (f : J → I)
    (h : LinearIndependent F ((colors P).row ∘ f)) :
    LinearIndependent ℚ (old R ∘ f) := by
  let A := P.submatrix f id
  have a : LinearIndependent F ((Int.castRingHom F).mapMatrix A).row := h
  have x := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp a)
  rw [←RingHom.map_det] at x
  have y : A.det ≠ 0 := fun t => x.ne_zero (by rw [t,map_zero])
  have z : (R.submatrix f id).det ≠ 0 := mt (e f).mp y
  change LinearIndependent ℚ ((Int.castRingHom ℚ).mapMatrix (R.submatrix f id)).row
  apply Matrix.linearIndependent_rows_of_det_ne_zero (A := (Int.castRingHom ℚ).mapMatrix (R.submatrix f id))
  rw [←RingHom.map_det]
  exact Int.cast_ne_zero.mpr z

omit [DecidableEq J] in
lemma modRank_eq (P : Matrix I J ℤ) (S : Finset I) :
    modRank P S = finrank F (Submodule.span F ((colors P).row '' (S : Set I))) := by
  rw [modRank,Matrix.rank_eq_finrank_span_row]
  apply congrArg (fun s : Set (J → F) => finrank F (Submodule.span F s))
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,i.property,rfl⟩
  rintro ⟨i,t,rfl⟩
  exact ⟨⟨i,t⟩,rfl⟩

theorem palette [Nonempty T] (g : T × J ≃ I) (R : Matrix I J ℤ)
    (h : 0 < volume g R) :
    ∃ V : I → J → F, ∀ S : Finset I,
      S.card ≤ Fintype.card T * finrank F (Submodule.span F (V '' (S : Set I))) ∧
      finrank F (Submodule.span F (V '' (S : Set I))) ≤
        finrank ℚ (Submodule.span ℚ (old R '' (S : Set I))) := by
  obtain ⟨P,e,b⟩ := balance g R h
  let V := (colors P).row
  have hc : ⊤ ≤ Submodule.span F (Set.range V) := by
    have y := b univ
    rw [card_univ,← Fintype.card_congr g,Fintype.card_prod,modRank_eq,
      coe_univ,Set.image_univ] at y
    apply le_of_eq
    symm
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    apply le_antisymm
    · simpa only [Module.finrank_pi] using (Submodule.span F (Set.range V)).finrank_le
    exact Nat.le_of_mul_le_mul_left y Fintype.card_pos
  refine ⟨V,fun S => ⟨?_,transfer V _ hc (lift _ _ e) _⟩⟩
  simpa only [modRank_eq] using b S

#print axioms lift
#print axioms modRank_eq
#print axioms palette
end
end SigmaPaint
