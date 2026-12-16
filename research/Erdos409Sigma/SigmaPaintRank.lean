import SigmaPaintMonomials

/-! Identify rank with the range of the polynomial evaluation map. Failure of full rank supplies a vanishing polynomial. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset MvPolynomial
open scoped Classical
variable {H I : Type} [Fintype H] {d c D : ℕ}

def sample (x : I → H → ℕ) (d : ℕ) := (test x).domRestrict (restrictDegree H ℚ d)

def Zeros (x : I → H → ℕ) (p : MvPolynomial H ℚ) :=
  ∀ i, aeval (point (x i)) p = 0

lemma sample_rank (x : I → H → ℕ) (d : ℕ) :
    ((grid d x).map (Int.castRingHom ℚ)).rank =
      finrank ℚ (LinearMap.range (sample x d)) := by
  rw [Matrix.rank_eq_finrank_span_cols,sample,LinearMap.range_domRestrict,
    restrictDegree,restrictSupport_eq_span,Submodule.map_span]
  apply congrArg (fun s : Set (I → ℚ) => finrank ℚ (Submodule.span ℚ s))
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨_,⟨_,(powers H d t).property,rfl⟩,on_monomial x t⟩
  rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
  obtain ⟨t,ht⟩ := (powers H d).surjective ⟨s,hs⟩
  refine ⟨t,?_⟩
  rw [←on_monomial,ht]

lemma deficient (x : I → H → ℕ)
    (h : ((grid d x).map (Int.castRingHom ℚ)).rank < Fintype.card (Cube H d)) :
    ∃ p : MvPolynomial H ℚ, p ∈ restrictDegree H ℚ d ∧ p ≠ 0 ∧ Zeros x p := by
  rw [sample_rank,cube_card,←dimension] at h
  have w : LinearMap.ker (sample x d) ≠ ⊥ := by
    intro l
    exact h.ne (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp l))
  obtain ⟨p,hp,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w
  exact ⟨_,p.property,fun e => v (Subtype.ext e),
    fun i => congrFun (LinearMap.mem_ker.mp hp) i⟩

#print axioms sample_rank
#print axioms deficient
end
end SigmaPaint
