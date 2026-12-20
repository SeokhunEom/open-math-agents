import SigmaCoarseSelection

/-! A rational family contains independent rows or admits a common annihilator. -/

namespace SigmaMinor
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaCoarse
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}

theorem dual (S : Set (I → ℚ)) :
    (∃ M : Matrix I I ℚ,M.det≠0 ∧ ∀ i,M.row i∈S) ∨
      ∃ b : I → ℚ,b≠0 ∧ ∀ x∈S,form b x=0 := by
  by_cases t : Submodule.span ℚ S=⊤
  · left
    obtain ⟨W,q,d,m⟩ := exists_linearIndependent ℚ S
    let B := Basis.mk m (by rw [Subtype.range_coe,d,t])
    have : Finite W := Module.Finite.finite_basis B
    let _ : Fintype W := Fintype.ofFinite _
    have card : Fintype.card I=Fintype.card W :=
      (Module.finrank_pi ℚ).symm.trans (Module.finrank_eq_card_basis B)
    let g := Fintype.equivOfCardEq card
    let M : Matrix I I ℚ := Matrix.of (fun i => (g i).val)
    have j : LinearIndependent ℚ M.row := m.comp g g.injective
    have v := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_rows_iff_isUnit.mp j)
    exact ⟨M,v.ne_zero,fun i => q (g i).property⟩
  right
  obtain ⟨f,b,h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr t)
  let a i := f (Pi.single i 1)
  have u (x : I → ℚ) : form a x=f x := by
    have v : ∑ i,x i • (Pi.single i 1 : I → ℚ)=x := by
      ext
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [←v,map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  refine ⟨a,fun e => b ?_,fun x m => (u x).trans (h (Submodule.subset_span m))⟩
  apply LinearMap.ext
  intro x
  rw [←u,e]
  simp [form]

#print axioms dual
end
end SigmaMinor
