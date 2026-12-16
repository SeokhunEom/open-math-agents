import SigmaPlaneDetWeight

/-! A common rational relation for a possibly infinite packet with vanishing square determinants. -/

namespace SigmaPlaneDet
noncomputable section
open Filter Finset Matrix MvPolynomial
open scoped Classical
open SigmaLinear (Param)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k p t d : ℕ}

omit [DecidableEq ι] in
lemma rows {α : Type} [Nonempty α] (M : α → ι → ℚ) :
    ∃ f : ι → α, ∀ a : α, ∃ c : ι → ℚ, ∀ j, ∑ i,c i*M (f i) j=M a j := by
  obtain ⟨κ,g,_,h,lin⟩ := exists_linearIndependent' ℚ M
  let _ : Finite κ := lin.finite
  let _ := Fintype.ofFinite κ
  have b : Fintype.card κ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
  let f := Function.extend u g (fun _ => Classical.arbitrary α)
  refine ⟨f,fun a => ?_⟩
  have e : M a∈Submodule.span ℚ (Set.range (M ∘ f)) := by
    have inc : Set.range (M ∘ g)⊆Set.range (M ∘ f) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,by simp [f,u.injective.extend_apply]⟩
    apply Submodule.span_mono inc
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp e
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun k j⟩

lemma kernel {α : Type} [Nonempty α] (W : α → ι → ℤ)
    (h : ∀ e : ι → α,(Matrix.of fun i j => W (e i) j).det=0) :
    ∃ v : ι → ℚ,v≠0 ∧ ∀ k,∑ j,v j*(W k j:ℚ)=0 := by
  let M := fun k j => (W k j:ℚ)
  obtain ⟨e,w⟩ := rows M
  let A : Matrix ι ι ℚ := Matrix.of fun i j => M (e i) j
  have t : A.det=0 := by
    have s : (Int.castRingHom ℚ).mapMatrix (Matrix.of fun i j => W (e i) j) = A := by
      ext i j
      simp [A,M]
    rw [←s,←RingHom.map_det,h e,map_zero]
  obtain ⟨v,f,r⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr t
  refine ⟨v,f,fun k => ?_⟩
  obtain ⟨c,l⟩ := w k
  change ∑ j,v j*M k j=0
  simp_rw [mul_comm (v _) (M k _),←l,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [←Finset.mul_sum]
  exact mul_eq_zero_of_right _ (show ∑ j,A i j*v j=0 from congrFun r i)

#print axioms rows
#print axioms kernel
end
end SigmaPlaneDet
