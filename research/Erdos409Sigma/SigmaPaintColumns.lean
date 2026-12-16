import Mathlib

/-! Project integer rows onto their residue classes modulo two. A column basis expresses every remaining coordinate. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]

abbrev F := ZMod 2

def colors (R : Matrix I J ℤ) : Matrix I J F := R.map (Int.castRingHom F)

lemma basis [Finite I] (A : Matrix I J F) :
    ∃ B : Finset J,B.card ≤ A.rank ∧
    ∀ j,∃ c : J → F, ∀ i, (∑ k ∈ B, c k * A i k) = A i j := by
  let S := Set.range A.col
  obtain ⟨v,h,e,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F S
  choose w hw using h
  let B := univ.image w
  have z : A.col '' (B : Set J) = Set.range v := by
    ext x
    constructor
    · rintro ⟨j,t,rfl⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp t
      exact ⟨i,(hw i).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,mem_image.mpr ⟨i,mem_univ _,rfl⟩,hw i⟩
  refine ⟨B,?_,?_⟩
  · rw [rank_eq_finrank_span_cols]
    exact card_image_le.trans (by simp [S])
  intro j
  have h : A.col j ∈ Submodule.span F (A.col '' (B : Set J)) := by
    rw [z,e]
    exact Submodule.subset_span ⟨j,rfl⟩
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at h
  obtain ⟨c,u⟩ := h
  refine ⟨c,fun i => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply] using congrFun u i

def gate (B : Finset J) : Matrix J J ℤ :=
  diagonal (fun i => if i ∈ B then 1 else 0)

def cross (B : Finset J) (c : J → J → F) : Matrix J J ℤ :=
  Matrix.of fun i j => if i ∈ B ∧ j ∉ B then ((c j i).val : ℤ) else 0

lemma shear (B : Finset J) (c : J → J → F) : (1-cross B c).det = 1 := by
  have l : gate B * cross B c = cross B c := by
    ext i j
    by_cases t : i ∈ B <;> simp [gate,cross,t]
  have r : cross B c * gate B = 0 := by
    ext i j
    by_cases t : j ∈ B <;> simp [gate,cross,t]
  rw [←l,det_one_sub_mul_comm,r,sub_zero,det_one]

#print axioms basis
#print axioms shear
end
end SigmaPaint
