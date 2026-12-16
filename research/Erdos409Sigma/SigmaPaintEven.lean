import SigmaPaintColumns

/-! A rank r family modulo two can be made even by an integral change of determinant two to the power r. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]

def expand (B : Finset J) (c : J → J → F) :=
  (1-cross B c) * diagonal (fun i => if i∈B then (2:ℤ) else 1)

lemma price (B : Finset J) (c : J → J → F) : (expand B c).det = 2^B.card := by
  rw [expand,det_mul,shear,one_mul,det_diagonal,prod_ite_mem,Finset.univ_inter,prod_const]

lemma even (R : Matrix I J ℤ) (B : Finset J) (c : J → J → F)
    (e : ∀ j i,(∑ k∈B,c j k * colors R i k)=colors R i j)
    (i : I) (j : J) : 2 ∣ (R * expand B c) i j := by
  rw [expand,←Matrix.mul_assoc,Matrix.mul_diagonal]
  by_cases t : j∈B
  · simp [t]
  simp only [t,↓reduceIte,mul_one]
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,Matrix.mul_apply]
  have k : (∑ x, R i x * cross B c x j) = ∑ x∈B, R i x * ((c j x).val:ℤ) := by
    simp only [cross,Matrix.of_apply,t,not_false_eq_true,and_true,mul_ite,mul_zero,
      Finset.sum_ite_mem,Finset.univ_inter]
  rw [k]
  have y : ((R i j - ∑ x∈B,R i x*((c j x).val:ℤ):ℤ):F) = 0 := by
    rw [Int.cast_sub,Int.cast_sum,sub_eq_zero]
    have s : (R i j:F)=colors R i j := rfl
    rw [s,←e j i]
    refine sum_congr rfl ?_
    intro x _
    rw [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,mul_comm]
    rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp y

lemma contract [Finite I] (R : Matrix I J ℤ) :
    ∃ B : Matrix J J ℤ, ∃ k : ℕ, k ≤ (colors R).rank ∧ B.det=2^k ∧
      ∀ i j, 2 ∣ (R*B) i j := by
  obtain ⟨S,h,w⟩ := basis (colors R)
  choose c t using w
  exact ⟨expand S c,_,h,price S c,even R S c t⟩

#print axioms price
#print axioms even
#print axioms contract
end
end SigmaPaint
