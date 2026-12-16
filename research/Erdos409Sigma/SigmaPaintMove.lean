import SigmaPaintEven

/-! When selected rows have small rank modulo two, contract their lattice. Every full minor changes by the same determinant and an explicit row factor. -/

namespace SigmaPaint
noncomputable section
open Matrix Module Finset
open scoped Classical
variable {I J T : Type} [Fintype J] [DecidableEq J]

def weight (S : Finset I) (i : I) : ℤ := if i∈S then 2 else 1

lemma weight_pos (S : Finset I) (i : I) : 0 < weight S i := by
  unfold weight
  split <;> decide

lemma price_total [Fintype I] (S : Finset I) :
    (∏ i,weight S i) = 2^S.card := by
  simp only [weight,Finset.prod_ite_mem,univ_inter,prod_const]

def modRank (R : Matrix I J ℤ) (S : Finset I) :=
  (colors (R.submatrix (fun i : S => i.val) id)).rank

lemma move (R : Matrix I J ℤ) (S : Finset I) :
    ∃ (P : Matrix I J ℤ) (k : ℕ), k ≤ modRank R S ∧
      ∀ f : J → I, (∏ j,weight S (f j))*(P.submatrix f id).det =
        2^k * (R.submatrix f id).det := by
  obtain ⟨B,k,e,z,t⟩ := contract (R.submatrix (fun i : S => i.val) id)
  have u (i : I) (j : J) : weight S i ∣ (R*B) i j := by
    by_cases h : i∈S
    · simpa only [weight,h,↓reduceIte,Matrix.mul_apply,submatrix_apply,id_eq]
        using t ⟨i,h⟩ j
    simp [weight,h]
  choose P l using u
  refine ⟨Matrix.of P,k,e,?_⟩
  intro f
  have w : Matrix.of (fun i j => weight S (f i)*P (f i) j) =
      R.submatrix f id * B := by
    ext i j
    simp only [Matrix.of_apply,←l,Matrix.mul_apply,submatrix_apply,id_eq]
  have g := congrArg Matrix.det w
  rw [Matrix.det_mul,z,mul_comm _ (2^k)] at g
  rw [←Matrix.det_mul_column (fun i => weight S (f i)) ((Matrix.of P).submatrix f id)]
  exact g

#print axioms weight_pos
#print axioms price_total
#print axioms move
end
end SigmaPaint
