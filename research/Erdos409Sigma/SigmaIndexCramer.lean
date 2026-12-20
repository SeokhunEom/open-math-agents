import SigmaPadUniversal

/-! A row replacement formula keeps track of cleared denominators. -/

namespace SigmaIndex
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}


def vec (v : I → ℤ) : I → ℚ := fun i => v i

lemma pairing (H : Matrix I I ℤ) (e : I → ℚ) (u : I → ℤ) :
    form e (vec (Hᵀ *ᵥ u))=∑ i,(u i:ℚ)*form e ((mat H).row i) := by
  simp only [form,mat,vec,mulVec,dotProduct,transpose_apply,Int.cast_sum,Int.cast_mul,
    mul_sum,Matrix.row,Matrix.map_apply,RingHom.mapMatrix_apply,Int.coe_castRingHom]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma identity (H : Matrix I I ℤ) (e : I → ℚ) (v : I → ℤ) :
    (H.det:ℚ)*form e (vec v)=∑ i,((H.updateRow i v).det:ℚ)*form e ((mat H).row i) := by
  have a := pairing H e (Hᵀ.cramer v)
  rw [mulVec_cramer,det_transpose] at a
  simp only [cramer_apply,updateCol_transpose,det_transpose] at a
  rw [←a]
  simp only [form,vec,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms pairing
#print axioms identity
end
end SigmaIndex
