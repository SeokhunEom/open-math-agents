import SigmaAffinePositive

/-! Adjacent nonconstant rational charts have the same degree. -/

namespace SigmaAffineLift
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}
variable {f g : Fin 4 → ℤ}
variable {e h : Change}
open Change
set_option exponentiation.threshold 5000
variable {t w : ℚ}
variable {A B : ℚ[X]} {l' : ℚ}

lemma shifted_degree (p : 0 < A.natDegree) :
    ((A+1)*(X^2+X+1)-1).natDegree=A.natDegree+2 := by
  have i : (A+1).natDegree=A.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by simpa using p)
  have j : (X^2+X+1 : ℚ[X]).natDegree=2 := by compute_degree!
  have l : ((A+1)*(X^2+X+1)).natDegree=A.natDegree+2 := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt (i.symm ▸ p))
      (ne_zero_of_natDegree_gt (show 0 < (X^2+X+1 : ℚ[X]).natDegree by omega)),i,j]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one,l];omega),l]

lemma Matches.degree (m : Matches A B q r l') (u : l' ≠ 0)
    (p : 0 < A.natDegree) (s : 0 < B.natDegree) : B.natDegree=A.natDegree := by
  let Y' : ℚ[X] := C l'*(X-C (q:ℚ))+C (r:ℚ)
  have i : Y'.natDegree=1 := by
    have h : (C l'*(X-C (q:ℚ))).natDegree=1 := by
      rw [natDegree_C_mul u,natDegree_X_sub_C]
    exact (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C,h];decide)).trans h
  have f : (A+1)*(X^2+X+1)-1=B.comp Y'*Y'^2 := by
    apply Polynomial.funext
    intro t
    simp only [Y',eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_X,eval_one,eval_comp]
    exact m t
  have h := shifted_degree p
  have j : (B.comp Y').natDegree=B.natDegree := by rw [natDegree_comp,i,mul_one]
  have y : (Y'^2).natDegree=2 := by rw [natDegree_pow,i,mul_one]
  rw [f,natDegree_mul
    (ne_zero_of_natDegree_gt (show 0 < (B.comp Y').natDegree by omega))
    (ne_zero_of_natDegree_gt (show 0 < (Y'^2).natDegree by omega)),j,y] at h
  omega

#print axioms shifted_degree
#print axioms Matches.degree
end
end SigmaAffineLift
