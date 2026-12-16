import SigmaCorrespondenceMotion

/-! Rescaling a prime changes the next branch by an explicit polynomial. -/

namespace SigmaCorrespondence
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
variable {L : Type} [Field L] {F K : Subfield L}
variable {x y z x' y' z' : L} {i j k d m n : ℕ}
variable {G : Graph L} {B : IntermediateField F L} {D E : Derivation F L L} {S : Set L}
variable {a q r b c t w u v a' q' r' b' c' t' w' : L}

def discrepancy {R : Type} [Field R] (t : R) : R[X] :=
  (1+((C t)^2-1)*phi X)*phi (C t*X)-(C t)^2*phi X

lemma discrepancy_ne {R : Type} [Field R] {t : R} (p : t≠0) (h : t≠1) :
    discrepancy t ≠ 0 := by
  intro e
  have g := congrArg (Polynomial.eval (-1)) e
  simp only [discrepancy,phi,eval_add,eval_mul,eval_sub,eval_X,eval_C,eval_pow,eval_one,eval_zero] at g
  exact mul_ne_zero (pow_ne_zero 3 p) (sub_ne_zero.mpr h) (by linear_combination g)

lemma discrepancy_eval (z : L) (t : F) :
    aeval z (discrepancy t) =
      (1+((t:L)^2-1)*phi z)*phi ((t:L)*z)-(t:L)^2*phi z := by
  simp only [discrepancy,phi,map_add,map_mul,map_sub,aeval_C,aeval_X,map_pow,map_one]
  rfl

#print axioms discrepancy_ne
#print axioms discrepancy_eval
end
end SigmaCorrespondence
