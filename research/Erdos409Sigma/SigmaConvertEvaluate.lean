import SigmaConvertChange

/-! Evaluation after the state substitution. -/

namespace SigmaConvert
noncomputable section
open MvPolynomial
open scoped Classical
open SigmaCorrespondence (Triple)
variable {K L : Type} [Field K] [Field L] [Algebra K L]

def arguments (a q r : L) : Idx → L
  | none => a*q^2
  | some i => ![q,r] i

lemma convert_eval (a q r : L) (p : State K) :
    aeval ![a,q,r] (transform K p) = aeval (arguments a q r) p := by
  rw [transform,comp_aeval_apply]
  congr 2
  funext j
  cases j with
  | none => simp [sub,arguments]
  | some i => fin_cases i <;> simp [sub,arguments]

#print axioms convert_eval
end
end SigmaConvert
