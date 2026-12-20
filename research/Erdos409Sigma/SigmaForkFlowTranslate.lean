import SigmaForkFlowNilpotent

/-! Shift the input to a cyclotomic root while leaving its square factor fixed. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

lemma translate [CharZero K] (e : b*r^2+1=a*(q^2+q+1)) (z₀ : z^2+z+1=0)
    (l : D r=0) (k : D (D q)=0)
    (p : D^[m] a=0) (s : D^[n] b=0) (u : q+t*D q=z) :
    value D t b*r^2+1=0 := by
  have nq := second k
  have ne := first D.map_one_eq_zero
  have f := first l
  have w := kill_sq nq
  have h := congrArg (value D t) e
  rw [eval_add _ (kill_mul s (kill_sq f)) ne,eval_mul _ s (kill_sq f),
    eval_sq _ f,eval_fixed _ l,eval_fixed _ D.map_one_eq_zero,
    eval_mul _ p (kill_add (kill_add w nq) ne),eval_add _ (kill_add w nq) ne,
    eval_fixed _ D.map_one_eq_zero,eval_add _ w nq,eval_sq _ nq,
    eval_linear _ k,u,z₀,mul_zero] at h
  exact h

lemma quadratic {p : F} (e : D r=p • r) :
    r*D (D r)=(D r)^2 := by
  rw [e,Derivation.map_smul,e,Algebra.smul_def,Algebra.smul_def]
  ring

#print axioms translate
#print axioms quadratic
end
end SigmaForkFlow
