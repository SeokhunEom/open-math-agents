import SigmaForkFlowEvaluate
import SigmaForkFlowSlopes

/-! Substitute at the zero of one cofactor in the two differentiated equations. -/

namespace SigmaForkFlow
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum SigmaOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

variable [CharZero K]

lemma eval_deriv (nr : r≠0) (e : D (b*r^2)=A*(r*y)) (h : D A=0)
    (hr : D^[m] r=0) (hy : D^[n] y=0) (d : D (D b)=0) (s : K) :
    D b*value D s r+2*value D s b*value D s (D r)=A*value D s y := by
  have f := congrArg (value D s) (differential e nr)
  have w : D^[2] b=0 := d
  have z := numeral D 2
  rw [eval_add _ (kill_mul (first d) hr) (kill_mul (kill_mul (first z) w) (take_one hr)),
    eval_const _ d hr,eval_mul _ (kill_mul (first z) w) (take_one hr),
    eval_const _ z w,eval_const _ h hy] at f
  exact f

lemma eval_diff (e : x*y^2-t*(b*r^2)=c) (h : D t=0) (j : D c=0)
    (px : D (D x)=0) (py : D^[n] y=0) (pb : D (D b)=0)
    (pr : D^[m] r=0) (s : K) (v : value D s b=0) :
    value D s x*(value D s y)^2=c := by
  have a := eval_pair (A:=1) (by rw [one_mul];exact e) D.map_one_eq_zero h j
      (show D^[2] x=0 from px) py (show D^[2] b=0 from pb) pr s v
  rwa [one_mul] at a

#print axioms eval_deriv
#print axioms eval_diff
end
end SigmaForkFlow
