import SigmaOrbitCurvature

/-! Evaluate both the transition and its differentiated equations at the vertex of the cofactor. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {t c : K}

lemma stop_at (h : D^[n] x=0) (k : ℕ) : D^[n] (D^[k] x)=0 := by
  rw [←Function.iterate_add_apply]
  exact after h (Nat.le_add_right _ _)

lemma take_one (h : D^[n] x=0) : D^[n] (D x)=0 := stop_at h 1

variable [CharZero K]

lemma eval_const (t : K) (c : D z=0) (h : D^[n] x=0) :
    value D t (z*x)=z*value D t x := by rw [eval_mul _ (first c) h,eval_fixed _ c]

lemma eval_edge (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0)
    (f : D (D (D b))=0) (s : D^[n] x=0) (t : K) :
    value D t b*(value D t (D x))^2=a*(value D t x)^2+z := by
  have g := congrArg (value D t) e
  rw [eval_mul _ (show D^[3] b=0 from f) (kill_sq (take_one s)),
    eval_sq _ (take_one s),eval_add _ (kill_mul (first h) (kill_sq s)) (first k),
    eval_fixed _ k,eval_const _ h (kill_sq s),eval_sq _ s] at g
  exact g

lemma eval_ladder (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (v : value D t (D b)=0) (s : D^[n] x=0) (i : ℕ) :
    2*value D t b*value D t (D^[i+2] x)=
      (2*a-(i:K)^2*D (D b))*value D t (D^[i] x) := by
  have u := stop_at s i
  have j := take_one u
  have jj := take_one j
  have a₁ := first (numeral D 2)
  have w : D (2*(i:K)+1)=0 := by
    rw [map_add,D.leibniz,D.map_natCast,numeral _ 2,D.map_one_eq_zero]
    simp
  have c : D (2*a-(i:K)^2*D (D b))=0 := by
    rw [map_sub,D.leibniz,D.leibniz ((i:K)^2),h,numeral _ 2,f,sq,D.leibniz,D.map_natCast]
    simp
  have b₃ : D^[3] b=0 := f
  have b₂ : D^[2] (D b)=0 := f
  have l := congrArg (value D t) (ladder e h k y f i)
  rw [eval_add _ (kill_mul (kill_mul a₁ b₃) jj) (kill_mul (kill_mul (first w) b₂) j),
    eval_mul _ (kill_mul a₁ b₃) jj,eval_mul _ (kill_mul (first w) b₂) j,
    eval_const _ (numeral D 2) b₃,eval_const _ w b₂,v,mul_zero,zero_mul,add_zero,
    eval_const _ c u] at l
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact l

#print axioms stop_at
#print axioms take_one
#print axioms eval_const
#print axioms eval_edge
#print axioms eval_ladder
end
end SigmaOrbit
