import SigmaOrbitProduct

/-! Evaluate the square transition along a finite Taylor direction, including its derivative at the simple zero of the constant term. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma kill_add (h : D^[n] x=0) (k : D^[m] y=0) : D^[max n m] (x+y)=0 := by
  rw [iter_add,after h (le_max_left _ _),after k (le_max_right _ _),add_zero]

lemma kill_sq (h : D^[n] x=0) : D^[n+n] (x^2)=0 := by
  rw [sq]
  exact kill_mul h h

lemma eval_sq [CharZero K] (v : K) (h : D^[n] x=0) :
    value D v (x^2)=(value D v x)^2 := by
  rw [sq,eval_mul v h h,sq]

lemma first (h : D x=0) : D^[1] x=0 := h

lemma second (h : D (D x)=0) : D^[2] x=0 := h

lemma numeral (D : Derivation F K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n)=0 := by
  exact D.map_natCast n

variable [CharZero K]

lemma sample (e : b*r^2=a*x^2+(3*a-4)) (h : D a=1) (k : D (D b)=0)
    (u : D^[n] x=0) (v : D^[m] r=0) (z : K) :
    (b-a*D b+z*D b)*(value D (z-a) r)^2=z*(value D (z-a) x)^2+(3*z-4) := by
  have t := second (show D (D a)=0 by rw [h,D.map_one_eq_zero])
  have l : D (3*a-4)=3 := by simp [D.leibniz,h,numeral D 3,numeral D 4]
  have f : D (D (3*a-4))=0 := by rw [l]; exact numeral D 3
  have q := congrArg (value D (z-a)) e
  rw [eval_mul _ (second k) (kill_sq v),eval_add _ (kill_mul t (kill_sq u)) (second f),
    eval_mul _ t (kill_sq u),eval_sq _ u,eval_sq _ v,eval_linear _ k,
    eval_linear _ (show D (D a)=0 by rw [h,D.map_one_eq_zero]),eval_linear _ f,h,l] at q
  linear_combination q

lemma simple (e : b*r^2=a*x^2+(3*a-4)) (h : D a=1) (k : D (D b)=0)
    (u : D^[n] x=0) (v : D^[m] r=0) (w : K)
    (s : value D w r=0) (t : value D w x=0) : False := by
  have j : D^[2] a=0 := second (by rw [h,D.map_one_eq_zero])
  have r' : D^[m] (D r)=0 := by rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',v,D.map_zero]
  have x' : D^[n] (D x)=0 := by rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',u,D.map_zero]
  have g : D b*r^2+2*(b*(r*D r)) = x^2+2*(a*(x*D x))+3 := by
    have b' := congrArg D e
    simp only [map_add,map_sub,D.leibniz,sq,smul_eq_mul,h] at b'
    norm_num [numeral D 3,numeral D 4] at b'
    linear_combination b'
  have y : D^[1] (2:K)=0 := first (numeral D 2)
  have i : D^[1] (3:K)=0 := first (numeral D 3)
  have f := congrArg (value D w) g
  rw [eval_add _ (kill_mul (first k) (kill_sq v)) (kill_mul y (kill_mul (second k) (kill_mul v r'))),
    eval_add _ (kill_add (kill_sq u) (kill_mul y (kill_mul j (kill_mul u x')))) i,
    eval_add _ (kill_sq u) (kill_mul y (kill_mul j (kill_mul u x'))),
    eval_mul _ (first k) (kill_sq v),eval_sq _ u,eval_sq _ v,
    eval_mul _ y (kill_mul (second k) (kill_mul v r')),eval_mul _ (second k) (kill_mul v r'),
    eval_mul _ v r',eval_mul _ y (kill_mul j (kill_mul u x')),eval_mul _ j (kill_mul u x'),
    eval_mul _ u x',s,t,eval_fixed _ (numeral D 3)] at f
  norm_num at f

#print axioms kill_add
#print axioms kill_sq
#print axioms eval_sq
#print axioms numeral
#print axioms first
#print axioms second
#print axioms sample
#print axioms simple
end
end SigmaOrbit
