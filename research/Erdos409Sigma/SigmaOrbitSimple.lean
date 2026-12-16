import SigmaOrbitParity

/-! A simple zero cannot be a multiple square when the square root also vanishes along the other factor. -/

namespace SigmaOrbit
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrum
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {c : K} {P : K → Prop}

omit [CharZero F] in
lemma even_once (t : Place D P) (hx : x∈pool D) (hb : b∈pool D)
    (f : Vanishes D P (b*x^2) 1) : ¬P x := by
  intro u
  apply f.2
  rw [Function.iterate_one,D.leibniz,sq,D.leibniz]
  simp only [smul_eq_mul]
  exact t.add (t.mul hb (t.add (t.right (closed hx) u) (t.right (closed hx) u)))
    (t.right (closed hb) (t.mul hx u))

lemma simple_factor (t : Place D P) (hx : x∈pool D) (hb : b∈pool D)
    (f : Vanishes D P (b*x^2) 1) : P b := by
  have c := f.1 0 zero_lt_one
  rw [Function.iterate_zero_apply,sq] at c
  have s := even_once t hx hb f
  exact (t.prime hb (product_mem hx hx) c).resolve_right
    (fun v => (t.prime hx hx v).elim s s)

lemma vertex (t : Place D P) (i : x∈pool D) (j : r∈pool D) (h : b∈pool D)
    (e : D a=p • a) (u : a≠0) (f : Vanishes D P z 1)
    (k : b*r^2=a*x^2+z) (g : x=0 ∨ r=0)
    (v : D c=p • c) (nc : c≠0) (l : w∈pool D) (s : b*w=c*r) : False := by
  rcases g with g|g
  · rw [g,zero_pow (by decide : 2≠0),mul_zero,zero_add] at k
    rw [←k] at f
    have a' := t.right l (simple_factor t j h f)
    rw [s] at a'
    exact (t.prime (eigen_mem v) j a').elim (t.unit v nc) (even_once t j h f)
  · have z' : (-a)*x^2=z := by rw [g] at k; linear_combination k
    rw [←z'] at f
    have m := simple_factor t i (Submodule.neg_mem _ (eigen_mem e)) f
    exact t.unit (show D (-a)=p • (-a) by rw [map_neg,e,smul_neg]) (neg_ne_zero.mpr u) m

#print axioms even_once
#print axioms simple_factor
#print axioms vertex
end
end SigmaOrbit
