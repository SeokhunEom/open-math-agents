import SigmaBranchDiscriminant

/-! The cubic discriminant cannot vanish as a polynomial. Its remainder modulo the third cyclotomic polynomial is linear. -/

namespace SigmaBranch
noncomputable section
open Polynomial
open scoped Classical
variable {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K]

omit [CharZero K] in
lemma degree_phi : (Φ (Polynomial.X : K[X])).natDegree=2 := by
  simpa [Φ] using (Polynomial.natDegree_quadratic (b:=(1:K)) (c:=(1:K)) (one_ne_zero : (1:K)≠0))

lemma linear_test (v : K) :
    ¬ Φ X ∣ (C (-4*v)*X+C (-3-4*v) : K[X]) := by
  intro e
  have p : (C (-4*v)*X+C (-3-4*v) : K[X])=0 :=
    eq_zero_of_dvd_of_natDegree_lt e (by rw [degree_phi];compute_degree!)
  have a := congrArg (fun f : K[X] => f.eval 0) p
  have b := congrArg (fun f : K[X] => f.eval 1) p
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_zero] at a b
  have q : (3:K)=0 := by linear_combination b-2*a
  norm_num at q

lemma at_root {R : Type} [CommRing R] (r v u w : R) (h : Φ r=0) :
    test r v u w= -4*v*r+(-3-4*v) := by
  have j : r^3=1 := by unfold Φ at h;linear_combination (r-1)*h
  rw [test,h,j]
  unfold disc
  ring

lemma not_zero (v : K) (u w : K[X]) :
    test X (C v) u w≠0 := by
  intro e
  let J := Ideal.span ({Φ X} : Set K[X])
  let f := Ideal.Quotient.mk J
  have p : Φ (f X)=0 := by
    have h : f (Φ X)=0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [Φ,map_add,map_pow,map_one] using h
  have h : test (f X) (f (C v)) (f u) (f w)=0 := by
    simpa only [test,disc,Φ,map_add,map_pow,map_one,map_mul,map_sub,map_neg,
      map_ofNat,map_zero] using congrArg f e
  apply linear_test v
  rw [←Ideal.mem_span_singleton]
  apply (Ideal.Quotient.eq_zero_iff_mem (I:=J)).mp
  rw [at_root _ _ _ _ p] at h
  change f _=0
  simpa only [map_add,map_mul,map_neg,map_sub,map_ofNat] using h

#print axioms linear_test
#print axioms at_root
#print axioms not_zero
end
end SigmaBranch
