import SigmaSeparationDescent

/-! The cubic cofactor and an equation separating zero from minus one. -/

namespace SigmaSeparation
noncomputable section
open scoped Classical
open Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}

def factor {R : Type} [CommRing R] (t : R) : R[X] :=
  C (t^2+t+1)*(X^3+C (t+1)*X^2)+C (t+1)*(C (t*(t+1))*X+C (t^2))

lemma factor_degree {R : Type} [CommRing R] (t : R) : (factor t).natDegree ≤ 3 := by
  unfold factor
  compute_degree!

lemma factor_map {R T : Type} [CommRing R] [CommRing T] (p : R →+* T) (a : R) :
    (factor a).map p = factor (p a) := by
  simp [factor]

def cross (A B : K[X]) : K[X][X] :=
  C A * B.map (C : K →+* K[X])-C B * A.map C

lemma cross_map {T : Type} [CommRing T] (p : K[X] →+* T) (A B : K[X]) :
    (cross A B).map p = C (p A)*B.map (p.comp C)-C (p B)*A.map (p.comp C) := by
  simp only [cross,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]

set_option maxHeartbeats 400000 in
lemma separation (h : Transcendental K x) (A B : K[X])
    (v : eval (-1) A * eval 0 B ≠ eval (-1) B * eval 0 A) :
    IsCoprime (factor x)
      (C (aeval x A) * B.map (algebraMap K L)-C (aeval x B) * A.map (algebraMap K L)) := by
  let g := cross A B
  have a : (factor (X : K[X])).natDegree ≤ 3 := by
    exact factor_degree _
  have b : (factor (X : K[X])).map (evalRingHom (-1))=X^3 := by
    rw [factor_map]
    simp [factor]
  have c : eval 0 (g.map (evalRingHom (-1))) ≠ 0 := by
    have e : (evalRingHom (-1 : K)).comp C = RingHom.id _ := by ext; simp
    rw [cross_map,e,Polynomial.map_id,Polynomial.map_id]
    simpa only [eval_sub,eval_mul,eval_C,coe_evalRingHom] using sub_ne_zero.mpr v
  have m := specialise h _ g a b c
  have e : (aeval x : K[X] →ₐ[K] L).toRingHom.comp C = algebraMap K L := by ext; simp
  rw [factor_map,cross_map,e] at m
  simpa only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_X] using m

#print axioms separation
end
end SigmaSeparation
