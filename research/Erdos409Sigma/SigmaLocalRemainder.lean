import SigmaLocalUnits

/-! Evaluate in the quadratic algebra at a root of X squared plus X plus one. -/

namespace SigmaRemainder
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open Polynomial
variable {R : Type} [CommRing R]

abbrev Root (R : Type) [CommRing R] := QuadraticAlgebra R (-1) (-1)

def root (R : Type) [CommRing R] : Root R := QuadraticAlgebra.omega

lemma cancel : (root R)^2+root R+1=0 := by
  rw [root,sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_neg,map_one]
  ring

def atRoot (P : R[X]) := aeval (root R) P

lemma remainder (P : R[X]) (x : R) :
    ∃ t:R,P.eval x=(atRoot P).re+(atRoot P).im*x+(x^2+x+1)*t := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0,by simp [atRoot]⟩
  | add P Q h k =>
    obtain ⟨t,e⟩ := h
    obtain ⟨s,f⟩ := k
    refine ⟨t+s,?_⟩
    rw [eval_add,e,f,show atRoot (P+Q)=atRoot P+atRoot Q from map_add _ _ _]
    rw [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring
  | monomial n a h =>
    let G := C a * (X:R[X])^n
    obtain ⟨t,e⟩ := h
    rw [pow_succ,←mul_assoc]
    refine ⟨t*x+(atRoot G).im,?_⟩
    change (G*X).eval x=(atRoot (G*X)).re+(atRoot (G*X)).im*x+_
    rw [eval_mul,eval_X,show G.eval x=_ from e,show atRoot (G*X)=atRoot G*root R by simp [atRoot]]
    simp only [root,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_omega,QuadraticAlgebra.im_omega]
    unfold G
    ring

theorem unit (P Q H : R[X]) (e : P*Q+1=(X^2+X+1)*H) :
    IsUnit (atRoot P) := by
  have h := congrArg (aeval (root R)) e
  simp only [map_add,map_mul,map_pow,map_one,aeval_X,cancel,zero_mul] at h
  exact .of_mul_eq_one _ (show atRoot P * (-(atRoot Q)) = 1 by
    rw [mul_neg,neg_eq_iff_eq_neg]
    exact eq_neg_of_add_eq_zero_left h)

theorem price {z : Root R} (h : IsUnit z) :
    ∃ t:R,(z.re^2-z.re*z.im+z.im^2)*t=1 := by
  obtain ⟨t,e⟩ := (h.map QuadraticAlgebra.norm).exists_right_inv
  rw [QuadraticAlgebra.norm_def] at e
  exact ⟨t,by linear_combination e⟩

#print axioms cancel
#print axioms remainder
#print axioms unit
#print axioms price
end
end SigmaRemainder
