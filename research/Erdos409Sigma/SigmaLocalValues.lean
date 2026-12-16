import SigmaLocalAffine

/-! Each output factor of a polynomial transition is affine in a linear input at the given scale. -/

namespace SigmaLocal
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
open SigmaGradeRing
open SigmaRemainder (atRoot)
open Polynomial
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}
variable {t : regular l} {P Q H : (regular l)[X]}

lemma linear_value (h : ∀ᶠ i in u,N i≤ p i) (e : (t:U u)=variableAt u p)
    (j : P*Q+1=(X+1)*H) (d : Grade l (P.eval t).val 1) :
    Line l (variableAt u p) (P.eval t).val := by
  have v := congrArg (eval (-1)) j
  simp only [eval_add,eval_mul,eval_X,eval_one,neg_add_cancel,zero_mul] at v
  have g : (P.eval (-1)*(-Q.eval (-1)) : regular l)=1 := by
    linear_combination -v
  have a : (P.eval (-1)).val∈Base l := by
    have y : (P.eval (-1)).val*(-Q.eval (-1) : regular l).val=1 :=
      congrArg Subtype.val g
    exact small_unit (P.eval (-1)).property (by
      rw [inv_eq_of_mul_eq_one_right y]
      exact (-Q.eval (-1)).property)
  obtain ⟨z,r⟩ := sub_dvd_eval_sub t (-1) P
  have m := congrArg (fun w : regular l => (w:U u)) r
  simp only [Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_one,Subalgebra.coe_mul,
    sub_neg_eq_add,e] at m
  exact linear h (by rw [sub_eq_iff_eq_add'.mp m]) a z.property d

lemma quadratic_value (h : ∀ᶠ i in u,N i≤ p i) (e : (t:U u)=variableAt u p)
    (j : P*Q+1=(X^2+X+1)*H) (w : Grade l (variableAt u p) 1) (d : Grade l (P.eval t).val 1) :
    Line l (variableAt u p) (P.eval t).val := by
  obtain ⟨c,o⟩ := SigmaRemainder.price (SigmaRemainder.unit P Q H j)
  have a := congrArg (fun w : regular l => (w:U u)) o
  simp only [Subalgebra.coe_sub,Subalgebra.coe_add,Subalgebra.coe_pow,Subalgebra.coe_one,
    Subalgebra.coe_mul] at a
  obtain ⟨i,k⟩ := parts (atRoot P).re.property (atRoot P).im.property c.property a
  obtain ⟨z,r⟩ := SigmaRemainder.remainder P t
  have m := congrArg (fun w : regular l => (w:U u)) r
  simp only [Subalgebra.coe_add,Subalgebra.coe_pow,Subalgebra.coe_one,Subalgebra.coe_mul,e] at m
  have b := quadratic h m (plus (raise (grade_zero.mpr i) (by decide)) (scalar k w)) z.property d
  exact ⟨_,k,_,i,by rw [b,add_comm]⟩

#print axioms linear_value
#print axioms quadratic_value
end
end SigmaLocal
