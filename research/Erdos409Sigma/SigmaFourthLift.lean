import SigmaFourthCharts

/-! The degree four image and its determinant commute with ultraproducts. -/

namespace SigmaFourth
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
open SigmaDouble
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]

variable (M a q w b r x y z : ℕ → ℚ)

lemma liftfactor (t : Mode) :
    factor (liftQ u M) (liftQ u q) (liftQ u r) (liftQ u z) t =
      liftQ u (fun n => factor (M n) (q n) (r n) (z n) t) := by
  cases t <;> simp only [factor,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
    ←map_pow,←map_add,←mk_div] <;> rfl

lemma liftjac (t : Mode) :
    jaclog (liftQ u M) (liftQ u a) (liftQ u q) (liftQ u w) (liftQ u b) (liftQ u r)
      (liftQ u x) (liftQ u y) (liftQ u z) t =
    liftQ u (fun n => jaclog (M n) (a n) (q n) (w n) (b n) (r n) (x n) (y n) (z n) t) := by
  simp only [jaclog,Fin.prod_univ_two,liftfactor,liftrow]
  rw [liftQ,←map_mul,←mk_div]
  rfl

#print axioms liftfactor
#print axioms liftjac
end
end SigmaFourth
