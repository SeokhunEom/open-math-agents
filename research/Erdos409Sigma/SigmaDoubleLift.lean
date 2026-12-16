import SigmaDoubleTotal

/-! The logarithmic determinants and all four charts lift componentwise to the ultrafield. -/

namespace SigmaDouble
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
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]

abbrev lift (u : Ultrafilter ℕ) (f : ℕ → I → ℚ) (i : I) :=
  liftQ u (fun n => f n i)

lemma liftprod (u : Ultrafilter ℕ) (f : ℕ → I → ℚ) :
    (∏ i,lift u f i) = liftQ u (fun n => ∏ i,f n i) := by
  have e : (fun n => ∏ i,f n i) = ∏ i,(fun n => f n i) := by
    ext
    rw [prod_apply]
  rw [e,map_prod]

lemma liftvol (s : ℕ → A → ℚ) (g : ℕ → I → Mode → ℚ) (t : I → Mode) :
    volume (lift u s) (fun i t => liftQ u (fun n => g n i t)) t =
      liftQ u (fun n => volume (s n) (g n) t) := by
  unfold volume
  rw [liftprod,liftprod u (fun n i => g n i (t i))]
  rw [liftQ,←mk_inv,←map_mul]
  rfl

variable (M a q w b r x y z : ℕ → ℚ)
lemma liftrow (t : Mode) (j : Fin 2) :
    row (liftQ u a) (liftQ u q) (liftQ u w) (liftQ u b) (liftQ u r)
      (liftQ u x) (liftQ u y) t j =
    liftQ u (fun n => row (a n) (q n) (w n) (b n) (r n) (x n) (y n) t j) := by
  revert j
  rw [Fin.forall_fin_two]
  cases t <;> constructor <;> simp only [row,Matrix.cons_val_zero,Matrix.cons_val_one,
    ←map_pow,←map_mul]
  rfl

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

#print axioms liftprod
#print axioms liftvol
#print axioms liftrow
#print axioms liftfactor
#print axioms liftjac
end
end SigmaDouble
