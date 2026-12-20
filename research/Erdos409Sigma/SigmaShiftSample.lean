import SigmaShiftCompare
import SigmaShiftOrder

/-! Explicit representatives of a moving residual and the comparison of its coefficients. -/

namespace SigmaShift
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

def pay (p : ℕ) (a : ℚ) (y : I → ℚ) (j : ℕ) (f : I → ℚ) :=
  a/(p:ℚ)^j + form f y

def delta (p : ℕ) (a b : ℕ) (x y : ℚ) := x-(p:ℚ)^b/(p:ℚ)^a*y

lemma pay_eq (x : U u) (Y : I → A p l) (j : ℕ → ℕ) (F : ℕ → I → ℚ) :
    liftQ u (fun i => pay p (x.rep i) (sample (row Y) i) (j i) (F i))=cost x Y j (lift u F) := by
  have h := form_lift (u:=u) (sample (row Y)) F
  rw [lift_sample] at h
  rw [cost,h,sh,div_eq_mul_inv,←mk_inv]
  conv_rhs => lhs;rw [←mk_rep x,←map_mul]
  rw [←map_add]
  simp only [pay,div_eq_mul_inv]
  rfl

omit [Fact p.Prime] in
lemma delta_eq (u : Ultrafilter ℕ) (p : ℕ) (j k : ℕ → ℕ) (x y : U u) :
    liftQ u (fun i => delta p (j i) (k i) (x.rep i) (y.rep i))=
      x-sh u p k/sh u p j*y := by
  conv_rhs =>
    rw [sh,sh,div_eq_mul_inv,←mk_inv,←map_mul,←mk_rep y,←map_mul,←mk_rep x,←map_sub]
  simp only [delta,div_eq_mul_inv]
  rfl

#print axioms pay_eq
#print axioms delta_eq
end
end SigmaShift
