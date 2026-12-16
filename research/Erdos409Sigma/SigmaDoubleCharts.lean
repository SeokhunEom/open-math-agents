import SigmaDoublePick

/-! Four charts for two variables and their ordinary and logarithmic determinants. -/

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
open SigmaThreeMin (Step phi)
variable {n M a q b r w k K : ℕ} {x y z : ℚ} {v : FinPlace ℚ}
variable {F I A : Type} [Field F] [Fintype I] [Fintype A]

inductive Mode where
  | raw
  | shift
  | image
  | probe
deriving DecidableEq

instance : Fintype Mode := ⟨{.raw,.shift,.image,.probe},by intro i; cases i <;> simp⟩

def row (a q w b r x y : F) : Mode → Fin 2 → F
  | .raw => ![a,q]
  | .shift => ![w,q]
  | .image => ![b*r^2,q]
  | .probe => ![x,y]

def factor (M q r z : F) : Mode → F
  | .raw => 1
  | .shift => 1/M
  | .image => q^2+q+1
  | .probe => z/r

def jaclog (M a q w b r x y z : F) (t : Mode) :=
  factor M q r z t / ∏ j,row a q w b r x y t j

structure Valid (M a q w b r : ℕ) (x y z : ℚ) : Prop where
  pm : 0<M
  pa : 0<a
  pq : 0<q
  pw : 0<w
  pb : 0<b
  pr : 0<r
  mr : M.Coprime r
  ph : r.Coprime (phi q)
  nx : x≠0
  ny : y≠0
  nz : z≠0

variable (h : Valid M a q w b r x y z)
include h

lemma Valid.rne (t : Mode) (j : Fin 2) : row (F:=ℚ) a q w b r x y t j≠0 := by
  have u := h.nx
  have v' := h.ny
  have A := h.pa
  have B := h.pb
  have C := h.pq
  have W := h.pw
  have R := h.pr
  revert j
  rw [Fin.forall_fin_two]
  cases t <;> constructor <;> simp only [row,Matrix.cons_val_zero,Matrix.cons_val_one] <;>
    positivity

lemma Valid.fne (t : Mode) : factor (M:ℚ) q r z t≠0 := by
  have U := h.nz
  have V := h.pm
  have R := h.pr
  cases t <;> simp only [factor] <;> positivity

lemma Valid.jne (t : Mode) : jaclog (M:ℚ) a q w b r x y z t≠0 :=
  div_ne_zero (h.fne t) (prod_ne_zero_iff.mpr fun j _ => h.rne t j)

lemma Valid.normal (t : Mode) : M*(r:ℚ)*factor (M:ℚ) q r z t =
    M*(r:ℚ)*jaclog (M:ℚ) a q w b r x y z t * ∏ j,row (a:ℚ) q w b r x y t j := by
  rw [mul_assoc (_*_) (jaclog ..),jaclog,div_mul_cancel₀ _ (prod_ne_zero_iff.mpr (fun j _ => h.rne t j))]

#print axioms Valid.rne
#print axioms Valid.fne
#print axioms Valid.jne
#print axioms Valid.normal
end
end SigmaDouble
