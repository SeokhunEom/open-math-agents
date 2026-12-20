import SigmaBoxSimple

/-! Specialize the coded equation pointwise and retain only a short list of polynomials. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

def row (P : BoxPolynomial d) (i : ℕ) : Family d :=
  P.map (Pi.evalRingHom (fun _ : ℕ => Param d) i)

lemma convert_eval (P : BoxPolynomial d) (w : ℕ → ℤ) :
    integral u (fun i => value (row P i) (args z i) (w i))=
      (P.map (code u z)).eval (integral u w) := by
  have e : (fun i => value (row P i) (args z i) (w i))=
      (P.map (evaluate z)).eval w := by
    funext i
    let t := Pi.evalRingHom (fun _ : ℕ => ℤ) i
    change _ = t ((P.map _).eval w)
    rw [←eval_map_apply,Polynomial.map_map]
    unfold value spec row
    rw [Polynomial.map_map]
    rfl
  rw [e,←eval_map_apply,Polynomial.map_map]
  rfl

lemma convert_slope (P : BoxPolynomial d) (w : ℕ → ℤ) :
    integral u (fun i => slope (row P i) (args z i) (w i))=
      (P.map (code u z)).derivative.eval (integral u w) := by
  rw [derivative_map,←convert_eval]
  simp only [row,SigmaLinear.slope,value,spec,derivative_map]

lemma Full.small {P : BoxPolynomial d} (h : Full l z P) : Small u N plain (row P) := by
  let m₀ := P.natDegree+1
  let v := fun i (j : Fin m₀) => (row P i).coeff j.val
  have b : Small u N plain v := by
    apply SigmaLookup.tuple
    intro j
    simpa only [v,row,coeff_map,Pi.evalRingHom_apply] using (h j.val).1
  apply (b.map (fun t => ∑ j : Fin m₀,C (t j)*Polynomial.X^j.val)).congr
  filter_upwards with i
  unfold v
  rw [Fin.sum_univ_eq_sum_range (fun j => C ((row P i).coeff j)*Polynomial.X^j) m₀]
  exact ((row P i).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le natDegree_map_le)).symm

#print axioms convert_eval
#print axioms convert_slope
#print axioms Full.small
end
end SigmaBox
