import SigmaSurfaceDegreeAssemble

/-! Read a dependence over the small coefficient field back at finite levels. -/

namespace SigmaSurfaceDegree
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}

variable {F : Subfield (U u)}
open SigmaLabels (Known scalars le_tables)
open SigmaFrame (firstTwo)
open SigmaTilt (Power weight)
variable {Z : Finset Power}
open MvPolynomial
open SigmaBranch (Form inputAt)

lemma assemble_eval (b : Z → ℚ) (x y z : ℕ) :
    MvPolynomial.eval (inputAt x y z) (assemble b)=
    ∑ t : Z,b t*SigmaTilt.value (x:ℚ) (y:ℚ) (z:ℚ) t.val := by
  rw [assemble,map_sum]
  apply sum_congr rfl
  intro t _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _ => pow_zero _),Fin.prod_univ_three]
  rfl

def readback (b : Z → scalars l c) (i : ℕ) (t : Z) := (b t).val.rep i

lemma known_poly (b : Z → scalars l c) :
    Known u N c (fun i => assemble (readback b i)) := by
  have h : Known u N c (readback b) := SigmaLabels.tuple (fun t => (b t).property.2)
  exact h.map assemble

lemma readback_eval (b : Z → scalars l c) :
    liftQ u (fun i => MvPolynomial.eval (inputAt (a i) (q i) (r i)) (assemble (readback b i))) =
    ∑ t : Z,b t • term u a q r t := by
  simp only [assemble_eval]
  let f := fun t : Z => fun i => readback b i t*
    SigmaTilt.value (a i:ℚ) (q i:ℚ) (r i:ℚ) t.val
  rw [show (fun i => ∑ t : Z,f t i)=(∑ t : Z,f t) from funext fun i => (Finset.sum_apply i univ f).symm,
    map_sum]
  apply sum_congr rfl
  intro t _
  change liftQ u ((b t).val.rep * (((fun i => (a i:ℚ)) ^ t.val (some true) *
    (fun i => (q i:ℚ)) ^ t.val (some false)) * (fun i => (r i:ℚ)) ^ t.val none))=_
  simp only [map_mul,map_pow,liftQ,mk_rep]
  rfl

#print axioms assemble_eval
#print axioms known_poly
#print axioms readback_eval
end
end SigmaSurfaceDegree
