import SigmaFrameDirections

/-! A nonzero Jacobian gives another pair of independent coordinates. -/

namespace SigmaFrame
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
variable {F L : Type} [Field F] [Field L] [Algebra F L] [CharZero L]
variable {P Q D : Derivation F L L} {a q x y w : L}

lemma dual (c : Axes P Q a q) (s : IsAlgebraic (source F a q) x)
    (t : IsAlgebraic (source F a q) y) (h : IsAlgebraic (source F a q) w)
    (m : P x*Q y-Q x*P y ≠ 0) :
    IsAlgebraic (source F x y) w := by
  apply isAlgebraic_iff_deriv_zero.mpr
  intro E
  let D := E.restrictScalars F
  have b : D x=0 := E.map_algebraMap ⟨_,subset_adjoin _ _ (Set.mem_insert _ _)⟩
  have j : D y=0 :=
    E.map_algebraMap ⟨_,subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  rw [directions c s D] at b
  rw [directions c t D] at j
  change D w=0
  apply mul_left_cancel₀ m
  rw [directions c h D]
  linear_combination (Q y*P w-P y*Q w)*b+(P x*Q w-Q x*P w)*j

#print axioms dual
end
end SigmaFrame
