import SigmaAffineGaps

/-! Coordinate expansion over any characteristic zero constant field. -/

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

structure Axes (P Q : Derivation F L L) (a q : L) : Prop where
  pa : P a=1
  pq : P q=0
  qa : Q a=0
  qq : Q q=1

abbrev source (F : Type) [Field F] [Algebra F L] (a q : L) :=
  adjoin F ({a,q} : Set L)

lemma directions (c : Axes P Q a q) (h : IsAlgebraic (source F a q) x)
    (D : Derivation F L L) :
    D x=D a*P x+D q*Q x := by
  let E := D-D a • P-D q • Q
  have k : E x=0 := by
    apply deriv_zero_of_isAlgebraic_adjoin h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
    rintro _ (rfl|rfl) <;>
      simp [E,c.pa,c.pq,c.qa,c.qq]
  change D x-D a*P x-D q*Q x=0 at k
  linear_combination k

#print axioms directions
end
end SigmaFrame
