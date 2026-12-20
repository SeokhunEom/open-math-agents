import SigmaBoxChart

/-! Avoiding the derivative gives a nonsingular reduction at a common prime. -/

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
open SigmaLinear (Plane Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
variable {R S : ℕ → ℕ → Prop} {d₀ : ℕ} {w : ℕ → I → ℕ} {c₀ : I → ℕ → Prop}

def Constraint (u : Ultrafilter ℕ) (N : ℕ → ℕ) (R : ℕ → ℕ → Prop) :=
  ∃ k : ℕ,∀ᶠ i in u,∃ m : ℕ,0 < m ∧ m ≤ N i^k ∧ ∀ p : ℕ,¬p∣m → R i p

lemma Constraint.and (f : Constraint u N R) (g : Constraint u N S) :
    Constraint u N (fun i p => R i p ∧ S i p) := by
  obtain ⟨j,h⟩ := f
  obtain ⟨k,t⟩ := g
  refine ⟨j+k,?_⟩
  filter_upwards [h,t] with i a b
  obtain ⟨m,r,v,e⟩ := a
  obtain ⟨n,s,w,z⟩ := b
  exact ⟨m*n,Nat.mul_pos r s,(Nat.mul_le_mul v w).trans_eq (pow_add ..).symm,
    fun p d => ⟨e p (fun k => d (dvd_mul_of_dvd_left k _)),
      z p (fun k => d (dvd_mul_of_dvd_right k _))⟩⟩

lemma Chart.constraint (h : Chart u N z x) :
    Constraint u N (fun i p => SigmaLinear.Live (h.P i) (args z i) (x i) p) := by
  refine ⟨h.k,?_⟩
  filter_upwards [h.point] with i j
  refine ⟨_,j.2.1,j.2.2,fun p e => ⟨j.1,fun b => e ?_⟩⟩
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr b

#print axioms Constraint.and
#print axioms Chart.constraint
end
end SigmaBox
