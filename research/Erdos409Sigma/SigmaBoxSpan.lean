import SigmaBoxLocus

/-! All fifth-power bounded natural entries in the closure live in a single finite-dimensional span. -/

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
variable {g₀ : ℕ}
variable {S₀ : Set (U u)}
open SigmaTri (field Series Closed source val)
variable {T : Set (U u)} {L r₀ : ℕ → ℕ} {Q A Y₀ B : I → ℕ → ℕ}

lemma in_locus (l : Tendsto N u atTop) (T : Set (U u)) : (1 : U u)∈locus l T := by
  refine ⟨one_mem _,fun _ => 1,?_,?_⟩
  · filter_upwards [l.eventually (eventually_gt_atTop 0)] with i h using one_le_pow₀ h
  unfold variableAt
  simp only [Nat.cast_one]
  exact map_one (liftQ u)

lemma finite_locus (l : Tendsto N u atTop) (fin : T.Finite)
    (h : ∀ x∈T,Natural u N x) (b : Preserves l (locus l T) k) :
    FiniteDimensional (constants l) (Submodule.span (constants l) (locus l T)) := by
  obtain ⟨z,e,j⟩ := enumerate fin h
  have m (i) := SigmaDouble.nat_small l (j i)
  refine finite l m b ?_ (fun _ a => a.2)
  intro x v
  unfold BasisField
  rw [e]
  exact v.1

theorem basis (l : Tendsto N u atTop) (fin : T.Finite) (h : ∀ x∈T,Natural u N x)
    (b : Preserves l (locus l T) k) :
    ∃ (J : Type) (_ : Fintype J) (Z : J → U u),LinearIndependent (constants l) Z ∧
      (∀ j,Z j ∈ locus l T) ∧ ∀ x∈locus l T,x∈Submodule.span (constants l) (Set.range Z) := by
  obtain ⟨A,e,s,t⟩ := exists_linearIndependent (constants l) (locus l T)
  have y := finite_locus l fin h b
  rw [←s] at y
  have r : FiniteDimensional (constants l) (Submodule.span (constants l)
      (Set.range (Subtype.val : A → U u))) := by rw [Subtype.range_coe];exact y
  have f : A.Finite := Set.finite_coe_iff.mp (Module.Basis.span t).linearIndependent.finite
  refine ⟨A,f.fintype,Subtype.val,t,fun j => e j.property,?_⟩
  intro x hx
  rw [Subtype.range_coe,s]
  exact Submodule.subset_span hx

#print axioms in_locus
#print axioms finite_locus
#print axioms basis
end
end SigmaBox
