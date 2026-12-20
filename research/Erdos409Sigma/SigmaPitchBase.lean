import SigmaPitchComplete
import SigmaPitchStationary

/-! Normalized derivations exist whenever the observed prime is fresh over the fixed field. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset IntermediateField
open SigmaTall (Step Slot field items)
open SigmaTables (constants Broad)
variable {u : Ultrafilter ℕ} {V L r : ℕ → ℕ} {l : Tendsto V u atTop} {w n k : ℕ}

open SigmaCargo (Scale Mark root Paid seed past tack past_prev past_last prev last count seed_tack read)


open SigmaCargo (Pair pairs normal)
open SigmaSpin (Room)
variable {T : Set (U u)} {x a q y b : ℕ → ℕ} {s : ℚ}
open SigmaTables (constantField)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaPlace (prime_nz)
variable {z r₀ : U u} {D : Derivation ℚ (U u) (U u)}

def base (l : Tendsto V u atTop) (T : Set (U u)) := (constantField l).adjoinSet T

lemma bridge : z∈(base l T).acl ↔ z∈field l T := by
  rw [mem_acl,show field l T=(adjoin (constants l) T).acl from rfl,mem_acl]
  rfl

lemma insert_point : (base l T).adjoinSet {z}=base l (insert z T) := by
  unfold base
  rw [←adjoinSet_union (constantField l) T {z},Set.union_comm,Set.singleton_union]

lemma locate (f : z∉field l T) :
    ∃ D : Derivation ℚ (U u) (U u),(∀ w∈base l T,D w=0) ∧ D z=z := by
  have t : Transcendental (base l T) z := fun a => f (bridge.mp (mem_acl.mpr a))
  have i : AlgebraicIndependent (base l T) (fun _ : Unit => z) :=
    algebraicIndependent_unique_type_iff.mpr t
  obtain ⟨D,v⟩ := derivation_of_independent i (fun _ => z)
  exact ⟨D.restrictScalars ℚ,fun w h => D.map_algebraMap (⟨w,h⟩ : base l T),v ()⟩

#print axioms bridge
#print axioms insert_point
#print axioms locate
end
end SigmaPitch
