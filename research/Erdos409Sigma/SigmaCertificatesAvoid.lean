import SigmaCertificatesPrice

/-! Combine the finite conditions that must survive selection of a single prime. -/

namespace SigmaCertificates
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
set_option exponentiation.threshold 1100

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

lemma Chart.constraint (h : Chart u N a q x) :
    Constraint u N (fun i p => Good (h.P i) p (a i) (q i) (x i)) :=
  ⟨h.k,h.point.mono fun _ j => ⟨_,j.2.1,j.2.2,fun _ d => ⟨j.1,d⟩⟩⟩

lemma floor_big : ∀ᶠ n in atTop,1<floorP n ∧ n≤floorP n^4 := by
  filter_upwards [upper,grows.eventually (eventually_gt_atTop 1)] with n t y
  exact ⟨Nat.one_lt_pow (by decide) y,t.trans (by
    unfold floorP
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide))⟩

#print axioms Constraint.and
#print axioms Chart.constraint
#print axioms floor_big
end
end SigmaCertificates
