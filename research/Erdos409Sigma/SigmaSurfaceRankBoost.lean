import SigmaProjectionInteger

/-! Positive integral projections still fit the allowance for the triangular layers. -/

namespace SigmaSurfaceRank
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
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}

def boost (x : ℕ → ℕ) (L : Fin 18 → ℕ → ℕ) (f : Slopes k₀ → ℕ) (b : Bool) (i : ℕ) :=
  x i+∑ j : {j : Fin 18 // j≠k₀},L j.val i*f (b,j)

lemma boost_value (u : Ultrafilter ℕ) (x : ℕ → ℕ) (L : Fin 18 → ℕ → ℕ)
    (f : Slopes k₀ → ℕ) (b : Bool) :
    variableAt u (boost x L f b)=variableAt u x+
      ∑ j : {j : Fin 18 // j≠k₀},variableAt u (L j.val)*(f (b,j):U u) := by
  simp only [boost,variableAt,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,
    ←map_natCast (liftQ u),←map_mul,←map_sum,←map_add]
  apply congrArg (liftQ u)
  ext i
  simp [Finset.sum_apply]

lemma boost_bound (l : Tendsto N u atTop) (hx : near u N x) (v : ∀ j,near u N (L j))
    (f : Slopes k₀ → ℕ) (b : Bool) :
    ∀ᶠ i in u,boost x L f b i ≤ base (N i)^1051 := by
  let h := 1+∑ j : {j : Fin 18 // j≠k₀},f (b,j)
  have w : ∀ᶠ i in u,∀ j,L j i ≤ base (N i)^1050 :=
    eventually_all.mpr (fun j => height_bound l (v j))
  filter_upwards [height_bound l hx,w,(SigmaCertificates.grows.comp l).eventually
    (eventually_ge_atTop h)] with i r g s
  rw [pow_succ _ 1050]
  apply le_trans _ (Nat.mul_le_mul_left _ s)
  rw [show h=1+_ from rfl,mul_add,mul_one,Finset.mul_sum]
  exact Nat.add_le_add r (sum_le_sum fun j _ => Nat.mul_le_mul_right _ (g j.val))

#print axioms boost_value
#print axioms boost_bound
end
end SigmaSurfaceRank
