import SigmaTiltEquation

/-! Integer shears cost at most one extra unit in the height exponent. -/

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
open SigmaTilt (entry Form put Plane inflate)
variable {F : Subfield (U u)}

def shear (a r : ℕ → ℕ) (s : ℕ) := fun i => a i + s*r i

lemma shear_value (u : Ultrafilter ℕ) (a r : ℕ → ℕ) (s : ℕ) :
    variableAt u (shear a r s)=variableAt u a + (s:U u)*variableAt u r := by
  simp only [variableAt,shear,Nat.cast_mul,Nat.cast_add,←map_natCast (liftQ u),
    ←map_mul,←map_add]
  rfl

lemma shear_bound (l : Tendsto N u atTop) (ha : near u N a) (hr : near u N r) (s : ℕ) :
    ∀ᶠ i in u,shear a r s i ≤ base (N i)^1051 := by
  filter_upwards [height_bound l ha,height_bound l hr,
    (SigmaCertificates.grows.comp l).eventually (eventually_ge_atTop (s+1))] with i b c e
  have t : 1+s≤base (N i) := (Nat.add_comm _ _).trans_le e
  exact (Nat.add_le_add b (Nat.mul_le_mul_left s c)).trans (by
    rw [show 1051=1050+1 by decide,pow_succ' _ 1050,←one_add_mul]
    exact Nat.mul_le_mul_right _ t)

def levels (r : ℕ → ℕ) (j : Fin 18) (i : ℕ) := r i^j.val

lemma levels_value (u : Ultrafilter ℕ) (r : ℕ → ℕ) (j : Fin 18) :
    variableAt u (levels r j)=variableAt u r^j.val := by
  simp only [levels,variableAt,Nat.cast_pow,←map_pow]
  rfl

#print axioms shear_value
#print axioms shear_bound
#print axioms levels_value
end
end SigmaSurfaceDegree
