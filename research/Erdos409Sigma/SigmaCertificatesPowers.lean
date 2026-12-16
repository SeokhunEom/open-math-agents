import SigmaCertificatesKey

/-! Use a scale for which the prime, the rescaled side and the exception budget have integral exponents. -/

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

def base (n : ℕ) := Nat.nthRoot 944 n

def side (n : ℕ) := base n^19

def floorP (n : ℕ) := base n^252

lemma grows : Tendsto base atTop atTop :=
  SigmaLabels.rises (e:=1) (by decide) 940

lemma lower (n : ℕ) : base n^944≤n :=
  (Nat.le_nthRoot_iff (by decide : 944≠0)).mp le_rfl

set_option exponentiation.threshold 1100 in
lemma upper : ∀ᶠ n : ℕ in atTop,n≤base n^945 := by
  filter_upwards [grows.eventually (eventually_ge_atTop (2^944))] with n h
  exact SigmaLabels.interval (e:=1) (t:=940) (n:=n) (by decide) h

lemma grow_side : Tendsto side atTop atTop := by
  apply tendsto_atTop.mpr
  intro e
  filter_upwards [grows.eventually (eventually_ge_atTop e)] with n h
  exact h.trans (Nat.le_self_pow (by decide) _)

lemma height_bound (l : Tendsto N u atTop) (h : near u N x) :
    ∀ᶠ i in u,x i ≤ base (N i)^1050 := by
  filter_upwards [h,l.eventually upper] with i e g
  apply (Nat.pow_le_pow_iff_left (by decide : 9≠0)).mp
  apply (e.2.trans (Nat.pow_le_pow_left g 10)).trans
  rw [←pow_mul,←pow_mul]

lemma scaled (l : Tendsto N u atTop) (h : near u N x)
    (e : ∀ᶠ i in u,floorP (N i)<p i) :
    ∀ᶠ i in u,quot x p i ≤ side (N i)^42 := by
  filter_upwards [height_bound l h,e] with i b d
  apply (Nat.div_le_div_right b).trans
  apply Nat.div_le_of_le_mul
  apply le_trans _ (Nat.mul_le_mul_right _ d.le)
  unfold floorP side
  rw [←pow_mul,←pow_add]

#print axioms grows
#print axioms lower
#print axioms upper
#print axioms grow_side
#print axioms height_bound
#print axioms scaled
end
end SigmaCertificates
