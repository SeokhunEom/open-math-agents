import SigmaEchoAction

/-! Integrality and divisibility in the combined field can be tested on the inner fields. -/

namespace SigmaEcho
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
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (Flow ShortOrder box powers source output Resonance)
variable {u v : Ultrafilter ℕ} {M : ℕ → ℕ} {A : Type}
variable {D : ℕ → Derivation ℚ (U u) (U u)} {x z : ℕ → U u} {q r a y b : ℕ → ℕ → ℕ}
variable {w t : U (together v u)} {H : ℕ → Subfield (U u)}

lemma integral : combine v u x∈place (together v u) (join y) ↔
    ∀ᶠ i in v,x i∈place u (y i) := by
  change clearAt _ (join y) (lift v x) ↔ ∀ᶠ i in v,clearAt u (y i) (x i)
  unfold clearAt
  rw [often]
  exact eventually_congr ((pair_rep v x).mono fun _ h =>
    eventually_congr (h.mono fun _ e => by rw [joined,e]))

lemma divisible : Vanishes (together v u) (join y) (combine v u x) ↔
    ∀ᶠ i in v,Vanishes u (y i) (x i) := by
  change combine v u x/N (together v u) (join y)∈place (together v u) (join y) ↔ _
  rw [←number,div_eq_mul_inv,←quotient,←map_mul,integral]
  simp only [Pi.mul_apply,Pi.inv_apply,←div_eq_mul_inv]
  rfl

lemma stable (e : ∀ᶠ i in v,∀ z∈H i,D i z∈H i) (g : w∈family v H) :
    action v D w∈family v H :=
  belongs.mpr ((e.and (show ∀ᶠ i in v,split w i∈H i from g)).mono fun _ h => h.1 _ h.2)

lemma integral_act (e : ∀ᶠ i in v,∀ z∈H i,z∈place u (y i) → D i z∈place u (y i))
    (g : w∈family v H) (h : w∈place (together v u) (join y)) :
    action v D w∈place (together v u) (join y) := by
  rw [←all w,integral] at h
  exact integral.mpr ((e.and ((show ∀ᶠ i in v,split w i∈H i from g).and h)).mono
    fun _ k => k.1 _ k.2.1 k.2.2)

#print axioms integral
#print axioms divisible
#print axioms stable
#print axioms integral_act
end
end SigmaEcho
