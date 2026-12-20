import SigmaEchoCombine

/-! Combine a sequence of subfields while preserving membership and inverses. -/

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

lemma split_sample (v : Ultrafilter ℕ) (x : ℕ → U u) :
    ∀ᶠ i in v,split (combine v u x) i=x i := compare.mp (all _)

lemma neq : combine v u x≠0 ↔ ∀ᶠ i in v,x i≠0 := by
  rw [Ne,←map_zero (combine v u),compare,not_eventually,Ultrafilter.frequently_iff_eventually]
  rfl

lemma quotient (v : Ultrafilter ℕ) (x : ℕ → U u) :
    combine v u x⁻¹=(combine v u x)⁻¹ := by
  by_cases h : combine v u x=0
  · rw [h,inv_zero,←map_zero (combine v u)]
    rw [←map_zero (combine v u),compare] at h
    exact compare.mpr (h.mono fun i hi => by rw [Pi.inv_apply,hi,Pi.zero_apply,inv_zero])
  apply eq_inv_of_mul_eq_one_left
  rw [←map_mul,←map_one (combine v u)]
  exact compare.mpr ((neq.mp h).mono fun _ e => inv_mul_cancel₀ e)

def family (v : Ultrafilter ℕ) (H : ℕ → Subfield (U u)) : Subfield (U (together v u)) where
  carrier := {x | ∀ᶠ i in v,split x i∈H i}
  zero_mem' := by
    change ∀ᶠ i in v,split 0 i∈H i
    rw [←map_zero (combine v u)]
    filter_upwards [split_sample v (0:ℕ → U u)] with i e
    rw [e];exact zero_mem _
  one_mem' := by
    change ∀ᶠ i in v,split 1 i∈H i
    rw [←map_one (combine v u)]
    filter_upwards [split_sample v (1:ℕ → U u)] with i e
    rw [e];exact one_mem _
  add_mem' := by
    rintro w t (h : ∀ᶠ i in v,split w i∈H i) (g : ∀ᶠ i in v,split t i∈H i)
    have m := split_sample v (split w+split t)
    rw [map_add,all,all] at m
    exact (m.and (h.and g)).mono fun i e => e.1.symm ▸ add_mem e.2.1 e.2.2
  mul_mem' := by
    rintro w t (h : ∀ᶠ i in v,split w i∈H i) (g : ∀ᶠ i in v,split t i∈H i)
    have m := split_sample v (split w*split t)
    rw [map_mul,all,all] at m
    exact (m.and (h.and g)).mono fun i e => e.1.symm ▸ mul_mem e.2.1 e.2.2
  neg_mem' := by
    rintro w (h : ∀ᶠ i in v,split w i∈H i)
    have m := split_sample v (-split w)
    rw [map_neg,all] at m
    exact (m.and h).mono fun i e => e.1.symm ▸ neg_mem e.2
  inv_mem' := by
    rintro w (h : ∀ᶠ i in v,split w i∈H i)
    have m := split_sample v (split w)⁻¹
    rw [quotient,all] at m
    exact (m.and h).mono fun i e => e.1.symm ▸ inv_mem e.2

lemma belongs : combine v u x∈family v H ↔ ∀ᶠ i in v,x i∈H i := by
  change (∀ᶠ i in v,split (combine v u x) i∈H i) ↔ _
  exact eventually_congr ((split_sample v x).mono fun _ e => by rw [e])

#print axioms split_sample
#print axioms neq
#print axioms quotient
#print axioms family
#print axioms belongs
end
end SigmaEcho
