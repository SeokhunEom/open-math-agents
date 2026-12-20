import SigmaQuotaOffer

/-! Append one chart to the prime choices and retain its exact logarithmic rate. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open ArithmeticJacobian
open SigmaUltralog hiding source
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open SigmaPlace SigmaVolumeTest
open SigmaSpin (Vanishes local_unit)
open SigmaLocalization (valuation)
open SigmaLookup (rate rate_top)
open SigmaContact (source output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)
open SigmaPitch (enlarge Pays)
open SigmaEcho (Response Low Control Data Motion)
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {u : Ultrafilter ℕ} {M a q r y b : ℕ → ℕ} {l : Tendsto M u atTop}
variable {x z w s : U u} {H E : IntermediateField ℚ (U u)}
variable {D : Derivation ℚ (U u) (U u)} {ε C : ℝ}
variable (h : Row H D a q r)
include h

lemma Row.rates (j : Mode) :
    ld D (point (N u q) (N u r) (N u a) (slope D r) j)=ratio (slope D r) j := by
  have e := SigmaIncline.rates D h.qnz h.rnz h.anz h.fixed h.factor j
  rwa [h.normed,mul_one] at e

lemma Row.assemble (g : x∈H) (n : x≠0) (m : ld D x≠0)
    (p : ∀ᶠ i in u,∃ t,ε*rate M i< t ∧ Admits
      (enlarge (point (N u q) (N u r) (N u a) (slope D r)) x)
      (enlarge (ratio (slope D r)) (ld D x)) i t) : Wins M H D ε := by
  let f := enlarge (point (N u q) (N u r) (N u a) (slope D r)) x
  have eq : (fun j => ld D (f j))=enlarge (SigmaIncline.ratio (slope D r)) (ld D x) := by
    funext j
    cases j with
    | none => rfl
    | some j => exact h.rates j
  refine ⟨f,?_,?_,?_,by rw [eq];exact p⟩
  · rintro (_|j)
    · exact g
    exact SigmaIncline.inner h.mq h.mr h.qnz h.rnz
      (mul_mem h.ma (pow_mem (mul_mem h.mq h.mr) 2)) _ j
  · rintro (_|j)
    · exact n
    exact SigmaIncline.pnz h.qnz h.rnz h.anz j
  · rintro (_|j)
    · exact m
    exact (h.rates j).trans_ne (SigmaIncline.rnz _ j)

#print axioms Row.rates
#print axioms Row.assemble
end
end SigmaQuota
