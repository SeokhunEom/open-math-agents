import SigmaQuotaWindow

/-! Correcting a power monomial by the logarithmic coefficient makes it a differential constant. -/

namespace SigmaQuota
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta hiding ratio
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

def monomial (q r : U u) (m n : ℤ) := q^m*r^n

lemma Row.corrected (h : Row H D a q r) {m n : ℤ} (cx : x≠0)
    (e : D x=((m:U u)+n*slope D r)*x) :
    D (monomial (N u q) (N u r) m n/x)=0 := by
  have a := zpow_ne_zero m h.qnz
  have b := zpow_ne_zero n h.rnz
  have w : ld D x=((m:U u)+n*slope D r) := (div_eq_iff cx).mpr e
  have v : ld D (monomial (N u q) (N u r) m n/x)=0 := by
    rw [monomial,ld_div D cx (mul_ne_zero a b),SigmaRank.ld_mul D b a,
      SigmaPitch.integer_power D h.qnz,SigmaPitch.integer_power D h.rnz,h.normed,w,mul_one]
    exact sub_self _
  exact (div_eq_zero_iff.mp v).resolve_right (div_ne_zero (mul_ne_zero a b) cx)

lemma rational_of_zero {m n : ℤ} (v : m≠0 ∨ n≠0) (h : (m:U u)+n*s=0) :
    n≠0 ∧ s=((- (m:ℚ)/n:ℚ):U u) := by
  have p : n≠0 := by
    rintro rfl
    rw [Int.cast_zero,zero_mul,add_zero] at h
    exact (v.resolve_right (not_not.mpr rfl)) (by exact_mod_cast h)
  refine ⟨p,?_⟩
  rw [Rat.cast_div,Rat.cast_neg,Rat.cast_intCast,Rat.cast_intCast,
    eq_div_iff (by exact_mod_cast p : (n:U u)≠0),mul_comm]
  exact eq_neg_of_add_eq_zero_right h

#print axioms monomial
#print axioms Row.corrected
#print axioms rational_of_zero
end
end SigmaQuota
