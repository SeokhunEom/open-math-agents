import SigmaInclineRep

/-! Differentiate the factorization while keeping the earlier generators fixed. -/

namespace SigmaIncline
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
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaVolumeModel
open SigmaTri (cl prior)
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {a q r : ℕ} {s : ℚ}

variable {K : Type} [Field K] [CharZero K] {a q r s : K} (δ : Derivation ℚ K K)

lemma relative (hn : q≠0) (hr : r≠0) (ha : a≠0)
    (t : δ (a*(q*r)^2)=0) (c : ld δ r=s*ld δ q) :
    ld δ a= -2*(1+s)*ld δ q := by
  have e := at_fixed δ (mul_ne_zero hn hr) ha t
  rw [SigmaRank.ld_mul δ hr hn,c] at e
  rw [e]
  ring

lemma rates (hn : q≠0) (hr : r≠0) (ha : a≠0)
    (t : δ (a*(q*r)^2)=0) (c : ld δ r=s*ld δ q) (j : Mode) :
    ld δ (point q r a s j)=ratio s j*ld δ q := by
  rcases choose (q:=q) (r:=r) (a:=a) (s:=s) j with ⟨p,e⟩|⟨p,e⟩
  · rw [p,e,one_mul]
  rw [p,e]
  cases j with
  | base => rw [raw,rateAt,one_mul]
  | right => exact c
  | top => exact relative δ hn hr ha t c

lemma inner {E : IntermediateField ℚ K} (hq : q∈E) (hr : r∈E)
    (hn : q≠0) (hm : r≠0) (t : a*(q*r)^2∈E) (s : K) (j : Mode) :
    point q r a s j∈E := by
  have h : a∈E := by
    rw [←mul_div_cancel_right₀ a (pow_ne_zero 2 (mul_ne_zero hn hm))]
    exact div_mem t (pow_mem (mul_mem hq hr) _)
  unfold point
  split
  · exact hq
  cases j
  · exact hq
  · exact hr
  exact h

#print axioms relative
#print axioms rates
#print axioms inner
end
end SigmaIncline
