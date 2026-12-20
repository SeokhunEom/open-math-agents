import SigmaQuotaPrime

/-! An output with a prime square gives a full chart unless its derivative vanishes at that prime. -/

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
variable (h : Row H D a q r)
include h

lemma Row.vanish (l : Tendsto M u atTop) (e : ε<1) (py : ∀ᶠ i in u,(y i).Prime)
    (b₀ : ∀ᶠ i in u,M i≤ y i) (bn : ∀ᶠ i in u,0< b i)
    (m : output (N u a) (N u q) (N u r)=N u b*N u y^2)
    (v : ¬Wins M H D ε) : Vanishes u y (D (output (N u a) (N u q) (N u r))) := by
  have w : N u b*N u y^2∈H := by
    rw [←m]
    exact (SigmaPitch.least (P:=H.toSubfield) h.ma h.mq h.mr) (SigmaPitch.included u a q r)
  rw [m]
  by_contra t
  have g : N u b*N u y^2≠0 :=
    mul_ne_zero (mk_ne_zero.mpr (bn.mono fun _ j => Nat.cast_ne_zero.mpr j.ne'))
      (pow_ne_zero 2 (prime_nz py))
  have k : ld D (N u b*N u y^2)∉place u y := by
    intro k
    have d := SigmaSpin.vanish_mul (SigmaEcho.zero_at (b:=b) py rfl) k
    rw [ld,mul_div_cancel₀ _ g] at d
    exact t d
  exact v (h.paid l e b₀ w g (SigmaPitch.nonzero k) (SigmaPitch.regular_price py bn t k))

#print axioms Row.vanish
end
end SigmaQuota
