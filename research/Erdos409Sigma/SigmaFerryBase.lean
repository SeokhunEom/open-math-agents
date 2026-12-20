import SigmaQuotaZero

/-! A fresh split admits a normalized derivative that fixes the prescribed initial field. -/

namespace SigmaFerry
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
open SigmaQuota (line Wins Row slope)
open SigmaLookup (Base)
variable {w₀ : ℕ}

structure Fresh (E : IntermediateField ℚ (U u)) (a q r : ℕ → ℕ) : Prop where
  input : source (N u a) (N u q) (N u r)∈E.acl
  partner : N u r∈line E (N u q)
  fq : N u q∉E.acl
  fa : N u a∉E.acl
  fr : N u r∉E.acl

lemma Fresh.normalize (f : Fresh E a q r) :
    ∃ D : Derivation ℚ (U u) (U u),(∀ t∈E,D t=0) ∧ D (N u q)=N u q := by
  have t : Transcendental E (N u q) := fun h => f.fq (mem_acl.mpr h)
  have i : AlgebraicIndependent E (fun _ : Unit => N u q) :=
    algebraicIndependent_unique_type_iff.mpr t
  obtain ⟨D,v⟩ := derivation_of_independent i (fun _ => N u q)
  exact ⟨D.restrictScalars ℚ,fun w h => D.map_algebraMap (⟨w,h⟩ : E),v ()⟩

lemma direction (h : Row (line E (N u q)) D a q r) (f : ∀ t∈E,D t=0)
    (n : N u r∉E.acl) (k : N u a∉E.acl) :
    slope D r≠0 ∧ 1+slope D r≠0 := by
  have d := h.norm.trans_ne h.qnz
  constructor
  · intro w
    apply n
    apply SigmaPitch.descent D f d h.mr
    rw [h.derive,w,zero_mul]
  intro w
  apply k
  apply SigmaPitch.descent D f d h.ma
  rw [h.motion,w,mul_zero,zero_mul]

#print axioms Fresh
#print axioms Fresh.normalize
#print axioms direction
end
end SigmaFerry
