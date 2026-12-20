import SigmaPitchRigid

/-! Every extra chart in the prime field gives a triangular logarithmic column. -/

namespace SigmaPitch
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
variable {u : Ultrafilter ℕ} {s : ℚ} {V a q r y b : ℕ → ℕ}
variable {x z w : U u} {P : Subfield (U u)} {D : Derivation ℚ (U u) (U u)}
open SigmaSpin (input fixedPart)
open SigmaContact (output G)
open SigmaIncline (Admits Mode local_price lift_options point ratio Split earn)

def Knows (D : Derivation ℚ (U u) (U u)) (s : ℚ) (a q r : ℕ → ℕ) :=
  D (N u a*(N u q*N u r)^2)=0 ∧ D (chord s (N u q) (N u r))=0

lemma proportional (hq : N u q≠0) (hr : N u r≠0) (ha : N u a≠0)
    (k : Knows D s a q r) (v : D (N u q)=1) (m : x∈primeField u a q r)
    {δ : Derivation ℚ (U u) (U u)} (h : Knows δ s a q r) :
    ld δ x=ld (motion (N u q) D) x*ld δ (N u q) := by
  let d := δ-δ (N u q) • D
  have e : d (N u q)=0 := by simp only [d,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,v,mul_one,sub_self]
  have g : Knows d s a q r := by
    unfold Knows
    simp only [d,Derivation.sub_apply,Derivation.smul_apply,k.1,k.2,h.1,h.2,smul_zero,sub_self,and_self]
  obtain ⟨da,dr⟩ := rigid d hq hr ha g.1 g.2 e
  exact scale δ hq (vanishing da e dr m)

#print axioms proportional
end
end SigmaPitch
