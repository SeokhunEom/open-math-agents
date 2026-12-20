import SigmaEchoFamily

/-! Derivations on successive samples give a single additive operator satisfying the product rule. -/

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

def action (v : Ultrafilter ℕ) (D : ℕ → Derivation ℚ (U u) (U u)) (w : U (together v u)) :=
  combine v u (fun i => D i (split w i))

lemma action_at (v : Ultrafilter ℕ) (D : ℕ → Derivation ℚ (U u) (U u)) (x : ℕ → U u) :
    action v D (combine v u x)=combine v u (fun i => D i (x i)) :=
  compare.mpr ((split_sample v x).mono fun _ e => congrArg _ e)

lemma action_add (v : Ultrafilter ℕ) (D : ℕ → Derivation ℚ (U u) (U u))
    (w t : U (together v u)) : action v D (w+t)=action v D w+action v D t := by
  rw [←all w,←all t,←map_add,action_at,action_at,action_at,←map_add]
  exact compare.mpr (.of_forall fun i => map_add (D i) (split w i) (split t i))

lemma action_mul (v : Ultrafilter ℕ) (D : ℕ → Derivation ℚ (U u) (U u))
    (w t : U (together v u)) : action v D (w*t)=action v D w*t+w*action v D t := by
  rw [←all w,←all t,←map_mul,action_at,action_at,action_at,←map_mul,←map_mul,←map_add]
  apply compare.mpr
  refine .of_forall fun i => ?_
  simp only [Pi.mul_apply,Pi.add_apply,Derivation.leibniz,smul_eq_mul]
  ring

#print axioms action_at
#print axioms action_add
#print axioms action_mul
end
end SigmaEcho
