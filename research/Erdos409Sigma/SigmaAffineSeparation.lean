import SigmaAffineMixed

/-! Values at zero and minus one of the specialized invariant are different. -/

namespace SigmaAffine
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

lemma base_ne (y : constants l) : phi y≠0 :=
  fun h => no_phi y.val (congrArg Subtype.val h)

lemma different (p : Polynomial (constants l)) (n i d : ℕ) (h : k≠0) :
    let A := fractionA n k i X p
    let B := fractionB k d X p
    eval (-1) A*eval 0 B ≠ eval (-1) B*eval 0 A := by
  intro A B
  have s : topPart (-1 : constants l)=1 := by norm_num [topPart]
  have t : lowPart (0 : constants l)= -1 := by norm_num [lowPart,phi]
  have v (x : constants l) : eval x A=fractionA n k i x (eval x p) := by
    simp [A,fractionA,phi,topPart]
  have w (x : constants l) : eval x B=fractionB k d x (eval x p) := by
    simp [B,fractionB,phi,lowPart]
  rw [v,w,v 0,fractionA,fractionA,fractionB,s,t,show topPart (0:constants l)=0
    by norm_num [topPart],zero_mul,zero_pow h,mul_zero,mul_zero]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (base_ne _))
    (pow_ne_zero _ (mul_ne_zero one_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))))
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (base_ne _)))

#print axioms base_ne
#print axioms different
end
end SigmaAffine
