import SigmaBridgeCharts

/-! Every chart is nonzero and the logarithmic factors are nonzero. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I K : Type} [Field K]
variable {M Q : ℕ} {s : A → ℕ} {X g z q a y b : I → ℕ}
variable (e : Box M Q s X g z q a y b)
include e

lemma Box.mne (i : Axis A I I) : multipliers A Q q q y i ≠ 0 := by
  rcases i with i|i|j
  · exact one_ne_zero
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (e.step i).px.ne_zero)
      (Nat.cast_ne_zero.mpr e.pos.ne')
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (e.step j).px.ne_zero)
    (Nat.cast_ne_zero.mpr (e.step j).py.ne_zero)

lemma Box.fne (t : Menu I) (i : Axis A I I) :
    charts (rat s) (rat X) (rat z) (rat q) (rat a) t i ≠ 0 := by
  cases t with
  | none =>
    rcases i with i|i|j
    · exact Nat.cast_ne_zero.mpr (e.par i).ne'
    · exact Nat.cast_ne_zero.mpr (e.integral i).ne'
    exact Nat.cast_ne_zero.mpr (e.step j).px.ne_zero
  | some c =>
    rcases i with i|i|j
    · exact Nat.cast_ne_zero.mpr (e.par i).ne'
    · change pick (X i:ℚ) (a i) (q i) (c.1 i) ≠ 0
      have ha := (e.step i).ap
      have hq := (e.step i).xp
      have := e.start i
      unfold pick
      split <;> positivity
    exact (e.step j).point_ne (c.2 j)

lemma Box.dne (t : Menu I) (i : Axis A I I) :
    jac (Q:ℚ) (rat s) (rat X) (rat g) (rat z) (rat q) (rat a) t i ≠ 0 := by
  cases t with
  | none =>
    rcases i with i|i|j
    · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (e.par i).ne')
    · exact div_ne_zero one_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr e.pos.ne')
        (Nat.cast_ne_zero.mpr (e.integral i).ne'))
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (e.step j).px.ne_zero)
  | some c =>
    rcases i with i|i|j
    · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (e.par i).ne')
    · change cost (X i:ℚ) (g i) (a i) (q i) (c.1 i) ≠ 0
      have ha := (e.step i).ap
      have hq := (e.step i).xp
      have hx := e.start i
      have hg := e.slope i
      unfold cost
      split <;> positivity
    exact div_ne_zero ((e.step j).factor_ne (c.2 j)) (Nat.cast_ne_zero.mpr (e.step j).px.ne_zero)

#print axioms Box.mne
#print axioms Box.fne
#print axioms Box.dne
end
end SigmaBridge
