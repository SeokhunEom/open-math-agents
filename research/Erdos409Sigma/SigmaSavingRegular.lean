import SigmaSavingLayout

/-! The two chart families have nonzero coordinates and nonzero diagonal factors on all admissible data. -/

namespace SigmaSaving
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
open SigmaRank (Cell Chart)
variable {A I J K : Type} [Field K]
variable {N Q : ℕ} {s : A → ℕ} {X r z : I → ℕ} {q a y b : J → ℕ}
variable (e : Box N Q s X r z q a y b)
include e

lemma Box.state (i : I) : 0 < X i := by
  obtain ⟨d,h,w⟩ := e.root i
  rw [w]
  exact Nat.mul_pos h (pow_pos (e.prime i).pos _)

lemma Box.mne (i : Axis A I J) : multipliers A Q r q y i ≠ 0 := by
  rcases i with i|i|j
  · exact one_ne_zero
  · exact mul_ne_zero (Nat.cast_ne_zero.mpr (e.prime i).ne_zero)
      (Nat.cast_ne_zero.mpr e.pos.ne')
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (e.step j).px.ne_zero)
    (Nat.cast_ne_zero.mpr (e.step j).py.ne_zero)

lemma Box.fne (t : Menu J) (i : Axis A I J) :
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
    · exact Nat.cast_ne_zero.mpr (e.state i).ne'
    exact (e.step j).point_ne (c j)

lemma Box.dne (t : Menu J) (i : Axis A I J) :
    jac (Q:ℚ) (rat s) (rat X) (rat z) (rat q) (rat a) t i ≠ 0 := by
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
    · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (e.state i).ne')
    exact div_ne_zero ((e.step j).factor_ne (c j)) (Nat.cast_ne_zero.mpr (e.step j).px.ne_zero)

#print axioms Box.state
#print axioms Box.mne
#print axioms Box.fne
#print axioms Box.dne
end
end SigmaSaving
