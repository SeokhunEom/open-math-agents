import SigmaOrderedRaise

/-! A scale just below a common rational power of the original scale. -/

namespace SigmaOrdered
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
open SigmaUltralog (Z N)
open SigmaRank (Run Tag Difference readAt)
open SigmaSaving (starts first initial input output atStep)
variable {I : Type} {D₀ h m M B : ℕ} {q a : ℕ → ℕ}
open MvPolynomial
open SigmaSieve (Chain)
variable {U : ℕ}
variable {P R : ℕ}

lemma make_scale (p : R < P) (r : 0 < R) (k : 5*R < (D₀+1)*P) (b : 2^(10*R) ≤ M) :
    ∃ U : ℕ, M ≤ U ∧ (∀ y : ℕ, M^P ≤ y^R → U < y) ∧
      M^(5*(2*P))*U ≤ U^((D₀+1)*(2*P)) := by
  let w := R.nthRoot (M^P)
  have t : 2^R ≤ M := (Nat.pow_le_pow_right (by decide : 0 < 2) (show R ≤ 10*R by omega)).trans b
  have d : 2 ≤ M := (Nat.le_self_pow r.ne' _).trans t
  have a : M+1 ≤ w := by
    apply (Nat.le_nthRoot_iff r.ne').mpr
    calc
      _ ≤ (2*M)^R := Nat.pow_le_pow_left (by omega) _
      _ = 2^R*M^R := mul_pow ..
      _ ≤ M*M^R := Nat.mul_le_mul_right _ t
      _ ≤ M^P := by rw [mul_comm,←pow_succ];exact Nat.pow_le_pow_right (by omega) p
  let U := w-1
  have le : M ≤ U := by omega
  refine ⟨U,le,?_,?_⟩
  · intro y z
    have f : w^R ≤ y^R := (Nat.pow_nthRoot_le (Or.inl r.ne')).trans z
    have e : w ≤ y := le_of_not_gt fun h => f.not_gt (Nat.pow_lt_pow_left h r.ne')
    omega
  have l : M^P ≤ (2*U)^R := (Nat.lt_pow_nthRoot_add_one r.ne' (M^P)).le.trans
    (Nat.pow_le_pow_left (show w+1 ≤ 2*U by omega) _)
  have f : 10*R+2 ≤ (D₀+1)*(2*P) := by rw [mul_left_comm];omega
  rw [show 5*(2*P) = P*10 by omega,pow_mul]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left l 10)).trans
  rw [←pow_mul,mul_comm R,mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (b.trans le))).trans
  rw [mul_comm U,←pow_succ,←pow_succ]
  exact Nat.pow_le_pow_right (by omega) f

#print axioms make_scale
end
end SigmaOrdered
