import SigmaBridgePath

/-! Every admissible path gives a gain at least one quarter of the logarithmic level. -/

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
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {M Q B : ℕ} {c : Fin 2 → ℕ}

variable {p : Path} (v : Fit M p)
include v

lemma Fit.cap (j) : entry p j ≤ M^8 := by
  rcases j with _|j
  · exact v.xle.trans (Nat.pow_le_pow_right v.mp (by decide))
  fin_cases j
  · exact v.tle.trans (Nat.pow_le_pow_right v.mp (by decide))
  exact v.next.x_cap

lemma Fit.margin : (p.x*p.t)^2*M ≤ (M*p.q*p.y)^2 := by
  have h : (p.x*p.t)^2≤ M^5 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,mul_pow]
    exact (Nat.mul_le_mul v.capx v.capt).trans_eq (sq _).symm
  calc
    _ ≤ M^5*M := Nat.mul_le_mul_right _ h
    _ = (M*M*M)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ v.next.low.le) v.next.high.le) _

lemma Fit.gain (m : 0< Q) (t : Q≤ M) (h : M^4≤ Q^5) :
    log (M:ℝ) ≤ 4*(log (Q:ℝ)+log (p.q:ℝ)-log (p.x:ℝ)+log (p.y:ℝ)-log (p.t:ℝ)) := by
  have j := SigmaSaving.gain (D:=2) (X:=p.x*p.t) (r:=p.q) (y:=fun _ : Unit => p.y)
    m t (Nat.mul_pos v.first v.root) v.next.xp (fun _ => v.next.yp) h
    (by simpa using v.margin)
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr v.first.ne')
    (Nat.cast_ne_zero.mpr v.root.ne')] at j
  simp only [Fintype.sum_unique,Nat.cast_ofNat] at j
  linarith

#print axioms Fit.cap
#print axioms Fit.margin
#print axioms Fit.gain
end
end SigmaBridge
