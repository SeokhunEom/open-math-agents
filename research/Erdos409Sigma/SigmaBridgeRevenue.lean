import SigmaBridgeRegular

/-! The real-place determinant buys both prime gains and the affine modulus. -/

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
variable [Fintype A] [Fintype I]

lemma Box.arch (e : Box M Q s X g z q a y b) :
    profit (multipliers A Q q q y)
      (jac (Q:ℚ) (rat s) (rat X) (rat g) (rat z) (rat q) (rat a) (some (fun _ => false,fun _ => .base))) =
    balance Q s X q y := by
  have u (i) : log ((q i:ℝ)*Q*(1/X i)) =
      log (Q:ℝ)+log (q i:ℝ)-log (X i:ℝ) := by
    have v : (q i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e.step i).px.ne_zero
    have m : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.pos.ne'
    rw [←mul_div_assoc,mul_one,Real.log_div (mul_ne_zero v m)
      (Nat.cast_ne_zero.mpr (e.start i).ne'),Real.log_mul v m,add_comm]
  have w (j) : (q j:ℝ)*y j*(1/q j) = y j := by
    have v : (q j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e.step j).px.ne_zero
    field_simp
  unfold profit balance
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [multipliers,jac,SigmaSaving.join,Sum.elim_inl,Sum.elim_inr,rat,SigmaTall.factor,cost,Bool.false_eq_true,↓reduceIte,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,one_mul,u,w]
  simp only [one_div,Real.log_inv,sum_neg_distrib]
  ring

theorem Box.bound (e : Box M Q s X g z q a y b) {L : ℝ}
    (h : ∀ sel : Place ℚ → Menu I, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (∏ i,jac (Q:ℚ) (rat s) (rat X) (rat g) (rat z) (rat q) (rat a) (sel v) i))-
        penalty v (charts (rat s) (rat X) (rat z) (rat q) (rat a) (sel v))) ≤ L) :
    balance Q s X q y ≤ L := by
  rw [←e.arch]
  exact columns _ _ _ _ e.mne e.fne e.dne e.local_choice h

#print axioms Box.arch
#print axioms Box.bound
end
end SigmaBridge
