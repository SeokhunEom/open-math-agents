import SigmaSavingRegular

/-! The infinite-place contribution gains the logarithm of the modulus for each initial state, charging the shared parameters just once. -/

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
variable [Fintype A] [Fintype I] [Fintype J]

def balance (Q : ℕ) (s : A → ℕ) (X r : I → ℕ) (y : J → ℕ) :=
  (∑ i, (log (Q:ℝ)+log (r i:ℝ)-log (X i:ℝ))) +
    (∑ j,log (y j:ℝ)) - ∑ i,log (s i:ℝ)

lemma Box.arch (e : Box N Q s X r z q a y b) :
    profit (multipliers A Q r q y)
      (jac (Q:ℚ) (rat s) (rat X) (rat z) (rat q) (rat a) (some fun _ => .base)) =
    balance Q s X r y := by
  have u (i) : log ((r i:ℝ)*Q*(1/X i)) =
      log (Q:ℝ)+log (r i:ℝ)-log (X i:ℝ) := by
    have v : (r i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e.prime i).ne_zero
    have m : (Q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.pos.ne'
    rw [←mul_div_assoc,mul_one,Real.log_div (mul_ne_zero v m)
      (Nat.cast_ne_zero.mpr (e.state i).ne'),Real.log_mul v m,add_comm]
  have w (j) : (q j:ℝ)*y j*(1/q j) = y j := by
    have v : (q j:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e.step j).px.ne_zero
    field_simp
  unfold profit balance
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [multipliers,jac,join,Sum.elim_inl,Sum.elim_inr,rat,SigmaRank.factor,
    Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,one_mul,u,w]
  simp only [one_div,Real.log_inv,sum_neg_distrib]
  ring

theorem Box.bound (e : Box N Q s X r z q a y b) {L : ℝ}
    (h : ∀ sel : Place ℚ → Menu J, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (∏ i,jac (Q:ℚ) (rat s) (rat X) (rat z) (rat q) (rat a) (sel v) i))-
        penalty v (charts (rat s) (rat X) (rat z) (rat q) (rat a) (sel v))) ≤ L) :
    balance Q s X r y ≤ L := by
  rw [←e.arch]
  exact columns _ _ _ _ e.mne e.fne e.dne e.pick h

#print axioms Box.arch
#print axioms Box.bound
end
end SigmaSaving
