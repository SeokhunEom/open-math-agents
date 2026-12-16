import SigmaPivotsBound

/-! Each row pays for both of its coordinates with at least one logarithm of the level to spare. -/

namespace SigmaPivots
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
open SigmaSaving (rat profit columns shared blocks slopes_det diag)
variable {A I K : Type} [Field K] {w : FinPlace ℚ}
variable {s : A → ℕ} {x y b t : I → ℕ}
variable [Fintype A] [Fintype I]

variable {M D : ℕ} {q : I → ℕ}

lemma total (p : 0 < M) (h : Valid (Sum.elim s q) x y b t)
    (e : ∀ i,s i ≤ M^D) (w : ∀ i,M*x i*q i ≤ t i)
    (c : D*Fintype.card A+1 ≤ Fintype.card I) :
    log (M:ℝ) ≤ net (Sum.elim s q) x t := by
  have r (i : I) : log (M:ℝ)+log (q i:ℝ) ≤ log (t i:ℝ)-log (x i:ℝ) := by
    have m : (0:ℝ) < M := by exact_mod_cast p
    have a : (0:ℝ) < x i := by exact_mod_cast h.init i
    have z : (0:ℝ) < q i := by exact_mod_cast (show 0 < q i from h.par (.inr i))
    have v := Real.log_le_log (show 0 < (M:ℝ)*x i*q i by positivity)
      (show (M:ℝ)*x i*q i ≤ t i by exact_mod_cast w i)
    rw [Real.log_mul (by positivity) z.ne',Real.log_mul m.ne' a.ne'] at v
    linarith only [v]
  have a (i : A) : log (s i:ℝ) ≤ D*log (M:ℝ) := by
    have v := Real.log_le_log (show (0:ℝ) < s i by exact_mod_cast
      (show 0 < s i from h.par (.inl i))) (show (s i:ℝ) ≤ M^D by exact_mod_cast e i)
    rwa [Real.log_pow] at v
  have l := sum_le_sum (s:=univ) fun i _ => r i
  have m := sum_le_sum (s:=univ) fun i _ => a i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at l
  rw [sum_const,card_univ,nsmul_eq_mul] at m
  have z : (D:ℝ)*Fintype.card A+1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast c
  have g := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast p)
  unfold net
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  linarith only [l,m,mul_le_mul_of_nonneg_right z g]

#print axioms total
end
end SigmaPivots
