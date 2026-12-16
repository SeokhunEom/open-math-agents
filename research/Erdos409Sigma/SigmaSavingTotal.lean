import SigmaSavingGain

/-! Enough independent rows pay for every shared parameter and still produce a full logarithmic unit. -/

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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
variable [Fintype I] [Fintype A] {M Q D : ℕ} {s : A → ℕ} {X r : I → ℕ} {y : Steps I m → ℕ}

lemma total (dp : 0 < D) (mp : 0 < M) (sp : ∀ i,0 < s i) (sb : ∀ i,s i ≤ M)
    (c : 2*D*(Fintype.card A+1) ≤ Fintype.card I)
    (h : ∀ i,log (M:ℝ) ≤ (2*(D:ℝ))*(log (Q:ℝ)+log (r i:ℝ)-log (X i:ℝ)+
      ∑ j,log (y (atStep i j):ℝ))) :
    log (M:ℝ) ≤ balance Q s X r y := by
  have e := sum_le_sum (s:=univ) fun i _ => h i
  have v : (∑ j : Steps I m,log (y j:ℝ)) =
      ∑ i : I, ∑ j : Fin m, log (y (atStep i j):ℝ) := by
    rw [← Equiv.sum_comp (toLex : (I × Fin m) ≃ Steps I m),Fintype.sum_prod_type]
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum,sum_add_distrib,←v] at e
  have a : ∑ i, log (s i:ℝ) ≤ (Fintype.card A:ℝ)*log (M:ℝ) := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) fun i _ =>
        Real.log_le_log (show (0:ℝ)<s i by exact_mod_cast sp i)
          (show (s i:ℝ) ≤ M by exact_mod_cast sb i))
  have l := Real.log_nonneg (show (1:ℝ) ≤ M by exact_mod_cast mp)
  have w : 2*(D:ℝ)*((Fintype.card A:ℝ)+1) ≤ (Fintype.card I:ℝ) := by exact_mod_cast c
  have b : (0:ℝ) < 2*(D:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ b
  unfold balance
  linarith only [e,mul_le_mul_of_nonneg_left a b.le,mul_le_mul_of_nonneg_right w l]

#print axioms total
end
end SigmaSaving
