import SigmaPivotsMenu

/-! The resulting balance counts denominators of derivatives against the initial coordinates and parameters. -/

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

def net (s : A → ℕ) (x t : I → ℕ) :=
  (∑ i, (log (t i:ℝ)-log (x i:ℝ))) - ∑ i,log (s i:ℝ)

variable (h : Valid s x y b t)
include h

lemma Valid.arch : profit (gain A t) (jac (rat s) (rat x) (rat y) (rat b) (rat t) (fun _ => false))
    = net s x t := by
  have l (i) : log ((t i:ℝ)*(1/(x i:ℝ)))=log (t i:ℝ)-log (x i:ℝ) := by
    rw [←mul_div_assoc,mul_one,Real.log_div (Nat.cast_ne_zero.mpr (h.den i).ne')
      (Nat.cast_ne_zero.mpr (h.init i).ne')]
  unfold profit net
  rw [Fintype.sum_sum_type]
  simp only [gain,jac,Sum.elim_inl,Sum.elim_inr,rat,weight,Bool.false_eq_true,↓reduceIte,
    Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast,one_mul,l]
  simp only [one_div,Real.log_inv,sum_neg_distrib]
  ring

theorem Valid.net {L : ℝ} (k : ∀ sel : Place ℚ → I → Bool, ∑ᶠ v : Place ℚ,v.weight *
    (log (v.abv (∏ i,jac (rat s) (rat x) (rat y) (rat b) (rat t) (sel v) i)) -
      penalty v (chart (rat s) (rat x) (rat y) (sel v))) ≤ L) : net s x t ≤ L := by
  rw [←h.arch]
  refine columns _ _ _ _ ?_ ?_ h.jne h.pick k
  · rintro (i|i)
    · exact one_ne_zero
    exact Nat.cast_ne_zero.mpr (h.den i).ne'
  rintro f (i|i)
  · exact Nat.cast_ne_zero.mpr (h.par i).ne'
  have m := h.init i
  have a := h.last i
  cases e : f i <;> simp only [chart,Sum.elim_inr,switch,e,rat,Bool.false_eq_true,↓reduceIte] <;>
    positivity

#print axioms Valid.arch
#print axioms Valid.net
end
end SigmaPivots
