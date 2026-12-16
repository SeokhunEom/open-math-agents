import SigmaPivotsSwitch

/-! Take the replacements independently in each of the rows, leaving the shared parameters unchanged. -/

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

def chart (s : A → K) (x y : I → K) (f : I → Bool) : A ⊕ I → K :=
  Sum.elim s (fun i => switch (x i) (y i) (f i))

def jac (s : A → K) (x y b t : I → K) (f : I → Bool) : A ⊕ I → K :=
  Sum.elim (fun i => 1/s i) (fun i => weight (x i) (y i) (b i) (t i) (f i))

def gain (A : Type) (t : I → ℕ) : A ⊕ I → ℚ := Sum.elim (fun _ => 1) (rat t)

variable (h : Valid s x y b t)
include h

lemma Valid.pick (w : FinPlace ℚ) :
    ∃ f : I → Bool, ∀ j,
      fee (chart (rat s) (rat x) (rat y) f j) w.place ≤
        log (w.abv (gain A t j * jac (rat s) (rat x) (rat y) (rat b) (rat t) f j)) := by
  choose f l using fun i => choose_switch (h.init i) (h.last i) (h.num i) (h.den i) (h.cop i) w
  refine ⟨f,?_⟩
  rintro (j|j)
  · exact shared w (h.par j)
  exact l j

lemma Valid.jne (f : I → Bool) (j : A ⊕ I) :
    jac (rat s) (rat x) (rat y) (rat b) (rat t) f j ≠ 0 := by
  rcases j with i|i
  · exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr (h.par i).ne')
  have k := h.init i
  have p := h.last i
  have l := h.num i
  have d := h.den i
  cases e : f i <;> simp only [jac,Sum.elim_inr,weight,e,rat,Bool.false_eq_true,↓reduceIte] <;>
    positivity

#print axioms Valid.pick
#print axioms Valid.jne
end
end SigmaPivots
