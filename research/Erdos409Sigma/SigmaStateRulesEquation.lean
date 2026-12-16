import SigmaStateRulesIndependence

/-! State equations imply dependence over the bounded-height label field. -/

namespace SigmaStateRules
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
open SigmaTables (Broad constants plain atIndex)
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp MvPolynomial SigmaPaint
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}
open SigmaTables (coords exps expansion witness)
variable {H : Type} [Fintype H] {v : ℕ → H → ℕ}
variable {F : Subfield (U u)} {P Q : SigmaTables.Partial l}
open SigmaCofactor (start forward shift)
open SigmaSieve (Chain)
open SigmaPlace (Window window)
open SigmaRecover (small_base)
variable {A T : ℕ → ℕ → ℕ}
open SigmaLabels

abbrev Form := MvPolynomial (Option (Fin 2)) ℚ

def onForm (d : ℕ) (p : Form) (a q r : ℕ) :=
  p∈restrictDegree (Option (Fin 2)) ℚ d ∧ p≠0 ∧ aeval (point (input a q r)) p=0

lemma defined_over (e : Window a q r z P Q) (h : Small u N plain c)
    {p : ℕ → Form} (s : Known u N c p)
    (m : near u N a) (n : near u N q) (v : near u N r)
    (k : ∀ᶠ i in u,onForm d (p i) (a i) (q i) (r i)) :
    IsAlgebraic (firstTwo (scalars l c) a q) (variableAt u r) := by
  by_contra w
  have b := independent e (le_tables h) w
  apply no_relation (arbitrary b _) s k
  intro i
  rcases i with _|j
  · change variableAt u (fun i => a i*q i^2) ∈ small (rate_top l)
    rw [state_eq]
    exact mul_mem (small_base l m) (pow_mem (small_base l n) _)
  fin_cases j
  · exact small_base l n
  exact small_base l v

#print axioms defined_over
end
end SigmaStateRules
