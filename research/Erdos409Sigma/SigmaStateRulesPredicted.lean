import SigmaStateRulesEquation

/-! The state equation case of descent to the label field. -/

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

theorem predicted (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j≤3,narrow u N A T j)
    (k : Small u N plain c) {p : ℕ → Form} (a : Known u N c p)
    (e : ∀ᶠ i in u,onForm d (p i) (A i 0) (T i 0) (T i 1)) :
    ∃ (m : ℕ) (f : ℕ → Rule),Known u N c f ∧
      ∀ᶠ i in u,Fits m (f i) ∧ Predicts (f i) (A i 0) (T i 0) (T i 1) (T i 2) := by
  have t : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i) :=
    s.mono fun _ v => ⟨fun j _ => v.1 j (by omega),fun j _ => v.2 j (by omega)⟩
  obtain ⟨P,Q,g⟩ := window l ((SigmaRecover.district t (fun j _ => n j (by omega)) l).mono
    fun _ y => SigmaBranch.first y) b
  have j := defined_over g k a (n 0 (by decide)).1 (n 0 (by decide)).2 (n 1 (by decide)).2 e
  exact rule (SigmaFrame.descend l (le_tables k) closed s b n j)

#print axioms predicted
end
end SigmaStateRules
