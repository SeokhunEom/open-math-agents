import SigmaCertificatesScalars

/-! All elements of the two-coordinate field have fraction expressions. -/

namespace SigmaCertificates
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

abbrev BasePair (l : Tendsto N u atTop) (a q : ℕ → ℕ) :=
  SigmaTables.Surface l (SigmaGenericPair.pair u a q)

lemma fractions (m : variableAt u a∈small (rate_top l))
    (n : variableAt u q∈small (rate_top l)) (h : X∈BasePair l a q) :
    Ratio l a q X := by
  induction h using IntermediateField.adjoin_induction with
  | mem y e =>
    obtain ⟨j,rfl⟩ := e
    cases j
    · exact projected n 1 (fun _ => rfl)
    exact projected m 0 (fun _ => rfl)
  | algebraMap y => exact scalar a q y.property
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv

abbrev Poly := Polynomial (ℕ → Param 2)

def Full (l : Tendsto N u atTop) (a q : ℕ → ℕ) (P : Poly) :=
  ∀ j,Entry l a q (P.coeff j)

lemma Entry.zero (l : Tendsto N u atTop) (a q : ℕ → ℕ) : Entry l a q 0 :=
  ⟨table u N plain (fun _ _ => 0),by rw [map_zero];exact zero_mem _⟩

lemma Full.add {P Q : Poly} (h : Full l a q P) (t : Full l a q Q) : Full l a q (P+Q) := by
  intro j
  rw [coeff_add]
  exact (h j).add (t j)

lemma Full.scale {P : Poly} (h : Full l a q P) (t : Entry l a q f) :
    Full l a q (C f * P) := by
  intro j
  rw [coeff_C_mul]
  exact t.mul (h j)

#print axioms fractions
#print axioms Entry.zero
#print axioms Full.add
#print axioms Full.scale
end
end SigmaCertificates
