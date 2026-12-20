import SigmaBoxScalars

/-! An element of the field of the chosen coordinates is a quotient of polynomial evaluations. -/

namespace SigmaBox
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
open SigmaTables (Broad constants plain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {d k m n : ℕ} {z : Fin d → ℕ → ℕ} {r x y p : ℕ → ℕ} {f g : ℕ → Param d} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}

abbrev BasisField (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) :=
  adjoin (constants l) (Set.range (variableAt u ∘ z))

lemma fractions (m : ∀ j,variableAt u (z j)∈small (rate_top l)) (h : X∈BasisField l z) :
    Ratio l z X := by
  induction h using IntermediateField.adjoin_induction with
  | mem y e =>
    obtain ⟨j,rfl⟩ := e
    exact projected (m j) j (fun _ => rfl)
  | algebraMap y => exact scalar z y.property
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv

abbrev BoxPolynomial (d : ℕ) := Polynomial (ℕ → Param d)

def Full (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) (P : BoxPolynomial d) :=
  ∀ j,Entry l z (P.coeff j)

lemma Entry.zero (l : Tendsto N u atTop) (z : Fin d → ℕ → ℕ) : Entry l z 0 :=
  ⟨table u N plain (fun _ _ => 0),by rw [map_zero];exact zero_mem _⟩

lemma Full.add {P Q : BoxPolynomial d} (h : Full l z P) (t : Full l z Q) : Full l z (P+Q) := by
  intro j
  rw [coeff_add]
  exact (h j).add (t j)

lemma Full.scale {P : BoxPolynomial d} (h : Full l z P) (t : Entry l z f) :
    Full l z (C f * P) := by
  intro j
  rw [coeff_C_mul]
  exact t.mul (h j)

#print axioms fractions
#print axioms Entry.zero
#print axioms Full.add
#print axioms Full.scale
end
end SigmaBox
