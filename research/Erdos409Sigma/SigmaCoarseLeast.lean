import SigmaCoarseFading

/-! A rational p-adic minimum with a finite precision cap. -/

namespace SigmaCoarse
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

def score (p N : ℕ) (a : ℚ) := max (padicNorm p a) (((p:ℚ)^N)⁻¹)

lemma lowest (p N : ℕ) [Fact p.Prime] (f : ℚ → ℚ) (j : ℕ) :
    ∃ y : ℚ,padicNorm p y ≤ (p:ℚ)^j ∧
      ∀ x : ℚ,padicNorm p x ≤ (p:ℚ)^j → score p N (f y)≤ score p N (f x) := by
  by_cases h : ∃ y : ℚ,padicNorm p y ≤ (p:ℚ)^j ∧ padicNorm p (f y) ≤ ((p:ℚ)^N)⁻¹
  · obtain ⟨y,e,d⟩ := h
    exact ⟨y,e,fun x _ => (max_eq_right d).trans_le (le_max_right _ _)⟩
  push Not at h
  have w (x : ℚ) (e : padicNorm p x≤(p:ℚ)^j) :
      ∃ n : ℕ,padicNorm p (f x)=(p:ℚ)^n / (p:ℚ)^N := by
    have t := h x e
    have i := (inv_lt_iff_one_lt_mul₀ (positive p N)).mp t
    have r : 1 < padicNorm p (f x/(p:ℚ)^N) := by
      rw [padicNorm.div,power,div_inv_eq_mul]
      exact i
    have a := exact_power _ r
    rw [padicNorm.div,power,div_inv_eq_mul] at a
    exact ⟨_,(eq_div_iff (positive p N).ne').mpr a⟩
  have t : ∃ n : ℕ,∃ y : ℚ,padicNorm p y ≤ (p:ℚ)^j ∧
      padicNorm p (f y)=(p:ℚ)^n/(p:ℚ)^N := by
    have e : padicNorm p 0 ≤ (p:ℚ)^j := by rw [padicNorm.zero];exact (positive p _).le
    obtain ⟨n,g⟩ := w 0 e
    exact ⟨n,0,e,g⟩
  obtain ⟨y,e,d⟩ := Nat.find_spec t
  refine ⟨y,e,?_⟩
  intro x s
  obtain ⟨n,g⟩ := w x s
  unfold score
  rw [d,g]
  exact max_le_max (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (one_le p) (Nat.find_min' t ⟨x,s,g⟩)) (positive p _).le) le_rfl

#print axioms lowest
end
end SigmaCoarse
