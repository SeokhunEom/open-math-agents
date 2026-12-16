import SigmaPivotsBudget

/-! A uniform height bound for reduced denominators of derivatives that act separately on the rows. -/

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
open SigmaSaving (rat)
open SigmaUltralog (N Z)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {x y b t : ℕ → I → ℕ}
variable {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]

abbrev source (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (x : ℕ → I → ℕ) :=
  Sum.elim (Z u s) (Z u x)

theorem Rows.bound (e : Rows u s x y b t)
    (m : Tendsto H u atTop) (sm : ∀ j,source u s x j ∈ small m)
    (d : A ⊕ I → Derivation ℚ (U u) (U u))
    (h : Coordinates (source u s x) d)
    (hy : ∀ i, Z u y i ∈ Hull (source u s x))
    (w : ∀ i j,d (.inr i) (Z u y j) = if i=j then Z u b j/Z u t j else 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in u,net (s n) (x n) (t n) ≤ charge ℚ ℚ + ε*H n := by
  let F := chart (Z u s) (Z u x) (Z u y)
  let G := jac (Z u s) (Z u x) (Z u y) (Z u b) (Z u t)
  have j (f) : SigmaVolumeModel.logdet d (F f) = ∏ i,G f i := diagonal h w f
  have p (f i) : F f i ∈ Hull (source u s x) := by
    have l := axis (source u s x)
    rcases i with i|i
    · exact l (.inl i)
    change switch (Z u x i) (Z u y i) (f i) ∈ _
    cases f i
    · exact l (.inr i)
    exact hy i
  have v (f) : ordinary d (F f) ≠ 0 := logged.mp ((j f).symm ▸ e.det f)
  have k := h.budget m sm p v
  simp only [j] at k
  exact e.transfer k he

#print axioms Rows.bound
end
end SigmaPivots
