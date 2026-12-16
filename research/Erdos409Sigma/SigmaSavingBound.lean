import SigmaSavingInequality

/-! The relative Jacobian theorem bounds the sum of all gains, with the parameters paid only once. -/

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
open ArithmeticJacobian
open SigmaUltralog (Z N)
variable {A I J : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X r z : ℕ → I → ℕ} {q a y b : ℕ → J → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I] [Fintype J]

abbrev roots (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (X : ℕ → I → ℕ) (q : ℕ → J → ℕ) :=
  join (Z u s) (Z u X) (Z u q)

theorem Boxes.bound [LinearOrder J] (e : Boxes u lvl Q s X r z q a y b)
    (m : Tendsto H u atTop) (sm : ∀ i,roots u s X q i ∈ small m)
    (d : Axis A I J → Derivation ℚ (U u) (U u))
    (h : Coordinates (roots u s X q) d)
    (ha : ∀ j, Z u a j ∈ Hull (roots u s X q))
    (hz : ∀ i, Z u z i ∈ Hull (roots u s X q))
    (w : ∀ i j, d (.inr (.inl i)) (Z u z j) = if i=j then 1/(N u Q) else 0)
    (v : ∀ i j, j ≤ i → d (.inr (.inr i)) (Z u a j * Z u q j^2) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in u,balance (Q n) (s n) (X n) (r n) (y n) ≤ charge ℚ ℚ + ε*H n := by
  let f := charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a)
  let g := jac (N u Q) (Z u s) (Z u X) (Z u z) (Z u q) (Z u a)
  have j (t) : SigmaVolumeModel.logdet d (f t) = ∏ i,g t i := by
    rcases t with _|c
    · exact replaced h w
    exact retained _ _ h e.points v c
  have p (t i) : f t i ∈ Hull (roots u s X q) := by
    have l := axis (roots u s X q)
    rcases t with _|c
    · rcases i with a|k|j
      · exact l (.inl a)
      · exact hz k
      exact l (.inr (.inr j))
    rcases i with a|k|j
    · exact l (.inl a)
    · exact l (.inr (.inl k))
    exact SigmaFourthAxis.contains (l (.inr (.inr j))) (ha j) (c j)
  have y (t) : ordinary d (f t) ≠ 0 := logged.mp ((j t).symm ▸ e.det t)
  have k := h.budget m sm p y
  simp only [j] at k
  exact e.transfer k he

#print axioms Boxes.bound
end
end SigmaSaving
