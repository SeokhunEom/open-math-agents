import SigmaBridgeInequality
import SigmaBridgeShift
import SigmaBridgeRetained

/-! The two prime contributions add in the global determinant estimate. -/

namespace SigmaBridge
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
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {X g z q a y b : ℕ → I → ℕ}
variable {Q lvl : ℕ → ℕ} {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]

theorem Boxes.bound (e : Boxes u lvl Q s X g z q a y b)
    (m : Tendsto H u atTop) (sm : ∀ i,roots u s X q i ∈ small m)
    (d : Axis A I I → Derivation ℚ (U u) (U u))
    (h : Coordinates (roots u s X q) d)
    (ha : ∀ j, Z u a j ∈ Hull (roots u s X q))
    (hz : ∀ i, Z u z i ∈ Hull (roots u s X q))
    (w : ∀ i j, d (.inr (.inl i)) (Z u z j) = if i=j then 1/(N u Q) else 0)
    (v : ∀ i j, d (.inr (.inr i)) (Z u a j * Z u q j^2) = 0)
    (g₀ : ∀ i j,d (.inr (.inl i)) (Z u a j * Z u q j^2) = if i=j then Z u g j else 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in u,balance (Q n) (s n) (X n) (q n) (y n) ≤ charge ℚ ℚ + ε*H n := by
  let f := charts (Z u s) (Z u X) (Z u z) (Z u q) (Z u a)
  let J := jac (N u Q) (Z u s) (Z u X) (Z u g) (Z u z) (Z u q) (Z u a)
  have j (t) : SigmaVolumeModel.logdet d (f t) = ∏ i,J t i := by
    rcases t with _|c
    · exact replaced _ _ h w
    exact retained _ _ h e.points v g₀ c
  have p (t i) : f t i ∈ Hull (roots u s X q) := by
    have l := axis (roots u s X q)
    rcases t with _|c
    · rcases i with a|k|j
      · exact l (.inl a)
      · exact hz k
      exact l (.inr (.inr j))
    rcases i with a|k|j
    · exact l (.inl a)
    · change pick (Z u X k) (Z u a k) (Z u q k) (c.1 k) ∈ _
      unfold pick
      split
      · exact mul_mem (ha k) (pow_mem (l (.inr (.inr k))) 2)
      exact l (.inr (.inl k))
    exact SigmaTall.contains (l (.inr (.inr j))) (ha j) (c.2 j)
  have y (t) : ordinary d (f t) ≠ 0 := logged.mp ((j t).symm ▸ e.det t)
  have k := h.budget m sm p y
  simp only [j] at k
  exact e.transfer k he

#print axioms Boxes.bound
end
end SigmaBridge
