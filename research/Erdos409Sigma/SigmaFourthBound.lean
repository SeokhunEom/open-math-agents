import SigmaFourthTransfer
import SigmaFourthFrame

/-! Apply the global Jacobian bound to all fourth-power charts. -/

namespace SigmaFourth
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
open SigmaDouble
open ArithmeticJacobian SigmaSum
open SigmaUltralog (Z)
open SigmaSaving (rat)
variable {u : Ultrafilter ℕ} {F A I J : Type} [Field F] [Fintype A] [Fintype I]
variable {M N : ℕ → ℕ} {a q w b r : ℕ → I → ℕ} {s : ℕ → A → ℕ}
variable {x y z : ℕ → I → ℚ} {H : ℕ → ℝ} {l : Tendsto N u atTop}

theorem Rows.bound (e : Rows u M s a q w b r x y z)
    (m : Tendsto H u atTop) (sm : ∀ j,source u s a q j ∈ small m)
    (d : Columns A I → Derivation ℚ (U u) (U u))
    (f : Frame (Z u s) (variableAt u M) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r)
      (lift u x) (lift u y) (lift u z) d)
    (h : ∀ i,Z u w i ∈ Hull (source u s a q) ∧
      Z u b i*(Z u r i)^2 ∈ Hull (source u s a q) ∧
      lift u x i ∈ Hull (source u s a q) ∧ lift u y i ∈ Hull (source u s a q))
    {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n in u,net M s a q r x y z n ≤ charge ℚ ℚ + ε*H n := by
  let R := menu (Z u s) (Z u a) (Z u q) (Z u w) (Z u b) (Z u r) (lift u x) (lift u y)
  have n (t) : ordinary d (R t) ≠ 0 := by
    apply logged.mp
    unfold R
    rw [f.formula]
    exact e.dne t
  let : Nonempty (I → Mode) := ⟨fun _ => .raw⟩
  have k := f.coordinates.budget m sm (in_menu _ _ _ _ _ _ _ _ h) n
  simp only [f.formula] at k
  exact e.transfer k he

#print axioms Rows.bound
end
end SigmaFourth
