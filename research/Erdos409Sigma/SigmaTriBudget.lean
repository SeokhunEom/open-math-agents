import SigmaTriLog
import SigmaTriNonzero
import SigmaTriInside

/-! The cumulative bound for a succession of algebraically free prime choices. -/

namespace SigmaTri
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open Finset SigmaRank
open SigmaVolumeModel SigmaVolumeTest SigmaSum
variable {u : Ultrafilter ℕ} {T : ℕ → ℝ}
open IntermediateField
variable {I H : Type} [Fintype I] [Fintype H]
variable {s : ℕ → H → ℕ} {x a y b : ℕ → I → ℕ} {M : ℕ → ℕ}
open OAI.NumberTheory.Transcendence.FieldDerivation
variable {V : ℕ → ℕ} {l : Tendsto V u atTop}

theorem account [LinearOrder I] (t : Tendsto T u atTop)
    (g : ∀ᶠ n in u,∀ i,Cell (M n) (x n i) (a n i) (y n i) (b n i))
    (sp : ∀ᶠ n in u,∀ j,0 < s n j)
    (q : ∀ j,Sum.elim (Z u s) (Z u x) j ∈ small t)
    {D : H ⊕ I → Derivation ℚ (U u) (U u)}
    (ax : Coordinates (Sum.elim (Z u s) (Z u x)) D)
    (v : ∀ j,Z u a j ∈ Hull (Sum.elim (Z u s) (Z u x)))
    (z : ∀ i j,j ≤ i → D (.inr i) (Z u a j * Z u x j^2)=0) :
    ∀ᶠ n in u,profit (∏ j,s n j) (y n) ≤ charge ℚ ℚ + 1/2*T n := by
  let r := Z u s
  let f := charts r (Z u x) (Z u a)
  let τ := (∏ j,r j)*(∏ i,Z u x i)
  have rn (j : H) : r j ≠ 0 :=
    mk_ne_zero.mpr (sp.mono fun _ h => Nat.cast_ne_zero.mpr (h j).ne')
  have nx (i) (c) := (regular g i c).1
  have n : ∀ c j,f c j ≠ 0 := by
    rintro c (j|i)
    · exact rn j
    exact nx i _
  have nz : τ ≠ 0 := mul_ne_zero (prod_ne_zero_iff.mpr fun j _ => rn j)
    (prod_ne_zero_iff.mpr fun i _ => nx i .base)
  have e (c) : volume (Z u x) (Z u a) c = SigmaVolumeModel.logdet D (f c)*τ :=
    evaluate ax rn nx z c
  have m (c) : SigmaVolumeModel.logdet D (f c) ≠ 0 :=
    left_ne_zero_of_mul (by rw [←e]; exact prod_ne_zero_iff.mpr fun i _ => (regular g i _).2)
  let : Nonempty (I → Chart) := ⟨fun _ => .base⟩
  have budget := ax.budget t q (inside v) (fun c => SigmaVolumeModel.logged.mp (m c))
  exact enough g sp (normalize budget n m nz e)

#print axioms account
end
end SigmaTri
