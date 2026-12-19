import SigmaTriOverflow
import SigmaTriShared

/-! Triangular blocks with six free primes per starting value contradict the global arithmetic Jacobian bound. -/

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
open SigmaLookup (rate rate_top)
variable {A : Type} [Fintype A] {s₀ : ℕ → A → ℕ} {C : ℝ} {m : ℕ} {r : ℕ → Fin m → ℕ}

theorem contradiction [LinearOrder I] (l₀ : Tendsto V u atTop)
    (d : Fintype.card I=m*6) (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in u,V n ≤ M n^2)
    (sp : ∀ᶠ n in u,∀ j,0< s₀ n j) (rp : ∀ᶠ n in u,∀ j,0< r n j)
    (sm : ∀ᶠ n in u,log ((∏ j,s₀ n j:ℕ):ℝ) ≤ C*rate V n)
    (bnd : ∀ᶠ n in u,∀ j,r n j ≤ M n^5)
    (g : ∀ᶠ n in u,∀ i,Cell (M n) (x n i) (a n i) (y n i) (b n i))
    (q : ∀ j,Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x) j ∈ small (rate_top l₀))
    {D : (A ⊕ Fin m) ⊕ I → Derivation ℚ (U u) (U u)}
    (ax : Coordinates (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)) D)
    (v : ∀ j,Z u a j ∈ Hull (Sum.elim (Z u (fun n => Sum.elim (s₀ n) (r n))) (Z u x)))
    (z : ∀ i j,j ≤ i → D (.inr i) (Z u a j * Z u x j^2)=0) : False := by
  have pos : ∀ᶠ n in u,∀ j,0< Sum.elim (s₀ n) (r n) j := by
    filter_upwards [sp,rp] with n s₁ r₁
    rintro (j|j)
    · exact s₁ j
    exact r₁ j
  have k := account (rate_top l₀) g pos q ax v z
  suffices ∀ᶠ _ in (u : Filter ℕ),False from this.exists.choose_spec
  filter_upwards [k,rel,sp,rp,sm,bnd,g,l₀.eventually (eventually_gt_atTop 0),
    (rate_top l₀).eventually (eventually_gt_atTop (2*charge ℚ ℚ))] with n kn t s₁ r₁ e f w h j
  have c : rate V n ≤ charge ℚ ℚ + 1/2*rate V n :=
    (overflow d big h t s₁ r₁ e f (fun i => (w i).high.le)).trans kn
  linarith only [c,j]

#print axioms contradiction
end
end SigmaTri
