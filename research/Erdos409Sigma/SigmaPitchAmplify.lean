import SigmaPitchTransfer

/-! Independent copies preserve both fixed quantities in each row. -/

namespace SigmaPitch
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank (cross cast_cross ord_strict unit_of unit_nat fee_bound ld at_fixed
  ld_div ld_pow profit ord_prod select_bound)
open SigmaTall (PowerPart exists_part switch_val)
open Finset
open SigmaTall (Step Slot Rows items array start independent reindex history
  Sample Samples Choice Accounts index exists_rows)
variable {width w : ℕ}
open SigmaTri (cl prior shared)
open SigmaCargo (earlier move)

open SigmaVolumeModel SigmaVolumeTest SigmaSum
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a d y b : ℕ → (Step width) → ℕ}
variable {modes : Step width → Option ℚ}

theorem amplify [Fintype A] {T : Set (U u)} {C : ℝ} (z : Tendsto V v atTop)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in v,V n ≤ M n^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate V n)
    (rp : ∀ᶠ n in v,∀ j,0< r (p j n)) (bnd : ∀ᶠ n in v,∀ j,r (p j n) ≤ M n^w)
    (gain : ∀ᶠ n in v,M n^(m*(w+1)) ≤ ∏ i,array p y n i)
    (g : ∀ᶠ n in v,∀ i,Row w (M n) (array p x n i) (array p a n i)
      (array p d n i) (array p y n i) (array p b n i) (repeatMode m modes i))
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top z))
    (proj : ∀ j,Tendsto (p j) v u)
    (w₀ : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : earlier T (SigmaUltralog.N u r) (Z u x) (facts state modes x a d))
    (td : earlier T (SigmaUltralog.N u r) (Z u x) (facts extra modes x a d))
    (ai : independent v p s (items r x)) : False := by
  obtain ⟨D,ax⟩ := coordinates (reindex ai)
  exact contradiction z gain big rel sp rp sm bnd g q ax
    (transfer map_state proj w₀ t) (transfer map_extra proj w₀ td)

#print axioms amplify
end
end SigmaPitch
