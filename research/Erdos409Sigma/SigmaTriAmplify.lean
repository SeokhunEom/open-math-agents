import SigmaTriHistory

/-! An independently repeated triangular pattern of six free roots exhausts more than the total logarithmic budget. -/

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
open IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaCopies (pull pull_at)
variable {I H F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] {m : ℕ}
open SigmaLookup (rate rate_top)
variable {u v : Ultrafilter ℕ} {V : ℕ → ℕ} {l : Tendsto V u atTop}
variable {A : Type} {p : Fin m → ℕ → ℕ}
variable {M r : ℕ → ℕ} {s : ℕ → A → ℕ} {x a y b : ℕ → Step → ℕ}

theorem amplify [Fintype A] {T : Set (U u)} {C : ℝ} (z : Tendsto V v atTop)
    (big : 2*(C+1) ≤ m) (rel : ∀ᶠ n in v,V n ≤ M n^2)
    (sp : ∀ᶠ n in v,∀ j,0< s n j)
    (sm : ∀ᶠ n in v,log ((∏ j,s n j:ℕ):ℝ) ≤ C*rate V n)
    (rp : ∀ᶠ n in v,∀ j,0< r (p j n)) (bnd : ∀ᶠ n in v,∀ j,r (p j n) ≤ M n^5)
    (g : ∀ᶠ n in v,∀ i,Cell (M n) (array p x n i) (array p a n i)
      (array p y n i) (array p b n i))
    (q : ∀ j,Sum.elim (Z v (start p s r)) (Z v (array p x)) j ∈ small (rate_top z))
    (proj : ∀ j,Tendsto (p j) v u)
    (w : ∀ j,∀ c∈T,pull (proj j) c ∈ Hull (Z v s))
    (t : triangular T (SigmaUltralog.N u r) (Z u x) (Z u a))
    (ai : independent v p s (items r x)) : False := by
  obtain ⟨D,d⟩ := coordinates (reindex ai)
  have e := transfer proj w t
  have nn (j) : Z v (array p x) j ≠ 0 := d.ai.ne_zero (.inr j)
  exact contradiction z (rows_count m) big rel sp rp sm bnd g q d (contained e nn) (zero d e)

#print axioms amplify
end
end SigmaTri
