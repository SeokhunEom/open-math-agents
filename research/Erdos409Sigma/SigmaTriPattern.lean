import SigmaTriAmplify

/-! A configuration at a fixed power scale, with an initial value and six marked cells. -/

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
variable {L : ℕ → ℕ} {T : Set (U u)}

structure Pattern (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (x a y b : ℕ → Step → ℕ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^5
  cell : ∀ᶠ n in u,∀ i,Cell (L (V n)) (x n i) (a n i) (y n i) (b n i)

lemma rootBound {M x a y b : ℕ} (w : Cell M x a y b) : x ≤ M^5 :=
  le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) x)
    ((Nat.le_mul_of_pos_left _ w.pa.pos).trans w.cap)

lemma Pattern.bound (e : Pattern u V L r x a y b) :
    ∀ᶠ n in u,∀ j,items r x n j ≤ V n^5 := by
  filter_upwards [e.high,e.cap,e.cell] with n h k z
  rintro (_|i)
  · exact k.trans (Nat.pow_le_pow_left h _)
  exact (rootBound (z i)).trans (Nat.pow_le_pow_left h _)

lemma Pattern.strict (e : Pattern u V L r x a y b) (l : Tendsto V u atTop) :
    ∀ᶠ n in u,∀ j,items r x n j < V n^6 := by
  filter_upwards [e.bound,l.eventually (eventually_gt_atTop 1)] with n h k j
  exact (h j).trans_lt (Nat.pow_lt_pow_right k (by decide))

#print axioms rootBound
#print axioms Pattern.bound
#print axioms Pattern.strict
end
end SigmaTri
