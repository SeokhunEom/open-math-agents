import SigmaPitchAmplify

/-! Keep a rational label attached to each row across all independent copies. -/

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
variable {L : ℕ → ℕ} {T : Set (U u)}

structure Pattern (w : ℕ) (u : Ultrafilter ℕ) (V L r : ℕ → ℕ) (x a d y b : ℕ → (Step width) → ℕ) (modes : Step width → Option ℚ) : Prop where
  low : ∀ᶠ n in u,V n ≤ L (V n)^2
  high : ∀ᶠ n in u,L (V n) ≤ V n
  pos : ∀ᶠ n in u,0 < r n
  cap : ∀ᶠ n in u,r n ≤ L (V n)^w
  cell : ∀ᶠ n in u,∀ i,Row w (L (V n)) (x n i) (a n i) (d n i) (y n i) (b n i) (modes i)
  gain : ∀ᶠ n in u,L (V n)^(w+1)≤ ∏ i,y n i
  bound : ∀ᶠ n in u,∀ j,items r x n j ≤ V n^width

lemma Pattern.strict (e : Pattern w u V L r x a d y b modes) (l : Tendsto V u atTop) :
    ∀ᶠ n in u,∀ j,items r x n j < V n^(width+1) := by
  filter_upwards [e.bound,l.eventually (eventually_gt_atTop 1)] with n h k j
  exact (h j).trans_lt (Nat.pow_lt_pow_right k (by omega))
lemma bundle {p : Fin m → ℕ → ℕ} {W : ℕ → ℕ}
    (h : Pattern w u V L r x a d y b modes) (pr : ∀ j,Tendsto (p j) v u) (eq : ∀ j n,V (p j n)=W n) :
    ∀ᶠ n in v,L (W n)^(m*(w+1))≤ ∏ i,array p y n i := by
  have all : ∀ᶠ n in v,∀ i,L (W n)^(w+1)≤ ∏ j,y (p i n) j := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [(pr i).eventually h.gain] with n hn
    rwa [←eq i]
  filter_upwards [all] with n hn
  rw [Fintype.prod_equiv (ofLex : Rows width m ≃ Fin m × Step width) (array p y n)
    (fun ij => y (p ij.1 n) ij.2) (fun _ => rfl),Fintype.prod_prod_type,mul_comm m,pow_mul]
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (Finset.prod_le_prod (s:=univ) (f:=fun _ => L (W n)^(w+1)) (g:=fun i => ∏ j,y (p i n) j)
      (fun i _ => hn i))

#print axioms Pattern.strict
#print axioms bundle
end
end SigmaPitch
