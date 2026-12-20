import SigmaHarvestCharge

/-! A forward subpower window has small enough growth for the same deterministic chain level. -/

namespace SigmaHarvest
noncomputable section
open Filter Finset SigmaLookup SigmaRange
open scoped Classical
open SigmaTables (Broad plain)
open SigmaGaps (Population first pos)
open SigmaVojta.Orbit (Chain)
open SigmaFresh (arr bases left right)
open SigmaQuint (Window Offset)
open SigmaPin (limit)
variable {u : Ultrafilter ℕ} {N M J p : ℕ → ℕ} {d k i j : ℕ}
variable {X : ℕ → ℕ → ℕ}

lemma Sample.slow (z : Sample u N p d X) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    ∀ᶠ i in u,limit N d i*(stop X p M i-start X p i)< start X p i := by
  have w := z.charge h a
  filter_upwards [SigmaGaps.cuts z.pop.top w (5*d),SigmaGaps.shorter z.pop.top w] with i p₁ g
  exact (Nat.mul_le_mul_right _ (SigmaQuint.upper p₁)).trans_lt
    (SigmaGaps.slow (Nat.zero_lt_one.trans ((z.orbit i).gt _)) g)

lemma Sample.holds (z : Sample u N p d X) (h : Dash u N M) :
    ∀ᶠ i in u,SigmaFresh.Holds (limit N d i) (M i+1) (X i) (p i) := by
  have a : Dash u N (fun i => M i+1+2) :=
    (h.succ z.pop.top).add (SigmaRange.const z.pop.top 2) z.pop.top
  have u₁ : ∀ᶠ i in u,3≤ limit N d i :=
    ((SigmaQuint.top z.dp).comp z.pop.top).eventually (eventually_ge_atTop 3)
  filter_upwards [z.inside a,u₁,z.slow a (.of_forall fun _ => by omega)] with i e g t
  exact SigmaFresh.realize (z.orbit i) (z.miss i) g
    (((z.orbit i).inc.monotone e).trans (z.cap i)) t

#print axioms Sample.slow
#print axioms Sample.holds
end
end SigmaHarvest
