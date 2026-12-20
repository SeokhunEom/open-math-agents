import SigmaPinExclude
import SigmaFreshSubsequence

/-! A sample of the middle of the putative slow orbits at the fixed near-quintic level. -/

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

structure Sample (u : Ultrafilter ℕ) (N p : ℕ → ℕ) (d : ℕ) (X : ℕ → ℕ → ℕ) : Prop where
  pop : Population u N p
  dp : 0< d
  same : ∀ i j,N i=N j → X i=X j
  orbit : ∀ i,Chain (X i)
  miss : ∀ i j,¬Squarefree (X i j)
  cap : ∀ i,X i (N i)≤ limit N d i^5

abbrev start (X : ℕ → ℕ → ℕ) (p : ℕ → ℕ) (i : ℕ) := X i (p i)
abbrev stop (X : ℕ → ℕ → ℕ) (p M : ℕ → ℕ) (i : ℕ) := X i (p i+M i)
abbrev code (p M : ℕ → ℕ) (X : ℕ → ℕ → ℕ) (i : ℕ) :=
  (M i,p i%M i,Nat.log 2 (start X p i))

lemma Sample.inside (z : Sample u N p d X) (h : Dash u N M) :
    ∀ᶠ i in u,p i+M i≤ N i := by
  have w := ((SigmaRange.const z.pop.top 2).mul h) 1
  filter_upwards [w,z.pop.mid] with i e g
  rw [pow_one] at e
  omega

lemma Sample.listed (z : Sample u N p d X) (h : Dash u N M) (a : ∀ᶠ i in u,0< M i) :
    Small u N plain (code p M X) := by
  have t : Dash u N (fun i => p i%M i) := h.mono (a.mono fun _ m => (Nat.mod_lt _ m).le)
  have b : Dash u N (fun i => Nat.log 2 (start X p i)) := by
    apply (fromSlow z.pop.top (SigmaReach.logs 4)).mono
    filter_upwards [z.pop.mid,z.pop.top.eventually (eventually_gt_atTop 0)] with i m v
    apply le_trans _ (Nat.le_succ _)
    apply Nat.log_mono_right
    exact ((z.orbit i).inc.monotone (show p i≤ N i by omega)).trans
      ((z.cap i).trans (Nat.pow_le_pow_left (SigmaQuint.le d _ v) _))
  exact (h.small z.pop.top).pair ((t.small z.pop.top).pair (b.small z.pop.top))

#print axioms Sample.inside
#print axioms Sample.listed
end
end SigmaHarvest
