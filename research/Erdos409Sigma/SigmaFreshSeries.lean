import SigmaFreshHorizon
import SigmaFreshSupply

/-! On each chosen scale the window supplies a complete series with uniform bounds and avoidance. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain)
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

open Real (log)

lemma Family.bound (z : Family u N p X₀) (c : Close u N J)
    (h : Dash u N M) (e : Across u J p M X₀)
    (ε : ℝ) (t : 0<ε) :
    ∀ᶠ i in u,∀ j ≤ 8*M i+8,
      log (arr X₀ (start p M) i j)+2*log (bases X₀ (start p M) i j)-
        4*rate J i ≤ ε*rate J i := by
  obtain ⟨k,w⟩ := exists_nat_gt (2/ε)
  filter_upwards [z.inside h,z.lower c k,c.top.eventually (eventually_gt_atTop 0),e]
    with i y a n v
  intro j l
  obtain ⟨r,s,_⟩ := v.1.1 j l
  apply scale w t n r.pos s.pos
  rw [←v.2 j l]
  apply le_trans _ a
  apply Nat.pow_le_pow_left
  apply (z.orbit i).inc.monotone
  exact le_trans (Nat.add_le_add_left (l.trans (Nat.le_add_right _ 2)) _) y.2

def Family.make (z : Family u N p X₀) (c : Close u N J)
    (h : Horizon u N b M) (e : Across u J p M X₀) : Series u J where
  M := M
  A := arr X₀ (start p M)
  Q := bases X₀ (start p M)
  long := by
    intro C
    filter_upwards [c.le,h.limit C] with i g r
    exact (Nat.mul_le_mul_left C (Nat.succ_le_succ
      (Nat.log_mono_right (Nat.pow_le_pow_left g 5)))).trans r
  short := (h.short.succ z.pop.top).change c.ge
  good := e.mono fun _ y => y.1
  bound := z.bound c h.short e
  wide := z.evasion c h.short e

#print axioms Family.bound
#print axioms Family.make
end
end SigmaFresh
