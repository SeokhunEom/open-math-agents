import SigmaRouteChain

/-! Build one family of marked cells from all short prefixes at the original sampling level. -/

namespace SigmaRoute
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (constants plain)
open SigmaLookup (Small rate rate_top)
open SigmaRange (Dash)
open SigmaQuint (Offset origin here pick next node zero)
open SigmaGenericPair (variableAt)
open SigmaTri (field val source)
open SigmaPackBox (width)
variable {d k m n : ℕ} {u : Ultrafilter ℕ} {N V L J : ℕ → ℕ} {l : Tendsto N u atTop}
variable {A Q : ℕ → ℕ → ℕ} {T : Set (U u)} {x : U u}
open SigmaQuint (floor)
open SigmaTables (Broad)
open SigmaTall (Series Closed)

structure Source (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) (A Q : ℕ → ℕ → ℕ) : Prop where
  pos : 0< d
  many : Broad u N (origin A Q)
  chain : ∀ j : Offset u N,∀ᶠ i in u,Chain (floor 1 (N i)) (N i^d) (j.val i+1) (A i) (Q i)

lemma Source.chainAt (w : Source u N d A Q) (j : Offset u (power d N)) :
    ∀ᶠ i in u,Chain (floor 1 (N i)) (N i^d) (j.val i+1) (A i) (Q i) :=
  w.chain ⟨j.val,(short w.pos).mp j.property⟩

lemma Source.series (l : Tendsto N u atTop) (w : Source u N d A Q) :
    Series (2*d) u N (floor 1) (origin A Q) (pick (u:=u) (N:=power d N) Q)
      (pick A) (next Q) (next A) := by
  have g := w.chain (zero l)
  have e : ∀ᶠ i in u,N i ≤ floor 1 (N i)^2 := by
    filter_upwards [l.eventually (eventually_ge_atTop (2^((5*1+1)*2)))] with i b
    exact SigmaQuint.lower (by decide) b
  have p : ∀ᶠ i in u,N i^d ≤ floor 1 (N i)^(2*d) :=
    e.mono fun i h => by rw [pow_mul];exact Nat.pow_le_pow_left h _
  refine ⟨e,?_,?_,?_,?_,w.many⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 1)] with i h
    exact SigmaQuint.le _ _ h
  · filter_upwards [g] with i h
    obtain ⟨a,b,_⟩ := h.1 0 (Nat.zero_le _)
    exact Nat.mul_pos a.pos (pow_pos b.pos 2)
  · filter_upwards [g,p] with i h t
    exact (h.1 0 (Nat.zero_le _)).2.2.2.2.2.2.trans t
  intro j
  have t := (SigmaQuint.top (by decide : 0<1)).comp l
  filter_upwards [w.chainAt j,p,t.eventually (eventually_ge_atTop 256),
    t.eventually (eventually_ge_atTop (3*(2*d)+1))] with i h a b c
  exact h.cell b c a

lemma Source.segment (l : Tendsto N u atTop) (w : Source u N d A Q)
    (j : Offset u (power d N)) :
    ∀ᶠ i in u,Chain (limit (power d N) d i) (power d N i^5) (j.val i+1) (A i) (Q i) := by
  filter_upwards [w.chainAt j,(w.series l).low] with i h e
  refine h.shrink ?_ (Nat.le_self_pow (by decide : 5≠0) _) le_rfl
  apply (Nat.pow_le_pow_iff_left (show 2*d ≠ 0 by have := w.pos;omega)).mp
  apply le_trans (Nat.pow_nthRoot_le (.inl (show 2*d ≠ 0 by have := w.pos;omega)))
  rw [pow_mul]
  exact Nat.pow_le_pow_left e d

#print axioms Source.series
#print axioms Source.segment
end
end SigmaRoute
