import SigmaFreshLocal

/-! Choose a common short length dominating all fixed logarithmic multiples and all required quartic list lengths. -/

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
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

def fence (n : ℕ) := (range (n+1)).sup SigmaRemove.span

lemma fence_le (h : m≤n) : SigmaRemove.span m≤fence n :=
  le_sup (f:=SigmaRemove.span) (mem_range.mpr (Nat.lt_succ_of_le h))

lemma fence_slow : SigmaReach.Slow fence := by
  intro d
  obtain ⟨M,k⟩ := eventually_atTop.mp (SigmaRemove.span_bound d)
  filter_upwards [eventually_ge_atTop (fence M^d)] with n h
  obtain ⟨j,e,w⟩ := exists_mem_eq_sup (range (n+1))
    (nonempty_range_iff.mpr (by omega)) SigmaRemove.span
  unfold fence
  rw [w]
  rcases le_total j M with g|g
  · exact (Nat.pow_le_pow_left (fence_le g) d).trans h
  exact (k j g).trans (Nat.le_of_lt_succ (mem_range.mp e))

structure Horizon (u : Ultrafilter ℕ) (N b M : ℕ → ℕ) : Prop where
  short : Dash u N M
  limit : ∀ C : ℕ,∀ᶠ i in u,C*SigmaTrack.size (N i) ≤ M i
  large : ∀ᶠ i in u,2*b i≤M i
  fence : ∀ᶠ i in u,SigmaFresh.fence (N i)≤M i

lemma horizon (L : Tendsto N u atTop) (a : Dash u N b) : ∃ M,Horizon u N b M := by
  obtain ⟨m,h,r⟩ := dominate L (fun C =>
    (SigmaRange.const L C).mul (fromSlow L (SigmaReach.logs 4)))
  let v := (SigmaRange.const L 2).mul a
  refine ⟨_,(h.max v).max (fromSlow L fence_slow),?_,?_,?_⟩
  · intro C
    filter_upwards [r C] with i e
    exact e.trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact .of_forall fun _ => (le_max_right _ _).trans (le_max_left _ _)
  exact .of_forall fun _ => le_max_right _ _

#print axioms fence_le
#print axioms fence_slow
#print axioms horizon
end
end SigmaFresh
