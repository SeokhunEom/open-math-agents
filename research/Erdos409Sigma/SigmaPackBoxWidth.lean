import SigmaControlledRoute

/-! The box obstruction holds at every fixed positive root exponent. -/

namespace SigmaPackBox
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaUltralog
open scoped Classical
open SigmaVojta SigmaTables
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I : Type} {d : ℕ} {B K : ℕ → ℕ} {x : U u}

def width (k : ℕ) (N : ℕ → ℕ) := fun i => Nat.nthRoot k (N i)

lemma wide (l : Tendsto N u atTop) {k : ℕ} (h : k≠0) :
    Tendsto (width k N) u atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [l.eventually (eventually_ge_atTop (m^k))] with i w
  exact (Nat.le_nthRoot_iff h).mpr w

theorem limited (l : Tendsto N u atTop) {k : ℕ} (h : k≠0)
    (b : ∀ᶠ i in u,B i ≤ N i^5) :
    SigmaControlled.Limited (constants l) (Low u B) (Fit u B (width k N)) := by
  intro I a
  let n := count k (Fintype.card I)
  refine ⟨n, Nat.succ_pos _,?_⟩
  intro f s v t e m g
  apply forbid f s v t e m g
  filter_upwards [b,(wide l h).eventually (eventually_ge_atTop (max n 2))] with i c d
  obtain ⟨q,r⟩ := max_le_iff.mp d
  exact ⟨q,enough h rfl r c q⟩

#print axioms wide
#print axioms limited
end
end SigmaPackBox
