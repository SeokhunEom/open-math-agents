import SigmaTallAbsorb
import SigmaTallCurves

/-! Broad pairs under a strict quadratic cofactor cap avoid all sufficiently short curve lists. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

theorem savings (v : 24 ≤ h) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),D.card^(16*h) ≤ N →
      (∀ P∈D,SigmaAtlas.Bidegree n P) →
      (D.biUnion (inputs h N)).card^(16*h) ≤ N^(16*h-1) := by
  filter_upwards [curves v n,eventually_ge_atTop ((3*n+1)^(16*h)),eventually_gt_atTop 0]
    with N s b p
  intro D k e
  exact absorb v p k b (card_biUnion_le_card_mul _ _ _ (fun P i => s _ (e P i)))

theorem avoid {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} (v : 24 ≤ h)
    (b : SigmaTables.Broad u N (fun i => (q i,a i)))
    (f : ∀ᶠ i in u,Valid h (N i) (q i,a i)) : SigmaCofactor.Away u N q a (16*h) := by
  intro n D w y
  have z : ∀ᶠ m in atTop,((D m).biUnion (inputs h m)).card^(16*h-1+1) ≤ m^(16*h-1) := by
    filter_upwards [savings v n,w] with m t s
    rw [show 16*h-1+1=16*h by omega]
    exact t _ s (y m)
  filter_upwards [f,b _ _ z] with i t m
  rintro ⟨P,k,j⟩
  exact m (mem_biUnion.mpr ⟨P,k,mem_filter.mpr ⟨t.2.2.mem_grid,j,t⟩⟩)

#print axioms savings
#print axioms avoid
end
end SigmaTall
