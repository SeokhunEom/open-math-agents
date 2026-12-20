import SigmaTallFlipAggregate

/-! Avoid moving equations also when the cofactor is the smaller coordinate. -/

namespace SigmaTallFlip
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}
open SigmaTall (limit limit_spec high high_spec high_le bins fit Graphs graphs absorb)

def inputs (h N : ℕ) (P : Polynomial (ℤ[X])) :=
  (range (N^2+1) ×ˢ range (N^3+1)).filter fun z =>
    SigmaAtlas.ZeroAt P z.1 z.2 ∧ Valid h N z

lemma curves (v : 24 ≤ h) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ P : Polynomial (ℤ[X]),SigmaAtlas.Bidegree n P →
      (inputs h N P).card ≤ (3*n+1)*limit h N := by
  obtain ⟨K,k⟩ := eventually_atTop.mp (SigmaMoving.parabolas n)
  obtain ⟨D,f⟩ := SigmaSieve.fibres (4*h) (by omega)
  filter_upwards [SigmaSlab.grids,eventually_ge_atTop (K^24),eventually_ge_atTop D,
    graphs (show 0 < h by omega)] with N g t e w
  intro P b
  let T := inputs h N P
  have u (z) (p : z∈T) : Valid h N z := (mem_filter.mp p).2.2
  have c : OnCurve n T :=
    SigmaSlab.Bidegree.curve b (fun _ p => (mem_filter.mp p).2.1)
  apply aggregate g v w (f N e N le_rfl) u
  apply k _ ((Nat.le_nthRoot_iff (by decide : 24≠0)).mpr t) T _ c
  intro z p
  refine ⟨g.small (u _ p).1,(u _ p).2.1.trans ?_⟩
  exact (high_le (by omega) g.pos).2.trans ((Nat.pow_le_pow_left g.top 2).trans_eq (pow_mul _ 25 2).symm)

theorem savings (v : 24 ≤ h) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),D.card^(16*h) ≤ N →
      (∀ P∈D,SigmaAtlas.Bidegree n P) →
      (D.biUnion (inputs h N)).card^(16*h) ≤ N^(16*h-1) := by
  filter_upwards [curves v n,eventually_ge_atTop ((3*n+1)^(16*h)),eventually_gt_atTop 0]
    with N s b p
  intro D k e
  exact absorb v p k b (card_biUnion_le_card_mul _ _ _ (fun P i => s _ (e P i)))

theorem avoid {u : Ultrafilter ℕ} {N q a : ℕ → ℕ} (l : Tendsto N u atTop) (v : 24 ≤ h)
    (b : SigmaTables.Broad u N (fun i => (q i,a i)))
    (f : ∀ᶠ i in u,Valid h (N i) (q i,a i)) : SigmaCofactor.Away u N q a (16*h) := by
  intro n D w y
  have z : ∀ᶠ m in atTop,((D m).biUnion (inputs h m)).card^(16*h-1+1) ≤ m^(16*h-1) := by
    filter_upwards [savings v n,w] with m t s
    rw [show 16*h-1+1=16*h by omega]
    exact t _ s (y m)
  filter_upwards [f,b _ _ z,l.eventually (eventually_gt_atTop 0)] with i t m p
  rintro ⟨P,k,j⟩
  exact m (mem_biUnion.mpr ⟨P,k,mem_filter.mpr ⟨grid v t p,j,t⟩⟩)

#print axioms curves
#print axioms savings
#print axioms avoid
end
end SigmaTallFlip
