import SigmaTallAggregate

/-! The height cap saves a power on every moving curve of bounded bidegree. -/

namespace SigmaTall
noncomputable section
open Filter Finset Polynomial SigmaMoving
open SigmaSkew (Two On ByAxis)
open SigmaSlab (Grid)
open scoped Classical
variable {B N h n q a r k m j i : ℕ} {T U : Finset (ℕ × ℕ)} {P : ℚ[X]}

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

#print axioms curves
end
end SigmaTall
