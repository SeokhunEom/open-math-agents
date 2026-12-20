import SigmaCrossMinimum
import SigmaCrossPool

/-! Any initial mark in a list of moving curves gives a small set at one of the first two positions. -/

namespace SigmaCross
noncomputable section
open Filter Finset
open scoped Classical
open SigmaSieve (Next Chain)
open SigmaTall (limit limit_spec high high_spec high_le)
variable {e d m n N M i j a q r b B x z h : ℕ}
variable {A Q : ℕ → ℕ} {S T : Finset ℕ}
open Polynomial
open SigmaRigidPaths (Seen Matches charts)
open SigmaTurning (Frame total)
variable {P : ℚ[X]} {Z : ℕ → Frame} {L : Finset (ℕ → Frame)}
open SigmaAtlas (Bidegree)
open SigmaRigidPaths (OnAny)
variable {D : Finset (Polynomial (ℤ[X]))}

def Cost (d e : ℕ) (a q : ℕ → ℕ) (N : ℕ) :=
  ∀ i≤1,Edge d e N (q i) (a i) (q (i+1)) (a (i+1))

lemma lists (v : 24≤e) (w : d<e) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ D : Finset (Polynomial (ℤ[X])),
      D.card^(384*e) ≤ N → (∀ Y∈D,Bidegree n Y) →
      ∃ J E W : Finset (ℕ × ℕ),J.card^48≤N^47 ∧ E.card^(32*e)≤N^(32*e-1) ∧
        W.card^(32*e)≤N^(32*e-1) ∧
        ∀ a q,Chain N 3 a q → Cost d e a q N → OnAny D (q 0) (a 0) →
          (q 0,a 0)∈J ∨ (q 0,a 0)∈E ∨ ∃ i≤1,(q i,a i)∈W := by
  filter_upwards [SigmaRigidPaths.family 3 (32*e) n (by decide) (by omega),
    minima v w n,charts_bound (by omega : 0<e) (by decide : 2≤2) (by decide),
    charts_bound (by omega : 0<e) (by decide : 2≤3) (by decide),
    eventually_ge_atTop (4^(32*e)),eventually_gt_atTop 0] with N t u a b r p
  intro D c l
  have s : D.card^(32*e) ≤ N := by
    rcases D.card.eq_zero_or_pos with h|h
    · rw [h,Nat.zero_pow (by omega)];omega
    exact (Nat.pow_le_pow_right h (by omega : 32*e≤384*e)).trans c
  rw [show 384*e=12*(32*e) by omega] at c
  obtain ⟨V,J,L,m,j,k,h,_⟩ := t D c l
  obtain ⟨E,f,g⟩ := u V _ s m
  have z : L.card^(32*e) ≤ N := by
    rcases L.card.eq_zero_or_pos with y|y
    · rw [y,Nat.zero_pow (by omega)];omega
    exact (Nat.pow_le_pow_right y (by omega : 32*e≤3*(32*e))).trans k
  refine ⟨J,E,pool e N L,j,f,pool_bound v p a b r z,?_⟩
  intro A Q c x o
  have y : SigmaTurning.Run N 3 Q A := by
    refine ⟨?_,c.2⟩
    intro i d
    obtain ⟨a,q,_,_,_,na,nq,w⟩ := c.1 i d
    exact ⟨q,a,nq,na,w⟩
  rcases h _ _ y o with i|i|i
  · exact .inl i
  · exact .inr (.inl (g _ _ _ _ (x 0 (by decide)) i))
  exact .inr (.inr (pool_mem w i x))

#print axioms lists
end
end SigmaCross
