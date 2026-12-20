import SigmaCrossGrowthPair
import SigmaCrossGrowthOrbit

/-! Near fourth-power height, many pairs of consecutive square bases have product close to N squared. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

def Tight (β d N : ℕ) (x : ℕ → ℕ) (j : ℕ) :=
  ∃ a q a' r : ℕ, x j=a*q^2 ∧ x (j+1)=a'*r^2 ∧
    a.Prime ∧ q.Prime ∧ a'.Prime ∧ r.Prime ∧ a≠q ∧ a'≠r ∧
    a%12=1 ∧ a' % 12=1 ∧ q%3=2 ∧ r%3=2 ∧ N<a ∧ N<q ∧ N<a' ∧ N<r ∧
    N^(2*(β+(β-1))) < (a*a')^β ∧ (q*r)^β < N^(2*β+d+1)

theorem tight (v : 0<β) : ∃ K : ℕ,0<K ∧
    ∀ᶠ N : ℕ in atTop,∀ {x : ℕ → ℕ},Chain x → (∀ i,¬Squarefree (x i)) →
    ∀ b d : ℕ,d≤β → x (b+span K N)^β ≤ N^(4*β+d) →
      ∃ U : Finset ℕ,N<U.card ∧
        ∀ j∈U,b≤j ∧ j<b+span K N ∧ Tight β d N x j := by
  obtain ⟨K,p,h⟩ := visits (α:=β-1) (β:=β) (by omega)
  refine ⟨K,p,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N w t
  intro x s ns b d u g
  have cap : x (b+span K N) ≤ N^5 := by
    apply (Nat.pow_le_pow_iff_left v.ne').mp
    rw [←pow_mul]
    exact g.trans (Nat.pow_le_pow_right t (by omega))
  obtain ⟨U,k,m⟩ := w s ns b cap
  refine ⟨U,k,?_⟩
  intro j y
  obtain ⟨l,e,a,q,c,r,a₀,c₀,h₁,h₂,h₃,h₄,r₁,r₂,r₃,r₄,r₅,r₆,
    n₁,n₂,n₃,n₄,f⟩ := m j y
  have h := s.inc.monotone e.le
  have i := s.inc.monotone (show j+1 ≤ b+span K N from e)
  rw [a₀] at h
  rw [c₀] at i
  exact ⟨l,e,a,q,c,r,a₀,c₀,h₁,h₂,h₃,h₄,r₁,r₂,r₃,r₄,r₅,r₆,
    n₁,n₂,n₃,n₄,f,short v (price h₂.pos h₄.pos h i f) g⟩

#print axioms tight
end
end SigmaCrossGrowth
