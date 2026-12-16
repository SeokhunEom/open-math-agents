import SigmaHashNormalize

/-! Affine congruence selection for integer points in any fixed dimension at least two, uniformly in the scale and point set. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

theorem affine_selection (h : H) (dim : 2 ≤ Fintype.card H)
    (E a : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ d k : ℕ, 0 < k → ∃ D L, ∀ᶠ N : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (x : I → H → ℕ),
      Function.Injective x → (∀ i j, x i j ≤ N^E) →
      N^K ≤ (Fintype.card I)^(K+1) → Sparse x D L →
      Hashed x h N a K d k := by
  obtain ⟨r,j,w,y⟩ := length a
  let K := need r
  have kp : 0 < K := by unfold K need; omega
  refine ⟨K,kp,fun d k hk => ?_⟩
  obtain ⟨D,L,t⟩ := iterate h dim ((K+2)*E) r d k hk
  obtain ⟨T,l⟩ := eventually_atTop.1 (t.and (base_large 8))
  refine ⟨D,L,?_⟩
  filter_upwards [sandwich (K+1) T (Nat.succ_pos _)] with N b
  intro I inst x xi m z s
  obtain ⟨n,e,f,u⟩ := b
  obtain ⟨g,q⟩ := l n e
  have v : (base n)^K ≤ Fintype.card I := by
    apply (Nat.pow_le_pow_iff_left (by omega : K+1 ≠ 0)).mp
    rw [←pow_mul,mul_comm,pow_mul]
    exact (Nat.pow_le_pow_left f K).trans z
  have o (i a) : x i a ≤ (base n)^((K+2)*E) := by
    rw [pow_mul]
    exact (m i a).trans (Nat.pow_le_pow_left u _)
  exact normalize q j w y f u v (g x xi o v s)

#print axioms affine_selection
end
end SigmaSieveHash
