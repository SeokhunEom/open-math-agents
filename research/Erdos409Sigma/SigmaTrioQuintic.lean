import SigmaTrioEnrich

/-! Any sufficiently late quintic return gives many blocks with recurrent products of three distinct primes. -/

namespace SigmaTrio
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaQuarticMark (Step Start)
variable {q r y t c w : ℕ}

theorem endpoint : ∃ K : ℕ,∀ k≥ K,∃ T : ℕ,∀ H≥ T,∀ x : ℕ → ℕ,Chain x →
    ∀ b n : ℕ,b+H^(k+3)≤ n → x n≤ H*(H^(k+3))^5 →
    Many (H^k) (H^(k+16)) H x b n := by
  obtain ⟨d,_,w⟩ := SigmaQuarticMark.sparse
  obtain ⟨L,g⟩ := eventually_atTop.mp w
  refine ⟨max 8 (16*d),fun k p => ?_⟩
  obtain ⟨t,y⟩ := SigmaHeavy.endpoint k (by omega)
  refine ⟨max t (max 3 (max L (2^(d+1)))),fun H h x s b n z u => ?_⟩
  have v : H≤ H^k := Nat.le_self_pow (by omega) _
  obtain ⟨W,q,i⟩ := g (H^k) (by omega)
  apply enrich s (by omega) _ i (small_list W (by omega) q) (y H (by omega) x s b n z u)
  · apply u.trans
    rw [←pow_mul,←pow_succ',←pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right (by omega)
  rw [Nat.add_mul,Nat.mul_succ]
  omega

open SigmaHeavy (radius from_end)

theorem quintic : ∃ K : ℕ,∀ k≥ K,∀ C : ℕ,∃ N : ℕ,∀ n≥ N,∀ x : ℕ → ℕ,
    Chain x → x n ≤ C*n^5 →
      let H := radius k n
      Many (H^k) (H^(k+16)) H x (n-H^(k+3)) n := by
  obtain ⟨D,d⟩ := endpoint
  refine ⟨D,fun k p C => ?_⟩
  obtain ⟨T,t⟩ := d k p
  let K := max (max 1 T) (C*2^((k+3)*5))
  refine ⟨K^(k+3),fun n z x s w => ?_⟩
  let H := radius k n
  have h : K≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr z
  have b : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  unfold K at h
  exact t H (by omega) x s _ _ (Nat.sub_add_cancel b).le
    (from_end k (by omega) (by omega) u w)

#print axioms endpoint
#print axioms quintic
end
end SigmaTrio
