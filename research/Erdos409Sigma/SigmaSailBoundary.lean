import SigmaSailPopulation

/-! At a quintic return, many different starting positions admit a run beginning with a balanced triple. -/

namespace SigmaSail
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (step_formula)
open SigmaHeavy (Balanced Simple Rough Patch)
open SigmaTrio (Distinct Fourth)
open SigmaQuota (degree)
variable {a q r t y c n M H w i j k b d B L : ℕ} {x : ℕ → ℕ}
open SigmaHeavy (radius from_end orbit counterexample)
variable {C : ℕ}

lemma height (k : ℕ) (e : 8≤ k) (h : 0< H) (d : C*2^((k+3)*5)≤ H)
    (u : n<(H+1)^(k+3)) (w : x n≤ C*n^5) : x n≤(H^k)^7 := by
  apply (from_end k d h u w).trans
  rw [←pow_mul,←pow_succ',←pow_mul]
  exact Nat.pow_le_pow_right h (by omega)

lemma sizes (k : ℕ) (g : 16*degree≤ k) (h : 0< H) :
    (H^(k+16))^degree≤(H^k)^(degree+1) := by
  rw [←pow_mul,←pow_mul]
  apply Nat.pow_le_pow_right h
  rw [Nat.add_mul,Nat.mul_succ]
  omega

theorem many : ∃ K : ℕ,∀ k≥ K,∀ C : ℕ,∃ L : ℕ,∀ n≥ L,∀ x : ℕ → ℕ,
    Chain x → x n≤ C*n^5 →
      let H := radius k n
      H^k<2*(starts (H^k) (H^(k+16)) H x n).card := by
  obtain ⟨D,g⟩ := SigmaTrio.quintic
  refine ⟨max D (max 8 (16*degree)),fun k e C => ?_⟩
  obtain ⟨T,b⟩ := g k (by omega) C
  let W := max 256 (C*2^((k+3)*5))
  refine ⟨max T (W^(k+3)),fun n w x s u => ?_⟩
  let H := radius k n
  have f : W≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr (by omega)
  have z : n < (H+1)^(k+3) :=
    lt_of_not_ge fun t => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr t)
  unfold W at f
  apply count s _ (sizes k (by omega) (by omega : 0< H)) (by omega)
    (b n (by omega) x s u) (height k (by omega) (by omega) (by omega) z u)
  exact le_trans (by omega : 256≤ H) (Nat.le_self_pow (by omega) _)

#print axioms height
#print axioms sizes
#print axioms many
end
end SigmaSail
