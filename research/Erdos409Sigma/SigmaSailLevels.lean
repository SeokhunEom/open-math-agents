import SigmaSailBoundary

/-! Choose successively larger levels with arbitrarily narrow height bands around the fifth-power threshold. -/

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

def Returns (x : ℕ → ℕ) :=
  ∀ d : ℕ,0< d → ∀ L : ℕ,∃ n≥ L,x n^d≤ n^(5*d+1)

def Level (x : ℕ → ℕ) (M H k n : ℕ) :=
  M=H^k ∧ M<2*(starts M (H^(k+16)) H x n).card

lemma bracket {n H : ℕ} (k : ℕ) (u : 0<k) (z : 2^(10*k+1)≤ H)
    (d : n<(H+1)^k) (e : x n^(2*k)≤ n^(5*(2*k)+1)) :
    x n≤ H*(H^k)^5 := by
  have hp : 1≤ H := le_trans (one_le_pow₀ (by decide : 1≤(2:ℕ))) z
  apply le_of_pow_le_pow_left₀ (by omega : 2*k≠0) (Nat.zero_le _)
  have v : n≤(2*H)^k := d.le.trans (Nat.pow_le_pow_left (by omega) _)
  apply (e.trans (Nat.pow_le_pow_left v _)).trans
  rw [←pow_mul,mul_pow,show k*(5*(2*k)+1)=(10*k+1)*k by ring,
    pow_mul (2:ℕ)]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z k)).trans
  rw [←pow_add,mul_pow,←pow_mul,←pow_mul,←pow_add]
  apply le_of_eq
  apply congrArg (fun j : ℕ => H^j)
  ring

lemma level (s : Chain x) (r : Returns x) (L : ℕ) :
    ∃ M H k n,L< M ∧ L< H ∧ L< k ∧ Level x M H k n := by
  obtain ⟨D,t⟩ := SigmaTrio.endpoint
  let k := max (L+1) (max D (max 8 (16*degree)))
  have e : L< k ∧ D≤ k ∧ 8≤ k ∧ 16*degree≤ k := by unfold k;omega
  obtain ⟨T,h⟩ := t k e.2.1
  let W := max (max (L+1) 256) (max T (2^(10*(k+3)+1)))
  obtain ⟨n,w,v⟩ := r (2*(k+3)) (by omega) (W^(k+3))
  let H := radius k n
  have f : W≤ H := (Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr w
  have u : n < (H+1)^(k+3) :=
    lt_of_not_ge fun e => Nat.not_succ_le_self H ((Nat.le_nthRoot_iff (by omega : k+3≠0)).mpr e)
  have g : H^(k+3)≤ n := Nat.pow_nthRoot_le (.inl (by omega : k+3≠0))
  unfold W at f
  have p := bracket (k+3) (by omega) (by omega : 2^(10*(k+3)+1)≤ H) u v
  have m := h H (by omega) x s _ _ (Nat.sub_add_cancel g).le p
  have bh : H≤ H^k := Nat.le_self_pow (by omega) _
  refine ⟨H^k,H,k,n,by omega,by omega,e.1,rfl,?_⟩
  apply count s (by omega) (sizes k e.2.2.2 (by omega)) (by omega) m
  apply p.trans
  rw [←pow_mul,←pow_succ',←pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by omega)

#print axioms Returns
#print axioms Level
#print axioms bracket
#print axioms level
end
end SigmaSail
