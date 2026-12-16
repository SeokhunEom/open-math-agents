import SigmaHashFraction

/-! A finite inverse sieve for bounded height integer points. Sparsity against moving hypersurfaces forces a prime with many light residue cells. -/

namespace SigmaSieveHash
noncomputable section
open Finset Filter Real
open scoped Classical
variable {k m n D : ℕ}
variable {R I : Type} [Fintype I] {K p B C M : ℕ}
open SigmaHash SigmaPaint MvPolynomial
variable {H : Type} [Fintype H] {P : Finset ℕ} {E : ℕ}

theorem inverse [Nonempty I] (x : I → H → ℕ) (xi : Function.Injective x)
    (u : ∀ i j,x i j ≤ B^E) (hb : 1 < B) (hd : 0 < D)
    (hc : (D+1)^Fintype.card H ≤ B) (a : Large P B)
    (r : ∀ p ∈ P, 2*K*p ≤ Fintype.card I)
    (w : 1 ≤ (C:ℝ)*∑ p ∈ P,(p:ℝ)⁻¹)
    (t : ℕ) (ht : 0 < t) (z : 16*C*K*(scale H E*D) ≤ t)
    (v : scale H E*t < (D+1)^Fintype.card H)
    (small : 4*C*(t*E) ≤ B)
    (s : Sparse x D (16*C*K*E+1)) :
    ∃ p ∈ P, Fintype.card I ≤ 2*(good (residue p x) K p).card := by
  by_contra! g
  have j := few hb a x xi u
  obtain ⟨A,l,e⟩ := greedy j (by omega) w
    (fun p hp => ⟨(a p hp).2.le,r p hp⟩) (fun p hp => (g p hp).not_ge) small
  obtain ⟨q,b,n,y⟩ := force x u hb hd hc a A
    ((Nat.mul_le_mul_left _ l).trans_lt v)
  have m := fraction _ (fun i => aeval (point (x i)) q = 0) ht e
    (fun i => (marks_le j A i).trans (Nat.mul_le_mul_right E l)) z y
  have f := s q b n
  rw [add_mul,one_mul] at f
  have t : 0 < Fintype.card I := Fintype.card_pos
  by_cases c : (univ.filter fun i => aeval (point (x i)) q = 0).card = 0
  · rw [c,mul_zero] at m
    omega
  omega

#print axioms inverse
end
end SigmaSieveHash
