import SigmaCrossGrowthMany

/-! Any interval of order N times the square of a logarithm contains a suitable group. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

abbrev span (K N : ℕ) := K*N*(size N)^2

lemma space (C N : ℕ) :
    size N*chunk N (C*size N) ≤ span (512*(4*C+6)) N := by
  have h : length (C*size N)≤(4*C+6)*size N := by
    unfold length
    rw [add_mul,mul_assoc]
    have p : 0 < size N := Nat.succ_pos _
    omega
  apply (Nat.mul_le_mul_left (size N) (Nat.mul_le_mul_left (256*(2*N)) h)).trans
  exact le_of_eq (by unfold span;ring)

lemma interval (s : Chain x) (ns : ∀ i,¬Squarefree (x i)) (p : 3≤N)
    (g : V.card < N) (w : Hits α β N M V) (h : size N * chunk N M ≤ L)
    (t : x (b+L)≤N^5) :
    ∃ U : Finset ℕ,N<U.card ∧ ∀ j∈U,b≤j ∧ j<b+L ∧ Heavy α β N x j := by
  obtain ⟨i,u,k⟩ := stretch (L:=chunk N M) (b:=b) (N:=N)
    (show 0<x b from lt_trans (by decide) (s.gt b))
    ((s.inc.monotone (Nat.add_le_add_left h b)).trans t)
  have r : b+i*chunk N M+chunk N M ≤ b+L := by
    rw [add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ u).trans h) _
  rw [Nat.succ_mul,←add_assoc] at k
  obtain ⟨U,f,l⟩ := numerous s ns p g w ((s.inc.monotone r).trans t) k
  refine ⟨U,f,fun j e => ?_⟩
  obtain ⟨a,y,z⟩ := l j e
  exact ⟨(Nat.le_add_right _ _).trans a,y.trans_le r,z⟩

#print axioms space
#print axioms interval
end
end SigmaCrossGrowth
