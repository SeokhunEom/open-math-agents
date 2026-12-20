import SigmaCrossHitting

/-! Every interval below the quintic cap contains a group with bounded relative growth. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

lemma stretch {x : ℕ → ℕ} (p : 0 < x b) (t : x (b+size N*L) ≤ N^5) :
    ∃ i < size N,x (b+(i+1)*L)<256*x (b+i*L) := by
  by_contra! f
  have g (i : ℕ) (u : i ≤ size N) : 2^i ≤ x (b+i*L) := by
    induction i with
    | zero => simpa using (show 1 ≤ x b from p)
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul (by decide : 2≤256) (ih (by omega))).trans (f i u)
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N^5)).not_ge
    ((g _ le_rfl).trans t)

lemma spread {P : ℕ → Prop} (s : ∀ i∈S,∃ j<L,P (b+i*L+j)) (g : S⊆range J) :
    ∃ U : Finset ℕ,U.card=S.card ∧ ∀ j∈U,b≤j ∧ j<b+J*L ∧ P j := by
  choose! f a h using s
  let w (i : ℕ) := b+i*L+f i
  have u (i : ℕ) (v : i∈S) (r : ℕ) (t : i<r) : w i < b+r*L := by
    have y := Nat.mul_le_mul_right L t
    rw [Nat.succ_mul] at y
    have j := a i v
    unfold w
    omega
  refine ⟨S.image w,card_image_of_injOn ?_,?_⟩
  · intro i k j l e
    have p := u i k j
    have q := u j l i
    change w i=w j at e
    unfold w at e p q
    omega
  intro j z
  obtain ⟨i,y,rfl⟩ := mem_image.mp z
  exact ⟨by unfold w; omega,u i y J (mem_range.mp (g y)),h i y⟩

#print axioms stretch
#print axioms spread
end
end SigmaCrossGrowth
