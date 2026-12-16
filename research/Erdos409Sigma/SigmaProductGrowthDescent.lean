import SigmaSeriesLength

/-! Scale selection and descent for every rational exponent up to four. -/

namespace SigmaProductGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}

lemma choose (g₀ : 0 < γ) (p : 0 < L) (d : 3 ≤ T) (h : 1024*L*T ≤ K)
    (u : 1 < a) (b : K^γ*a^β ≤ j^γ) :
    ∃ N,T ≤ N ∧ N ≤ j ∧ a^β ≤ N^γ ∧
      ∃ i < j,j ≤ 4*i ∧ i+256*N*L ≤ j := by
  have g : K ≤ j :=
    (Nat.pow_le_pow_iff_left (g₀.ne')).mp
      ((Nat.le_mul_of_pos_right _ (show 0 < a^β by positivity)).trans b)
  let N := j/(512*L)
  have lp : 0 < 512*L := by positivity
  have t : T ≤ N := by
    apply (Nat.le_div_iff_mul_le lp).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right T (Nat.mul_le_mul_right L (by decide : 512≤1024))).trans (h.trans g)
  have v : 0 < N := by omega
  have x : 512*L*N ≤ j := Nat.mul_div_le _ _
  have y : j ≤ 1024*L*N := by
    have r : j < (N+1)*(512*L) := (Nat.div_lt_iff_lt_mul lp).mp (Nat.lt_succ_self _)
    apply r.le.trans
    apply (Nat.mul_le_mul_right _ (show N+1 ≤ 2*N by omega)).trans
    exact le_of_eq (by ring)
  refine ⟨N,t,Nat.div_le_self _ _,?_,256*N*L,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < K^γ by
      have pt : 0 < T := by omega
      exact pow_pos (lt_of_lt_of_le (by positivity : 0 < 1024*L*T) h) _)
    rw [←mul_pow]
    exact b.trans (Nat.pow_le_pow_left
      (y.trans (Nat.mul_le_mul_right N ((Nat.le_mul_of_pos_right _ (by omega : 0 < T)).trans h))) _)
  · have : 0 < N*L := by positivity
    nlinarith
  · exact y.trans_eq (by ring)
  exact le_trans (le_of_eq (by ring)) x

lemma descend (p : γ ≤ 4*β) (g : ∀ j ≤ J,K^γ*x j^β ≤ j^γ → ∃ b < j,j ≤ 4*b ∧ 256*x b ≤ x j) :
    ∀ j ≤ J,j^γ < K^γ*x j^β := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro r
    by_contra! z
    obtain ⟨b,m,h,w⟩ := g j r z
    have e : j^γ ≤ 256^β*b^γ :=
      (Nat.pow_le_pow_left h _).trans (by rw [mul_pow];exact Nat.mul_le_mul_right _ (by
        rw [show (256:ℕ)=4^4 by decide,←pow_mul]
        exact Nat.pow_le_pow_right (by decide) p))
    have y := e.trans_lt (Nat.mul_lt_mul_of_pos_left (ih b m (m.le.trans r)) (by positivity))
    rw [mul_left_comm,←mul_pow] at y
    exact y.not_ge ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)).trans z)

#print axioms choose
#print axioms descend
end
end SigmaProductGrowth
