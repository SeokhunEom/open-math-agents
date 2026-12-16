import SigmaPowerScale

/-! Any obstruction to the fixed power lower bound descends to a smaller index with the same obstruction. -/

namespace SigmaPowerGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaPowerFamily (Bound)
open SigmaSupercubic (eight)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {D C N M b j K d n : ℕ}

lemma scale (p : 0<D) (h : j ≤ 4*b) : j^(3*D+1) ≤ 256^D * b^(3*D+1) := by
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow,show (256:ℕ)=4^4 by decide,←pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

lemma descend (p : 0<D) (g : M^(3*D+1) ≤ K) (h : ∀ j, 1 < x j)
    (s : ∀ j ≥ M, K*x j^D ≤ j^(3*D+1) → ∃ b < j, j ≤ 4*b ∧ 256*x b ≤ x j) :
    ∀ j, j^(3*D+1) < K*x j^D := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases y : j<M
    · exact (Nat.pow_lt_pow_left y (by omega : 3*D+1≠0)).trans_le
        (g.trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.zero_lt_of_lt (h j)) D)))
    by_contra! z
    obtain ⟨b,t,a,v⟩ := s j (by omega) z
    have u := (scale p a).trans_lt (Nat.mul_lt_mul_of_pos_left (ih b t) (by positivity))
    rw [mul_left_comm,←mul_pow] at u
    exact u.not_ge ((Nat.mul_le_mul_left K (Nat.pow_le_pow_left v D)).trans z)

theorem growth : ∃ D K : ℕ,0<D ∧ 0<K ∧ ∀ {x : ℕ → ℕ},Chain x →
    (∀ i, ¬Squarefree (x i)) → ∀ j, j^(3*D+1)<K*x j^D := by
  obtain ⟨d,T,p,t⟩ := SigmaPowerFamily.uniform 1
  let D := 2*d
  let M := 4096*(T+2^D+3)
  let L := M+8192
  have r : 0<D := by unfold D;positivity
  have f : 8192≤L := by unfold L;omega
  have a : 0<L := by omega
  refine ⟨D,L^(3*D+1),r,by positivity,?_⟩
  intro x s ns
  apply descend (M:=M) r (Nat.pow_le_pow_left (Nat.le_add_right M 8192) _) s.gt
  intro j hj z
  let N := j/4096
  have big : T+2^D+3 ≤ N := by unfold N;unfold M at hj;omega
  have pos : (0:ℕ)<2^D := by positivity
  have lt : 2048*N < j := by unfold N;omega
  have le : j ≤ 8192*N := by unfold N;omega
  have low : x j^D ≤ N^(3*D+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<L^(3*D+1) by positivity)
    rw [←mul_pow]
    exact z.trans (Nat.pow_le_pow_left (le.trans (Nat.mul_le_mul_right N f)) _)
  obtain ⟨C,v,h,u⟩ := box p (n:=N) (show 2^D≤N by omega)
  have b : C≤N := (Nat.le_self_pow p.ne' C).trans h
  have m := s.inc.monotone (show 4096*N≤j from Nat.mul_div_le _ _)
  exact ⟨2048*N,lt,by omega,(doubling s ns (by omega) b (t N (by omega) C v h)
    (m.trans (u (x j) low))).trans m⟩

#print axioms scale
#print axioms descend
#print axioms growth
end
end SigmaPowerGrowth
