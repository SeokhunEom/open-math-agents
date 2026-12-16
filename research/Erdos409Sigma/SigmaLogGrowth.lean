import SigmaLogFamily
import SigmaLogUniform

/-! At large indices the lower bound contains a logarithmic factor. -/

namespace SigmaLogGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaCubicFamily (Bound)
open SigmaLogUniform (log_scale)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {D C N M b j K : ℕ}

theorem density (k : ℕ) :
    ∃ D M : ℕ, 0 < D ∧ ∀ m ≥ M, ∀ c : ℕ, 0 < c → D*c ≤ Nat.log 2 m → Bound c k m :=
  SigmaLogUniform.uniform (P:=fun m c => Bound c k m) fun _ h => SigmaLogFamily.count h k

def weight (j : ℕ) := j^3 * Nat.log 2 j

lemma scale {R : ℕ} (p : 2≤ N) (g : 0< j) (h : j≤ R*N) (r : R≤ N) :
    weight j ≤ (4*R^3)*weight N := by
  have q : j≤ N^2 := h.trans (by rw [sq];exact Nat.mul_le_mul_right _ r)
  unfold weight
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left h 3) (log_scale p g q)).trans
  exact le_of_eq (by ring)

lemma upper (d : 0< D) (h : 2^D ≤ N) (w : 8192 ≤ N)
    (low : (8*8192^3*D)*x j ≤ weight j)
    (p : 0< j) (u : j ≤ 8192*N) :
    ∃ C : ℕ, 0< C ∧ D*C ≤ Nat.log 2 N ∧ C ≤ N ∧ x j ≤ C*N^3 := by
  let a := Nat.log 2 N
  let c := a/D
  have e : D ≤ a := Nat.le_log_of_pow_le (by decide) h
  have k : 0< c := Nat.div_pos e d
  have f : D*c ≤ a := Nat.mul_div_le _ _
  have b : a ≤ 2*(D*c) := by
    have i : a%D < D := Nat.mod_lt _ d
    have y := Nat.mod_add_div a D
    change a%D+D*c=a at y
    have := Nat.le_mul_of_pos_right D k
    omega
  have v : a ≤ N := by
    have t := Nat.pow_log_le_self 2 (by omega : N≠0)
    exact (show a < 2^a from Nat.lt_two_pow_self).le.trans t
  refine ⟨c,k,f,(Nat.le_mul_of_pos_left _ d).trans (f.trans v),?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<8*8192^3*D)
  apply (low.trans (scale (by omega) p u w)).trans
  exact (Nat.mul_le_mul_left (4*8192^3) (Nat.mul_le_mul_left (N^3) b)).trans (le_of_eq (by ring))

def Gain (K M : ℕ) (x : ℕ → ℕ) :=
  ∀ j ≥ M, K*x j ≤ weight j → ∃ b < j, 4≤ b ∧ j ≤ 4*b ∧ 256*x b ≤ x j

theorem amplify : ∃ K M, 0< K ∧ ∀ {x : ℕ → ℕ}, Chain x →
    (∀ i, ¬ Squarefree (x i)) → Gain K M x := by
  obtain ⟨D,U,d,t⟩ := density 1
  refine ⟨8*8192^3*D,4096*(U+2^D+8192),by positivity,?_⟩
  intro x s ns j hj low
  let N := j/4096
  have big : U+2^D+8192 ≤ N := by unfold N; omega
  have powPos : (0:ℕ) < 2^D := by positivity
  have lt : 2048*N < j := by unfold N; omega
  have le : j ≤ 8192*N := by unfold N; omega
  obtain ⟨C,p,h,b,a⟩ := upper d (by omega) (by omega) low (by omega) le
  have r : 4096*N≤ j := Nat.mul_div_le _ _
  refine ⟨2048*N,lt,by omega,by omega,?_⟩
  exact (SigmaSupercubic.doubling s ns (by omega) b (t N (by omega) C p h)
    ((s.inc.monotone r).trans a)).trans (s.inc.monotone r)

#print axioms density
#print axioms scale
#print axioms upper
#print axioms amplify
end
end SigmaLogGrowth
