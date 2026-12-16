import SigmaPowerFamily

/-! Fit a height of exponent just above three into the range of the uniform count, then apply it to disjoint blocks of eight steps. -/

namespace SigmaPowerGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaPowerFamily (Bound)
open SigmaSupercubic (eight)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {D C N M b j K d n : ℕ}

lemma box {n d : ℕ} (p : 0<d) (l : 2^(2*d) ≤ n) :
    ∃ b,0<b ∧ b^d ≤ n ∧ ∀ x : ℕ,x^(2*d) ≤ n^(3*(2*d)+1) → x ≤ b*n^3 := by
  have hn : 0<n := lt_of_lt_of_le (by positivity) l
  let f (t : ℕ) := t^(2*d) ≤ n
  let v := Nat.findGreatest f n
  have fv : v^(2*d) ≤ n :=
    Nat.findGreatest_spec (P:=f) (show 1 ≤ n from hn) (by simpa [f] using (show 1 ≤ n from hn))
  have vp : 1 ≤ v :=
    Nat.le_findGreatest (P:=f) (show 1 ≤ n from hn) (by simpa [f] using (show 1 ≤ n from hn))
  have u : (2*v)^d ≤ n := by
    have h : ((2*v)^d)^2 ≤ n^2 := by
      rw [←pow_mul,Nat.mul_comm d 2,mul_pow,sq n]
      exact Nat.mul_le_mul l fv
    exact le_of_not_gt fun t => h.not_gt (Nat.pow_lt_pow_left t (by decide))
  refine ⟨2*v,by omega,u,?_⟩
  intro x h
  have y : (x/n^3)^(2*d) ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(n^3)^(2*d) by positivity)
    rw [←mul_pow]
    apply (Nat.pow_le_pow_left (Nat.mul_div_le x (n^3)) _).trans
    rwa [pow_succ n (3*(2*d)),pow_mul n 3] at h
  have z : x/n^3 ≤ v := Nat.le_findGreatest (P:=f)
    ((Nat.le_self_pow (by omega : 2*d ≠ 0) _).trans y) y
  have h' : x < (x/n^3+1)*n^3 :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<n^3)).1 (Nat.lt_succ_self _)
  exact h'.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem doubling (s : Chain x) (ns : ∀ i, ¬ Squarefree (x i))
    (p : 3 ≤ N) (q : C ≤ N) (h : SigmaPowerFamily.Bound C 1 N)
    (cap : x (4096*N) ≤ C*N^3) : 256*x (2048*N) ≤ x (4096*N) := by
  let t (i : ℕ) := 2048*N+8*i
  let y (i : ℕ) := x (t i)
  have ym : Monotone y := fun _ _ g => s.inc.monotone (by unfold t; omega)
  let P (i : ℕ) := N*(y (i+1)-y i)< x (2048*N)
  let S := (range (256*N)).filter P
  have ir (i : ℕ) (hi : i∈S) : t i + 8 ≤ 4096*N := by
    have := mem_range.mp (mem_filter.mp hi).1
    unfold t
    omega
  have lim : C*N^3 ≤ N^5 := by
    have a := Nat.mul_le_mul_right (N^3) q
    rw [←pow_succ'] at a
    exact a.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have sc : S.card < N := by
    have r : 1*S.card < N := by
      apply SigmaPowerFamily.segment h (by omega) s.inc (t:=t)
      · intro i j e
        unfold t at e
        omega
      · exact fun i hi => (s.inc.monotone (by have := ir i hi; omega)).trans cap
      intro i hi
      apply eight s ns p (((s.inc.monotone (ir i hi)).trans cap).trans lim)
      have a := (mem_filter.mp hi).2
      change N*(x (2048*N+8*(i+1))-x (t i))< x (2048*N) at a
      rw [Nat.mul_succ,←Nat.add_assoc] at a
      exact a.trans_le (s.inc.monotone (Nat.le_add_right _ _))
    simpa using r
  let U := (range (256*N)).filter (fun j => ¬ P j)
  have c : S.card+U.card=256*N :=
    (card_filter_add_card_filter_not (s:=range (256*N)) P).trans (card_range _)
  have lower : ∑ _i ∈ U, x (2048*N) ≤ ∑ i ∈ U, N*(y (i+1)-y i) :=
    sum_le_sum fun i hi => le_of_not_gt (mem_filter.mp hi).2
  rw [sum_const,smul_eq_mul] at lower
  have a := (Nat.mul_le_mul_right _ (show N*255 ≤ U.card by omega)).trans
    (lower.trans (sum_le_sum_of_subset (filter_subset _ (range (256*N)))))
  rw [←Finset.mul_sum,sum_range_tsub ym,Nat.mul_assoc] at a
  have l := Nat.le_of_mul_le_mul_left a (by omega : 0< N)
  change 255*x (2048*N) ≤ x (2048*N+8*(256*N))-x (2048*N+8*0) at l
  rw [show 2048*N+8*(256*N)=4096*N by omega,Nat.mul_zero,Nat.add_zero] at l
  have := s.inc.monotone (show 2048*N ≤ 4096*N by omega)
  omega

#print axioms box
#print axioms doubling
end
end SigmaPowerGrowth
