import SigmaLogGrowth

/-! A common cubic times logarithm lower bound for all counterexamples to R2.H2. -/

namespace SigmaLogGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaCubicFamily (Bound)
open SigmaLogUniform (log_scale)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {D C N M b j K : ℕ}

theorem descend (p : ∀ j, 1 < x j) (h : Gain K M x) :
    ∀ j, K*x j ≤ weight j → j^4 ≤ M^4*x j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro low
    by_cases small : j < M
    · exact (Nat.pow_le_pow_left small.le 4).trans (Nat.le_mul_of_pos_right _ (by have := p j; omega))
    obtain ⟨b,lt,bp,le,g⟩ := h j (by omega) low
    have w : K*x b ≤ weight b := by
      have u := scale (by omega : 2≤ b) (by omega : 0< j) le bp
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0<256)
      rw [mul_left_comm]
      exact ((Nat.mul_le_mul_left K g).trans low).trans u
    calc
      _ ≤ (4*b)^4 := Nat.pow_le_pow_left le 4
      _ = 256*b^4 := by ring
      _ ≤ 256*(M^4*x b) := Nat.mul_le_mul_left _ (ih b lt w)
      _ = M^4*(256*x b) := by ring
      _ ≤ M^4*x j := Nat.mul_le_mul_left _ g

theorem growth : ∃ K J, 0< K ∧ ∀ {x : ℕ → ℕ}, Chain x →
    (∀ i, ¬ Squarefree (x i)) → ∀ j≥ J, weight j < K*x j := by
  obtain ⟨K,M,p,g⟩ := amplify
  obtain ⟨B,b⟩ := eventually_atTop.1 (SigmaLogUniform.sublinear (M^4))
  refine ⟨K,B+1,p,?_⟩
  intro x s ns j hj
  by_contra! low
  have q := (Nat.le_mul_of_pos_left _ p).trans low
  have a := (descend s.gt (g s ns) j low).trans (Nat.mul_le_mul_left (M^4) q)
  unfold weight at a
  rw [pow_succ',mul_comm (j^3),←Nat.mul_assoc] at a
  exact (b j (by omega)).not_ge (Nat.le_of_mul_le_mul_right a (pow_pos (by omega) 3))

theorem orbit :
    ∃ K J : ℕ, 0 < K ∧ ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j ≥ J, j^3*Nat.log 2 j < K*(fun m : ℕ => σ 1 m - 1)^[j] n := by
  obtain ⟨K,J,p,t⟩ := growth
  refine ⟨K,J,p,?_⟩
  intro n hn allowed
  apply or_iff_not_imp_left.mpr
  intro miss
  push Not at miss
  let x (i : ℕ) := (fun m : ℕ => σ 1 m - 1)^[i] n
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' _ _ _
  have ns (i : ℕ) : ¬Squarefree (x i) := miss i
  have comp (i : ℕ) : ¬(x i).Prime := fun p => ns i p.squarefree
  have pos (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (comp i))
  have mono : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (pos i) (comp i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (by have := pos i; omega : x i≠0))]
  exact t (x:=x) ⟨pos,st,allowed,comp,mono⟩ ns

theorem subsequence {n : ℕ} (hn : 1 < n)
    (allowed : ∀ i, Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (low : ∀ K J : ℕ, 0 < K → ∃ j ≥ J, K*(fun m : ℕ => σ 1 m - 1)^[j] n ≤ j^3*Nat.log 2 j) :
    ∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨K,J,p,g⟩ := orbit
  obtain ⟨j,e,l⟩ := low K J p
  exact (g n hn allowed).resolve_right fun h => l.not_gt (h j e)

#print axioms descend
#print axioms growth
#print axioms orbit
#print axioms subsequence
end
end SigmaLogGrowth
