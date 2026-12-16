import SigmaPowerGrowth

/-! A fixed positive improvement in the growth exponent for every counterexample to the unitary-divisor branch of the sigma termination problem. -/

namespace SigmaPowerGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaPowerFamily (Bound)
open SigmaSupercubic (eight)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {D C N M b j K d n : ℕ}

theorem orbit :
    ∃ D K : ℕ, 0 < D ∧ 0 < K ∧ ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j, j^(3*D+1) < K*((fun m : ℕ => σ 1 m - 1)^[j] n)^D := by
  obtain ⟨D,K,d,p,t⟩ := growth
  refine ⟨D,K,d,p,?_⟩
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


theorem eventual :
    ∃ d J : ℕ, 0<d ∧ ∀ n : ℕ,1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j ≥ J, j^(3*d+1) < ((fun m : ℕ => σ 1 m - 1)^[j] n)^d := by
  obtain ⟨D,K,d,p,t⟩ := orbit
  refine ⟨2*D,K^2,by positivity,?_⟩
  intro n hn allowed
  refine (t n hn allowed).imp_right ?_
  intro h j hj
  let x := (fun m : ℕ => σ 1 m - 1)^[j] n
  have w : (j^(3*D+1))^2 < (K*x^D)^2 := Nat.pow_lt_pow_left (h j) (by decide)
  rw [←pow_mul,mul_pow,←pow_mul,Nat.mul_comm D 2,
    show (3*D+1)*2=3*(2*D)+1+1 by omega,pow_succ j] at w
  have a : 0<j := lt_of_lt_of_le (by positivity) hj
  exact Nat.lt_of_mul_lt_mul_right (w.trans_le
    ((Nat.mul_le_mul_right _ hj).trans_eq (Nat.mul_comm _ _)))

theorem subsequence {n : ℕ} (hn : 1 < n)
    (allowed : ∀ i, Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    (low : ∀ d J : ℕ, 0<d → ∃ j ≥ J, ((fun m : ℕ => σ 1 m - 1)^[j] n)^d ≤ j^(3*d+1)) :
    ∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨d,J,p,g⟩ := eventual
  obtain ⟨j,e,l⟩ := low d J p
  exact (g n hn allowed).resolve_right fun h => l.not_gt (h j e)

#print axioms orbit
#print axioms eventual
#print axioms subsequence
end
end SigmaPowerGrowth
