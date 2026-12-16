import SigmaTrackGrowthLower
import SigmaTrackGrowthSaving

/-! The unitary-divisor branch without a squarefree iterate forces every exponent below twenty-eight ninths. -/

namespace SigmaTrackGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r : ℕ} {V : Finset ℕ}

theorem orbit :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j, j^28 < (K*size j)^28*((fun m : ℕ => σ 1 m - 1)^[j] n)^9 := by
  obtain ⟨K,p,t⟩ := growth
  refine ⟨K,p,?_⟩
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


theorem eventual {d : ℕ} (p : 0 < d) :
    ∃ J : ℕ, ∀ n : ℕ,1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j ≥ J, j^(28*d-1) < ((fun m : ℕ => σ 1 m - 1)^[j] n)^(9*d) := by
  obtain ⟨K,_,h⟩ := orbit
  obtain ⟨J,t⟩ := eventually_atTop.mp (saving K (28*d))
  refine ⟨J,?_⟩
  intro n a b
  exact (h n a b).imp_right fun g j u => trim p (g j) (t j u)

theorem subsequence {n : ℕ} (hn : 1 < n)
    (allowed : ∀ i,Allowed ((fun m : ℕ => σ 1 m - 1)^[i] n))
    {d : ℕ} (p : 0 < d)
    (low : ∀ J : ℕ,∃ j ≥ J,((fun m : ℕ => σ 1 m - 1)^[j] n)^(9*d) ≤ j^(28*d-1)) :
    ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n) := by
  obtain ⟨J,g⟩ := eventual p
  obtain ⟨j,e,l⟩ := low J
  exact (g n hn allowed).resolve_right fun h => l.not_gt (h j e)

#print axioms orbit
#print axioms eventual
#print axioms subsequence
end
end SigmaTrackGrowth
