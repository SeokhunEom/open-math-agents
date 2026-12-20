import SigmaQuintGrowth

/-! Growth at twice the denominator absorbs any fixed multiplicative constant, uniformly in the starting value. -/

namespace SigmaQuint
noncomputable section
open Filter Finset
open scoped Classical
variable {n x b d k : ℕ} {u : Ultrafilter ℕ} {N J : ℕ → ℕ}
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {C : ℕ}

def Conclusion (d C : ℕ) :=
    ∃ T : ℕ,∀ n : ℕ,1< n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥ T,C*j^(5*d-1) < ((fun m : ℕ => σ 1 m - 1)^[j] n)^d

theorem amplify (a : 0 < d) (h : Growth (d*2)) (C : ℕ) : Conclusion d C := by
  obtain ⟨T,t⟩ := h
  refine ⟨max T (C^2),?_⟩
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
  intro j g
  have e := t j (le_of_max_le_left g) x ⟨pos,st,allowed,comp,mono⟩ ns
  change C*j^(5*d-1) < x j^d
  apply (Nat.pow_lt_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow,←pow_mul,←pow_mul]
  apply (Nat.mul_le_mul_right _ (le_of_max_le_right g)).trans_lt
  rw [←pow_succ',show (5*d-1)*2+1=5*(d*2)-1 by omega]
  exact e

#print axioms amplify
end
end SigmaQuint
