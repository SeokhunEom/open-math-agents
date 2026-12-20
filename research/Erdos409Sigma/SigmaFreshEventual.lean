import SigmaFreshGrowth

/-! A missing squarefree iterate forces growth strictly above the quartic exponent with a uniform positive gap. -/

namespace SigmaFresh
noncomputable section
open Filter Finset SigmaDense SigmaLookup SigmaRange
open SigmaTables (Broad plain)
open scoped Classical
variable {u : Ultrafilter ℕ} {N M J p a q b r H y : ℕ → ℕ} {d k n m j i C s : ℕ}
variable {I X : Type} {c : ℕ → I} {P : ℕ → Prop}
open SigmaGaps (Population first pos cut)
open SigmaRewind (Series)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {X₀ A Q : ℕ → ℕ → ℕ} {a₁ q₁ x x' : ℕ}

theorem eventual :
    ∃ D : ℕ,0<D ∧ ∀ C : ℕ,∃ T : ℕ,∀ n : ℕ,1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥T,C*j^(4*D+1) < ((fun m : ℕ => σ 1 m - 1)^[j] n)^D := by
  obtain ⟨k,T,t⟩ := growth
  refine ⟨(k+1)*2,by omega,fun C => ⟨max T C,?_⟩⟩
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
  apply (Nat.mul_le_mul_right _ (le_of_max_le_right g)).trans_lt
  rw [←pow_succ',show 4*((k+1)*2)+1+1=(4*(k+1)+1)*2 by omega,pow_mul,pow_mul (x j)]
  exact Nat.pow_lt_pow_left e (by decide)

#print axioms eventual
end
end SigmaFresh
