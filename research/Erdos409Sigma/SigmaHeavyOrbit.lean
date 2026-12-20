import SigmaHeavyQuintic

/-! In the absence of a squarefree iterate every late return to a quintic height bound forces many balanced blocks. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

abbrev orbit (n : ℕ) (i : ℕ) := (fun m : ℕ => σ 1 m - 1)^[i] n

lemma counterexample (hn : 1< n) (allowed : ∀ i,Allowed (orbit n i))
    (miss : ∀ i,¬Squarefree (orbit n i)) : Chain (orbit n) := by
  let x := orbit n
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
  exact ⟨pos,st,allowed,comp,mono⟩

theorem uniform (C k : ℕ) (p : 8≤ k) :
    ∃ T : ℕ,∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j≥ T,orbit n j ≤ C*j^5 →
        let H := radius k j
        Many (H^k) (H^(k+16)) H (orbit n) (j-H^(k+3)) j := by
  obtain ⟨T,h⟩ := quintic C k p
  refine ⟨T,fun n hn y => or_iff_not_imp_left.mpr ?_⟩
  intro m
  push Not at m
  exact fun j v => h j v _ (counterexample hn y m)

#print axioms counterexample
#print axioms uniform
end
end SigmaHeavy
