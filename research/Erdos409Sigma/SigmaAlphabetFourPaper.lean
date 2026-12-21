import SigmaAlphabetPhasePaper
import SigmaSkuaPaper

/-! A three-value tail forces superlinear factor complexity or a squarefree iterate. -/

/-! If any tail has at most three ratios, then all starting positions have superlinear ratio complexity. -/

namespace SigmaAlphabetFour
noncomputable section
open Finset Function SigmaExtension SigmaOuzel SigmaAuk SigmaPuffin SigmaTern SigmaAlphabetRules SigmaGull
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block chunks repeats)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}
variable {v r s q t z : ℕ} {P : Finset ℕ}
variable {M D K C : ℕ}
variable {A H L R T U V N J : ℕ} {S : Finset ℕ}
variable {f y : ℕ → ℕ}
variable {w u' v' : ℕ}
open SigmaAlphabetCosts SigmaAlphabetRuns
open SigmaSingleReader
open SigmaWarbler

theorem large (o : Orbit x) (v : S.card ≤ 3)
    (m : ∀ i,repeats x (a+b) i ∈ S) : Superlinear (repeats x a) := by
  by_contra z
  let T := S ∪ (range b).image (repeats x a)
  let K := T.sup id
  have h (i) : repeats x a i ≤ K := by
    apply Finset.le_sup (f:=id) (show repeats x a i ∈ T from ?_)
    by_cases r : i < b
    · exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr r))
    apply mem_union_left
    have y := m (i-b)
    simpa only [repeats,add_assoc,Nat.add_sub_cancel' (by omega : b ≤ i)] using y
  let j := b+(K^4+1)
  have g : K^4 < x (a+j) := lt_of_lt_of_le (by unfold j;omega : K^4 < a+j) (o.increasing.id_le (a+j))
  have h' (i) : repeats x (a+j) i ≤ K := by
    simpa only [repeats,Nat.add_assoc] using h (j+i)
  have m' (i) : repeats x (a+j) i ∈ S := by
    simpa only [j,repeats,Nat.add_assoc] using m (K^4+(1+i))
  have u := SigmaSkua.convert_slow (SigmaStarling.necessary o h z g).2.2.2
  exact (Nat.not_le_of_gt (by omega : S.card < 4)) (SigmaAlphabetPhase.four_ratios o h' g u m')

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ,(fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i,Squarefree (x i)) ∨ ∀ a b : ℕ,∀ S : Finset ℕ,S.card ≤ 3 →
      (∀ i,repeats x (a+b) i ∈ S) → Superlinear (repeats x a) := by
  intro x
  by_cases done : ∃ i,Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ _ v m => large o v m

#print axioms large
#print axioms direct
end
end SigmaAlphabetFour
