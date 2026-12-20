import SigmaCrossGrowthInterval

/-! Every orbit under the residue condition has many adjacent large cofactors in any long interval below N to the fifth. -/

namespace SigmaCrossGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCrossSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}
variable {d e a' q' : ℕ} {U S : Finset ℕ}

theorem visits (z : α<β) : ∃ K : ℕ,0<K ∧
    ∀ᶠ N : ℕ in atTop,∀ {x : ℕ → ℕ},Chain x → (∀ i,¬Squarefree (x i)) →
    ∀ b : ℕ,x (b+span K N)≤N^5 →
      ∃ U : Finset ℕ,N<U.card ∧
        ∀ j∈U,b≤j ∧ j<b+span K N ∧ Heavy α β N x j := by
  obtain ⟨C,k,V,_,_,h⟩ := SigmaCrossSeries.hitting z
  refine ⟨512*(4*C+6),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with N r p
  have a : (V N).card < N := by
    by_contra! g
    exact (Nat.pow_lt_pow_right (by omega : 1<N) (Nat.lt_succ_self k)).not_ge
      ((Nat.pow_le_pow_left g _).trans r.1)
  intro x s ns b y
  exact interval s ns p a (r.2 _ le_rfl) (space C N) y

theorem many (z : α<β) : ∃ K : ℕ,0<K ∧
    ∀ᶠ N : ℕ in atTop,∀ n : ℕ,1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ b : ℕ,(fun m : ℕ => σ 1 m - 1)^[b+span K N] n ≤ N^5 →
        ∃ U : Finset ℕ,N<U.card ∧ ∀ j∈U,b≤j ∧ j<b+span K N ∧
          Heavy α β N (fun i => (fun m : ℕ => σ 1 m - 1)^[i] n) j := by
  obtain ⟨K,p,h⟩ := visits z
  refine ⟨K,p,?_⟩
  filter_upwards [h] with N t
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

#print axioms visits
#print axioms many
end
end SigmaCrossGrowth
