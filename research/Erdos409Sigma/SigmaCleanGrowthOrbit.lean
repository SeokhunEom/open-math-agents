import SigmaCleanSeriesHitting
import SigmaCleanGrowthHit

/-! Every putative counterexample grows uniformly with each exponent below eleven thirds, up to logarithms. -/

namespace SigmaCleanGrowth
noncomputable section
open Filter Finset ArithmeticFunction SigmaVojta.Orbit
open SigmaTrack (size)
open SigmaTrackGrowth (length total disjoint saving)
open SigmaCleanSeries (Good)
open scoped ArithmeticFunction.sigma Nat Classical
variable {x : ℕ → ℕ} {a q n C K N M J L T j i k b r α β γ : ℕ} {V : Finset ℕ}

theorem growth (z₀ : 3*α<2*β) : ∃ K : ℕ,0 < K ∧ ∀ {x : ℕ → ℕ},Chain x →
    (∀ i,¬Squarefree (x i)) → ∀ j,j^(3*β+α) < (K*size j)^(3*β+α)*x j^β := by
  obtain ⟨C,k,V,_,_,h⟩ := SigmaCleanSeries.hitting z₀
  obtain ⟨T,g⟩ := eventually_atTop.mp h
  let K := 1024*(4*C+6)*(T+4)
  refine ⟨K,by unfold K;positivity,?_⟩
  intro x s ns J
  let M := C*size J
  have p : 0 < length M := by unfold length;omega
  have a : 1024*length M*(T+4) ≤ K*size J := by
    have m : length M ≤ (4*C+6)*size J := by
      unfold length M
      rw [add_mul,mul_assoc]
      have : 0 < size J := Nat.succ_pos _
      omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 1024 m)).trans
    exact le_of_eq (by unfold K;ring)
  suffices ∀ j ≤ J,j^(3*β+α) < (K*size J)^(3*β+α)*x j^β from this J le_rfl
  apply SigmaProductGrowth.descend (by omega)
  intro j hj b
  obtain ⟨N,v,u,w,i,d,t,r⟩ := SigmaProductGrowth.choose (by omega : 0 < 3*β+α) p (by omega) a (s.gt j) b
  obtain ⟨e,m⟩ := g N (by omega)
  have c : (V N).card < N := by
    by_contra! z
    exact (Nat.pow_lt_pow_right (by omega : 1 < N) (Nat.lt_succ_self k)).not_ge
      ((Nat.pow_le_pow_left z _).trans e)
  have y : C*size N ≤ M := Nat.mul_le_mul_left _ (Nat.succ_le_succ
    (Nat.log_mono_right (Nat.pow_le_pow_left (u.trans hj) 5)))
  exact ⟨i,d,t,jump z₀ s ns (by omega) c (m M y) r w⟩

theorem orbit (z₀ : 3*α<2*β) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 1 < n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m - 1)^[i] n = a * b → a.Coprime b →
        a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
      (∃ i : ℕ, Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ∨
      ∀ j, j^(3*β+α) < (K*size j)^(3*β+α)*((fun m : ℕ => σ 1 m - 1)^[j] n)^β := by
  obtain ⟨K,p,t⟩ := growth z₀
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

#print axioms growth
#print axioms orbit
end
end SigmaCleanGrowth
