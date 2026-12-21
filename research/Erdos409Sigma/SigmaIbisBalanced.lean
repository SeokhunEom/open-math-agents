import SigmaIbisAll
import SigmaIbisTrillionAll

/-! Balanced products of odd squares require a large power with a restricted exact exponent. -/

namespace SigmaIbis
noncomputable section
open Finset
open SigmaSandpiper (of_prod monotone)
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

theorem balanced {ι : Type} {S : Finset ι} {f : ι → ℕ}
    (s : S.Nonempty) (h : ∀ i ∈ S,1 < f i) (u : ∀ i ∈ S,IsSquare (f i))
    (y : ∀ i ∈ S,¬2∣f i) (z : ∀ i ∈ S,¬3∣σ 1 (f i))
    (g : (∏ i ∈ S,f i) ∣ ∏ i ∈ S,σ 1 (f i)) :
    ∃ i ∈ S,∃ p ∈ (f i).primeFactors, 5 ≤ p ∧
      4 ≤ (f i).factorization p ∧ Even ((f i).factorization p) ∧
      ¬3∣(f i).factorization p+1 ∧ 1000000000000 < p^((f i).factorization p-1) := by
  have a (i : ι) (j : i∈S) : 0< f i := Nat.zero_lt_of_lt (h i j)
  have b (i : ι) (j : i∈S) := sigma_pos 1 (f i) (a _ j).ne'
  have q : Nat.Coprime 3 (∏ i ∈ S,σ 1 (f i)) :=
    Nat.Coprime.prod_right fun i j => Nat.prime_three.coprime_iff_not_dvd.mpr (z i j)
  have t := monotone Trillion.mu g (prod_pos b)
  rw [of_prod S f a,of_prod S _ b] at t
  change ∃ i ∈ S,Hit 1000000000000 (f i)
  by_contra! v
  apply t.not_gt
  refine sum_lt_sum_of_nonempty s fun i j =>
    drop Trillion.verified (h _ j) (u _ j) (v _ j) (y _ j) ?_ (z _ j)
  intro r
  exact Nat.prime_three.coprime_iff_not_dvd.mp q ((r.trans (dvd_prod_of_mem f j)).trans g)

theorem self_divisor (h : 1< n) (u : IsSquare n) (y : ¬2∣n) (z : ¬3∣σ 1 n)
    (d : n∣σ 1 n) : ∃ p e : ℕ,p.Prime ∧ 5≤ p ∧ 4≤ e ∧ Even e ∧
      ¬3∣e+1 ∧ n.factorization p=e ∧ 1000000000000 < p^(e-1) := by
  obtain ⟨_,_,p,i,r,a,t,g,b⟩ := balanced (f:=fun _ : ℕ => n) (singleton_nonempty 0)
    (fun _ _ => h) (fun _ _ => u) (fun _ _ => y) (fun _ _ => z) (by simpa using d)
  exact ⟨p,n.factorization p,Nat.prime_of_mem_primeFactors i,r,a,t,g,rfl,b⟩

#print axioms balanced
#print axioms self_divisor
end
end SigmaIbis
