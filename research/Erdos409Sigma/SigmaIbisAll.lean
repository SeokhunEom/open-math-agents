import SigmaIbisTable
import SigmaSandpiperAll

/-! Frequent large prime powers with a restricted exact exponent. -/

/- A failure of strict decrease requires a large prime power with restricted exact exponent. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (twice power of_prod loss span budget)

def Hit (B n : ℕ) := ∃ p ∈ n.primeFactors, 5≤ p ∧
  4≤ n.factorization p ∧ Even (n.factorization p) ∧ ¬3∣n.factorization p+1 ∧
  B< p^(n.factorization p-1)

lemma Hit.size (v : Hit B n) (h : 0< n) :
    B < n/UniqueFactorizationMonoid.radical n := by
  obtain ⟨p,i,t,y,_,_,r⟩ := v
  exact SigmaSandpiper.Hit.size ⟨p, n.factorization p, Nat.prime_of_mem_primeFactors i,
    t,y,Nat.ordProj_dvd n p,r⟩ h

lemma Hit.mul (v : Hit B n) (u : n.Coprime a) (g : 0< a) : Hit B (n*a) := by
  obtain ⟨p,i,t,y,r,h,d⟩ := v
  obtain ⟨l,j,k⟩ := Nat.mem_primeFactors.mp i
  have f : (n*a).factorization p=n.factorization p := by
    rw [Nat.factorization_mul k g.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (l.coprime_iff_not_dvd.mp (u.of_dvd_left j)),
      add_zero]
  refine ⟨p,Nat.mem_primeFactors.mpr ⟨l,dvd_mul_of_dvd_left j a,mul_ne_zero k g.ne'⟩,t,?_⟩
  rw [f]
  exact ⟨y,r,h,d⟩

lemma one_row (v : Complete B w) (s : IsSquare n) (g : ¬Hit B n)
    (y : ¬2∣n) (z : ¬3∣n) (h : ¬3∣σ 1 n) (i : p∈n.primeFactors) :
    score w (σ 1 (p^n.factorization p)) < score w (p^n.factorization p) := by
  obtain ⟨a,b,u⟩ := Nat.mem_primeFactors.mp i
  obtain ⟨r,l⟩ := twice s i
  have t : 5≤ p := by
    have j := a.eq_two_or_odd
    have := a.two_le
    have k : p≠2 := fun e => y (e ▸ b)
    have d : p≠3 := fun e => z (e ▸ b)
    omega
  have f : p^(n.factorization p-1) ≤ B ∨ 3∣n.factorization p+1 := by
    refine or_iff_not_imp_right.mpr fun k => le_of_not_gt fun d => ?_
    exact g ⟨p,i,t,by have := Nat.even_iff.mp l;omega,l,k,d⟩
  rw [power _ a]
  apply v p a t _ r l f a
  intro q
  apply h
  rw [SigmaDunlin.expansion u]
  exact q.trans (Finset.dvd_prod_of_mem _ i)

theorem drop (v : Complete B w) (g : 1< n) (s : IsSquare n) (f : ¬Hit B n)
    (y : ¬2∣n) (z : ¬3∣n) (h : ¬3∣σ 1 n) : score w (σ 1 n) < score w n := by
  have u : n≠0 := by omega
  have e : (∏ p ∈ n.primeFactors,p^n.factorization p)=n := Nat.prod_factorization_pow_eq_self u
  have j : ∀ p ∈ n.primeFactors,0< p^n.factorization p :=
    fun _ i => pow_pos (Nat.prime_of_mem_primeFactors i).pos _
  have a : score w n=∑ p ∈ n.primeFactors,score w (p^n.factorization p) :=
    (congrArg (score w) e.symm).trans (of_prod _ _ j)
  rw [a,SigmaDunlin.expansion u,of_prod _ _ (fun p i => sigma_pos _ _ (j _ i).ne')]
  exact sum_lt_sum_of_nonempty (Nat.nonempty_primeFactors.mpr g)
    fun _ i => one_row v s f y z h i

#print axioms Hit
#print axioms Hit.size
#print axioms Hit.mul
#print axioms one_row
#print axioms drop
end
end SigmaIbis

/- Many individual terms carry a large power of restricted exact exponent. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (twice power of_prod loss span budget)
variable {x : ℕ → ℕ}

def hits (B : ℕ) (x : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => Hit B (x i)

lemma count (v : Complete B w) (g : SigmaDunlin.Window c K n d)
    (t : SigmaCurlew.Test c n) (q : ∀ i< n, IsSquare (c i))
    (u : ∀ i< n,0< i → ¬2∣c i) (l : ∀ i< n,∃ p : ℕ,p.Prime ∧ (c i).Coprime p ∧ x i=c i*p) (h : d≤2^m) :
    (loss w c n).card ≤ 1 + m + (hits B x n).card := by
  have s : loss w c n ⊆ insert 0 (SigmaCurlew.threes c n ∪ hits B x n) := by
    intro i a
    obtain ⟨j,y⟩ := mem_filter.mp a
    have b := mem_range.mp j
    by_cases o : i=0
    · exact mem_insert.mpr (Or.inl o)
    apply mem_insert_of_mem
    by_cases r : 3∣c i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨j,r⟩))
    apply mem_union.mpr
    obtain ⟨p,e,l',z⟩ := l i b
    refine Or.inr (mem_filter.mpr ⟨j,?_⟩)
    rw [z]
    refine Hit.mul ?_ l' e.pos
    by_contra f
    exact (drop v (g.lo i b) (q i b) f (u i b (by omega)) r (t.clean i b)).not_ge y
  have j := card_le_card s
  have k := card_insert_le 0 (SigmaCurlew.threes c n ∪ hits B x n)
  have a := card_union_le (SigmaCurlew.threes c n) (hits B x n)
  have y := SigmaCurlew.count_three g t h
  omega

theorem many (v : Complete B w) (r : 0< m) (g : SigmaDunlin.Window c K (span K w*m) d)
    (t : SigmaCurlew.Test c (span K w*m)) (q : ∀ i< span K w*m, IsSquare (c i))
    (u : ∀ i< span K w*m,0< i → ¬2∣c i) (l : ∀ i< span K w*m,∃ p : ℕ,p.Prime ∧ (c i).Coprime p ∧ x i=c i*p) (h : d≤2^m) :
    m < (hits B x (span K w*m)).card := by
  by_contra! a
  have f := count v g t q u l h
  have j := (SigmaSandpiper.length w g h).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show (loss w c (span K w*m)).card ≤ 3*m from by omega)) _)
  unfold span at j
  nlinarith only [j,r]

#print axioms hits
#print axioms count
#print axioms many
end
end SigmaIbis
