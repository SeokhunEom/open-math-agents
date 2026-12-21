import SigmaSandpiperCheckAll
import SigmaCurlewAll

/-! A checked table forces a positive frequency of large individual prime powers under the small-denominator condition. -/

/- Strict drop for a square with no large individual prime power. Its exponent-two factors can be arbitrarily large. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def Heavy (B n : ℕ) := ∃ p ∈ n.primeFactors, 5≤ p ∧
  4≤ n.factorization p ∧ B< p^(n.factorization p-1)

lemma twice (s : IsSquare n) (i : p ∈ n.primeFactors) :
    2≤ n.factorization p ∧ Even (n.factorization p) := by
  obtain ⟨q,r⟩ := s
  obtain ⟨a,b,g⟩ := Nat.mem_primeFactors.mp i
  have t := (a.dvd_iff_one_le_factorization g).mp b
  have k : q≠0 := by intro u;simp [u] at r;contradiction
  have e : n.factorization p=q.factorization p+q.factorization p := by
    rw [r,Nat.factorization_mul k k,Finsupp.add_apply]
  exact ⟨by omega,⟨_,e⟩⟩

lemma one_row (v : Verified B w) (s : IsSquare n) (g : ¬Heavy B n)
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
  have f : n.factorization p=2 ∨ p^(n.factorization p-1) ≤ B := by
    refine or_iff_not_imp_left.mpr fun m => le_of_not_gt fun d => ?_
    exact g ⟨p,i,t,by rw [Nat.even_iff] at l;omega,d⟩
  rw [power _ a]
  apply v p a t _ r l f a
  intro q
  apply h
  rw [SigmaDunlin.expansion u]
  exact q.trans (Finset.dvd_prod_of_mem _ i)

theorem drop (v : Verified B w) (g : 1< n) (s : IsSquare n) (f : ¬Heavy B n)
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

#print axioms Heavy
#print axioms twice
#print axioms one_row
#print axioms drop
end
end SigmaSandpiper

/- Restricting the weight beyond all possible letters and divisor sums controls errors in a short denominator. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def budget (K : ℕ) (w : ℕ → ℕ) := ∑ p ∈ range (2^(2*K)+1),w p

def trim (K : ℕ) (w : ℕ → ℕ) (p : ℕ) := min (w p) (budget K w)

lemma trim_eq (w : ℕ → ℕ) (u : 0< n) (b : n≤2^(2*K)) :
    score (trim K w) n=score w n := by
  unfold score
  apply congrArg List.sum
  apply List.map_congr_left
  intro p i
  apply min_eq_left
  have t := (Nat.le_of_dvd u (Nat.dvd_of_mem_primeFactorsList i)).trans b
  exact single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le t))

lemma log_lo (h : Primes s) : 2^s.length ≤ s.prod := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h p List.mem_cons_self).two_le
      (ih (fun r i => h r (List.mem_cons_of_mem p i)))

lemma budget_bound (K : ℕ) (w : ℕ → ℕ) (u : 0< d) (h : d ≤ 2^m) :
    score (trim K w) d ≤ m*budget K w := by
  have a := log_lo (s:=d.primeFactorsList) (fun _ i => Nat.prime_of_mem_primeFactorsList i)
  rw [Nat.prod_primeFactorsList u.ne'] at a
  have l := (Nat.pow_le_pow_iff_right (show 1<(2:ℕ) by decide)).mp (a.trans h)
  have v (s : List ℕ) : (s.map (trim K w)).sum ≤ s.length * budget K w := by
    induction s with
    | nil => simp
    | cons p s ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (min_le_right ..)
  exact (v _).trans (Nat.mul_le_mul_right _ l)

lemma letter (w : ℕ → ℕ) (g : SigmaDunlin.Window c K n d) (u : i< n) :
    score (trim K w) (c i)=score w (c i) ∧
    score (trim K w) (σ 1 (c i))=score w (σ 1 (c i)) ∧
    score w (σ 1 (c i)) ≤ 2*K*budget K w := by
  have a : 0< c i := Nat.zero_lt_of_lt (g.lo i u)
  have h := sigma_pos 1 (c i) a.ne'
  have b := SigmaDunlin.short (g.hi i u)
  have e := trim_eq w h b
  refine ⟨trim_eq w a ((g.hi i u).trans (Nat.pow_le_pow_right (by decide) (by omega))),e,?_⟩
  exact e ▸ budget_bound K w h b

#print axioms budget
#print axioms trim
#print axioms trim_eq
#print axioms log_lo
#print axioms budget_bound
#print axioms letter
end
end SigmaSandpiper

/- Compare the total weight in a window, counting every position where the strict decrease fails. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def loss (w : ℕ → ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  (range n).filter fun i => score w (c i) ≤ score w (σ 1 (c i))

theorem total (w : ℕ → ℕ) (g : SigmaDunlin.Window c K n d) (h : d≤2^m) :
    ∑ i ∈ range n,score w (c i) ≤
      m*budget K w + ∑ i ∈ range n,score w (σ 1 (c i)) := by
  have u (i : ℕ) (a : i∈range n) : 0< c i := Nat.zero_lt_of_lt (g.lo i (mem_range.mp a))
  have v (i : ℕ) (a : i∈range n) := sigma_pos 1 (c i) (u i a).ne'
  have y := monotone (trim K w) g.covers (Nat.mul_pos g.pos (prod_pos v))
  unfold SigmaDunlin.total at y
  rw [mul _ g.pos (prod_pos v),of_prod _ _ v,of_prod _ _ u] at y
  rw [sum_congr rfl (fun i j => (letter w g (mem_range.mp j)).1),
      sum_congr rfl (fun i j => (letter w g (mem_range.mp j)).2.1)] at y
  exact y.trans (Nat.add_le_add_right (budget_bound K w g.pos h) _)

theorem length (w : ℕ → ℕ) (g : SigmaDunlin.Window c K n d) (h : d≤2^m) :
    n ≤ m*budget K w+(loss w c n).card*(2*K*budget K w+1) := by
  have u (i : ℕ) (j : i∈range n) :
      score w (σ 1 (c i)) + 1 ≤ score w (c i)+
        if score w (c i) ≤ score w (σ 1 (c i)) then 2*K*budget K w+1 else 0 := by
    have z := (letter w g (mem_range.mp j)).2.2
    split <;> omega
  have t := Finset.sum_le_sum u
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,sum_const,sum_const,card_range,
    smul_eq_mul,smul_eq_mul,mul_one] at t
  have p := total w g h
  unfold loss
  omega

#print axioms loss
#print axioms total
#print axioms length
end
end SigmaSandpiper

/- The failed decreases in the orbit must include many terms with one costly prime power. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
variable {x : ℕ → ℕ}

def Hit (B x : ℕ) := ∃ p e : ℕ, p.Prime ∧ 5≤ p ∧ 4≤ e ∧ p^e∣x ∧ B< p^(e-1)

def hits (B : ℕ) (x : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => Hit B (x i)

lemma realize (u : n∣a) (h : Heavy B n) : Hit B a := by
  obtain ⟨p,i,t,y,z⟩ := h
  exact ⟨p,n.factorization p,Nat.prime_of_mem_primeFactors i,t,y,
    (Nat.ordProj_dvd n p).trans u,z⟩

lemma count (v : Verified B w) (g : SigmaDunlin.Window c K n d)
    (t : SigmaCurlew.Test c n) (q : ∀ i< n, IsSquare (c i))
    (u : ∀ i< n,0< i → ¬2∣c i) (l : ∀ i< n,c i∣x i) (h : d≤2^m) :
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
    refine Or.inr (mem_filter.mpr ⟨j,realize (l i b) ?_⟩)
    by_contra f
    exact (drop v (g.lo i b) (q i b) f (u i b (by omega)) r (t.clean i b)).not_ge y
  have j := card_le_card s
  have k := card_insert_le 0 (SigmaCurlew.threes c n ∪ hits B x n)
  have a := card_union_le (SigmaCurlew.threes c n) (hits B x n)
  have y := SigmaCurlew.count_three g t h
  omega

def span (K : ℕ) (w : ℕ → ℕ) := budget K w+3*(2*K*budget K w+1)+1

theorem many (v : Verified B w) (r : 0< m) (g : SigmaDunlin.Window c K (span K w*m) d)
    (t : SigmaCurlew.Test c (span K w*m)) (q : ∀ i< span K w*m, IsSquare (c i))
    (u : ∀ i< span K w*m,0< i → ¬2∣c i) (l : ∀ i< span K w*m,c i∣x i) (h : d≤2^m) :
    m < (hits B x (span K w*m)).card := by
  by_contra! a
  have f := count v g t q u l h
  have j := (length w g h).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show (loss w c (span K w*m)).card ≤ 3*m from by omega)) _)
  unfold span at j
  nlinarith only [j,r]

#print axioms Hit
#print axioms hits
#print axioms realize
#print axioms count
#print axioms span
#print axioms many
end
end SigmaSandpiper

/- Large single prime powers imply a strict inequality for the ratio to the radical. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

lemma Hit.size (v : Hit B n) (h : 0< n) :
    B < n/UniqueFactorizationMonoid.radical n := by
  have y : 0< n/UniqueFactorizationMonoid.radical n :=
    Nat.div_pos (Nat.le_of_dvd h UniqueFactorizationMonoid.radical_dvd_self)
      (Nat.pos_of_dvd_of_pos UniqueFactorizationMonoid.radical_dvd_self h)
  obtain ⟨p,e,_,_,t,d,r⟩ := v
  have q : p^(e-1+1) ∣ n := by rw [show e-1+1=e from by omega];exact d
  exact lt_of_lt_of_le r (Nat.le_of_dvd y (SigmaCurlew.repeated h q))

theorem obstruction (v : Verified B w) (g : 1< n) (s : IsSquare n)
    (y : ¬2∣n) (z : ¬3∣n) (h : ¬3∣σ 1 n) (q : n/UniqueFactorizationMonoid.radical n ≤ B) :
    score w (σ 1 n) < score w n :=
  drop v g s (fun r => (realize (dvd_refl n) r).size (Nat.zero_lt_of_lt g) |>.not_ge q) y z h

#print axioms Hit.size
#print axioms obstruction
end
end SigmaSandpiper
