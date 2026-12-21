import SigmaDunlinAll

/-! A certificate that every eligible divisor sum drops an additive weight. The square case has no upper bound on its base. -/

/- Binary powering for Lucas certificates. Only natural number arithmetic is needed for reduction. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def fast (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,a,e => a^e % p
  | j+1,a,e => (fast p j (a*a%p) (e/2) * a^(e%2))%p

lemma fast_eq (p k a e : ℕ) : fast p k a e=a^e%p := by
  induction k generalizing a e with
  | zero => rfl
  | succ k h =>
    rw [fast,h,←Nat.pow_mod,Nat.mod_mul_mod,←sq,←pow_mul,←pow_add,
      show 2*(e/2)+e%2=e from by omega]

lemma fast_one (u : 1< p) :
    fast p k a e=1 ↔ (a : ZMod p)^e=1 := by
  rw [fast_eq,←Nat.cast_pow,←Nat.cast_one (R:=ZMod p),ZMod.natCast_eq_natCast_iff]
  change a^e%p=1 ↔ a^e%p=1%p
  rw [Nat.mod_eq_of_lt u]

def Primes (s : List ℕ) : Prop := ∀ q ∈ s,q.Prime

lemma head {p : ℕ} (h : Nat.Prime p) (t : Primes s) : Primes (p::s) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|g
  · exact h
  · exact t q g

lemma empty : Primes [] := by simp [Primes]

lemma factor (l : Primes s) (h : q.Prime) (d : q∣s.prod) : q∈s := by
  induction s with
  | nil => simp [h.not_dvd_one] at d
  | cons r s ih =>
    rw [List.prod_cons] at d
    rcases h.dvd_mul.mp d with f|f
    · exact List.mem_cons.mpr (Or.inl
        (((l r List.mem_cons_self).eq_one_or_self_of_dvd q f).resolve_left h.ne_one))
    · exact List.mem_cons.mpr (Or.inr (ih (fun a i => l a (List.mem_cons_of_mem _ i)) f))

def test (p a k : ℕ) (s : List ℕ) : Bool :=
  decide (1< p) && (s.prod == p-1) && (fast p k a (p-1) == 1) &&
    s.all (fun q => fast p k a ((p-1)/q) != 1)

theorem lucas (p a k : ℕ) (s : List ℕ) (b : Primes s) (h : test p a k s=true) :
    p.Prime := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨l,d⟩,r⟩,u⟩ := h
  apply lucas_primality p (a : ZMod p) ((fast_one l).mp r)
  intro q t g
  apply mt (fast_one (k:=k) l).mpr
  exact u q (factor b t (d.symm ▸ g : q∣s.prod))

#print axioms fast
#print axioms fast_eq
#print axioms fast_one
#print axioms Primes
#print axioms head
#print axioms empty
#print axioms factor
#print axioms test
#print axioms lucas
end
end SigmaSandpiper

/- A nonnegative additive function, with elementary controls for products and divisibility. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def score (w : ℕ → ℕ) (n : ℕ) := (n.primeFactorsList.map w).sum

lemma prime (w : ℕ → ℕ) (r : p.Prime) : score w p=w p := by
  simp [score,Nat.primeFactorsList_prime r]

lemma mul (w : ℕ → ℕ) (l : 0< m) (r : 0< n) :
    score w (m*n)=score w m+score w n := by
  simpa [score] using ((Nat.perm_primeFactorsList_mul l.ne' r.ne').map w).sum_eq

lemma power (w : ℕ → ℕ) (r : p.Prime) (e : ℕ) : score w (p^e)=e*w p := by
  induction e with
  | zero => simp [score]
  | succ e h => rw [pow_succ,mul _ (pow_pos r.pos _) r.pos,h,prime w r,Nat.succ_mul]

lemma of_prod {ι : Type} (S : Finset ι) (f : ι → ℕ) (l : ∀ i ∈ S,0< f i) :
    score w (∏ i ∈ S,f i)=∑ i ∈ S,score w (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [score]
  | @insert i S h ih =>
    have a : ∀ j ∈ S,0< f j := fun j u => l j (mem_insert_of_mem u)
    rw [prod_insert h,sum_insert h,mul _ (l i (mem_insert_self ..)) (prod_pos a),ih a]

lemma monotone (w : ℕ → ℕ) (b : m∣n) (v : 0< n) : score w m ≤ score w n := by
  obtain ⟨r,rfl⟩ := b
  rw [mul w (Nat.pos_of_mul_pos_right v) (Nat.pos_of_mul_pos_left v)]
  exact Nat.le_add_right ..

lemma list_pos (b : Primes s) : 0< s.prod := by
  induction s with
  | nil => simp
  | cons q s ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (b _ List.mem_cons_self).pos (ih (fun r i => b _ (List.mem_cons_of_mem _ i)))

lemma listed (w : ℕ → ℕ) (b : Primes s) : score w s.prod=(s.map w).sum := by
  induction s with
  | nil => simp [score]
  | cons q s ih =>
    have u := b _ (List.mem_cons_self (a:=q))
    have v : Primes s := fun r i => b r (List.mem_cons_of_mem _ i)
    rw [List.prod_cons,mul _ u.pos (list_pos v),prime w u,ih v,List.map_cons,List.sum_cons]

lemma sum_bound_list (b : Primes s) (g : ∀ q ∈ s,w q ≤ q) :
    (s.map w).sum ≤ s.prod := by
  induction s with
  | nil => simp
  | cons q s ih =>
    have u := (b q List.mem_cons_self).two_le
    have a := g q List.mem_cons_self
    have v : Primes s := fun r i => b _ (List.mem_cons_of_mem _ i)
    have bound := ih v (fun r i => g _ (List.mem_cons_of_mem _ i))
    rw [List.map_cons,List.sum_cons,List.prod_cons]
    cases s with
    | nil => simpa using a
    | cons r t =>
      have y := (v r List.mem_cons_self).two_le
      have z := list_pos (s:=t) (fun k i => v k (List.mem_cons_of_mem _ i))
      have l : 2 ≤ (r::t).prod := by rw [List.prod_cons];nlinarith
      nlinarith

lemma sum_bound (b : 0< n) (g : ∀ q : ℕ,q.Prime → q∣n → w q ≤ q) :
    score w n ≤ n := by
  refine (sum_bound_list (s:=n.primeFactorsList) (w:=w)
    (fun _ r => Nat.prime_of_mem_primeFactorsList r)
    (fun q r => g q (Nat.prime_of_mem_primeFactorsList r)
      (Nat.dvd_of_mem_primeFactorsList r))).trans ?_
  exact (Nat.prod_primeFactorsList b.ne').le

#print axioms score
#print axioms prime
#print axioms mul
#print axioms power
#print axioms of_prod
#print axioms monotone
#print axioms list_pos
#print axioms listed
#print axioms sum_bound_list
#print axioms sum_bound
end
end SigmaSandpiper

/- A finite certificate for a single exponent and induction over the admissible even exponents. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def Drops (w : ℕ → ℕ) (p e : ℕ) := score w (σ 1 (p^e)) < e*w p

def Row (w : ℕ → ℕ) (p e : ℕ) := p.Prime → ¬3∣σ 1 (p^e) → Drops w p e

def OK (w : ℕ → ℕ) (p e : ℕ) (s : List ℕ) : Bool :=
  (s.prod*(p-1)+1 == p^(e+1)) && decide ((s.map w).sum < e*w p)

theorem row (w : ℕ → ℕ) (p e : ℕ) (s : List ℕ) (b : Primes s)
    (h : OK w p e s=true) : Row w p e := by
  intro g _
  simp only [OK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have y : σ 1 (p^e)*(p-1)+1=p^(e+1) := by
    rw [sigma_one_apply_prime_pow g]
    simpa only [show p-1+1=p from by have := g.pos;omega] using geom_sum_mul_add (p-1) (e+1)
  have d : σ 1 (p^e)=s.prod :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt g.one_lt) (Nat.add_right_cancel (y.trans h.1.symm))
  rw [Drops,d,listed w b]
  exact h.2

theorem barred (w : ℕ → ℕ) (p e : ℕ) (h : (p-1)%3=0 ∧ (e+1)%3=0) :
    Row w p e := by
  intro g u
  exact (u (SigmaDunlin.gives g (Nat.dvd_of_mod_eq_zero h.1)
    (Nat.dvd_of_mod_eq_zero h.2))).elim

def Tail (w : ℕ → ℕ) (B p a : ℕ) := ∀ e, a≤ e → Even e →
  (e=2 ∨ p^(e-1) ≤ B) → Row w p e

theorem finish (w : ℕ → ℕ) (B p a : ℕ) (h : 2< a ∧ B< p^(a-1)) :
    Tail w B p a := by
  intro e v _ u g
  have r := Nat.pow_le_pow_right g.pos (Nat.sub_le_sub_right v 1)
  omega

theorem push (w : ℕ → ℕ) (B p a : ℕ) (k : Even a)
    (t : Row w p a) (z : Tail w B p (a+2)) : Tail w B p a := by
  intro e v d u
  by_cases l : a=e
  · exact l ▸ t
  rw [Nat.even_iff] at k
  exact z e (by have := Nat.even_iff.mp d;omega) d u

#print axioms Drops
#print axioms Row
#print axioms OK
#print axioms row
#print axioms barred
#print axioms Tail
#print axioms finish
#print axioms push
end
end SigmaSandpiper

/- Outside the finite table, an unbounded prime squared has small outputs in the weighted sum. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

inductive Table where
  | tip
  | atKey (p v : ℕ) (left right : Table)

def defaultCost (p : ℕ) := if p%3=1 then 0 else p^3

def cost (p v : ℕ) := if p%3=1 then min p v else v

def rank : Table → ℕ → ℕ
  | .tip,q => defaultCost q
  | .atKey p v l r,q =>
    if q< p then rank l q else if p< q then rank r q else cost q v

def Bounded (w : ℕ → ℕ) := ∀ q : ℕ, q%3=1 → w q ≤ q

theorem limited (T : Table) : Bounded (rank T) := by
  intro q y
  induction T with
  | tip => simp [rank,defaultCost,y]
  | atKey p v l r a b =>
    rw [rank]
    split
    · exact a
    split
    · exact b
    simp [cost,y]

lemma normal (w : ℕ → ℕ) (u : Bounded w) (t : w p=defaultCost p) :
    Row w p 2 := by
  intro pr h
  have y : p%3≠1 := by
    intro d
    exact h (SigmaDunlin.gives pr (by omega) (by decide))
  have f := sum_bound (w:=w) (sigma_pos 1 (p^2) (pow_pos pr.pos 2).ne') (by
    intro q g d
    have r : SigmaDunlin.Allowed 3 q := by
      by_contra e
      exact (g.coprime_iff_not_dvd.mp
        (SigmaDunlin.obstruct (k:=1) Nat.prime_three pr rfl g e)) d
    apply u
    rcases r with r|r
    · exact (h (r ▸ d)).elim
    have := g.two_le
    omega)
  simp only [Drops,t,defaultCost,y,↓reduceIte]
  apply lt_of_le_of_lt (f.trans (SigmaDunlin.ceiling pr 2))
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right pr.one_lt (by decide)) (by decide)

def gap : List ℕ → ℕ → ℕ → ℕ → Bool
  | [],B,l,h => decide ((0< h ∧ h≤ l) ∨ B< l^3)
  | a::s,B,l,h => decide (1< a ∧ a< l ∧ l%a=0) && gap s B (l+1) h

lemma clear (z : gap s B a b=true) (pr : p.Prime) (lo : a≤ p) (hi : b=0 ∨ p< b) :
    B < p^3 := by
  induction s generalizing a with
  | nil =>
    rw [gap,decide_eq_true_eq] at z
    exact lt_of_lt_of_le (show B < a^3 from by omega) (Nat.pow_le_pow_left lo 3)
  | cons d s ih =>
    rw [gap,Bool.and_eq_true,decide_eq_true_eq] at z
    have m : a≠p := by
      rintro rfl
      have l := pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero z.1.2.2)
      omega
    exact ih z.2 (by omega)

#print axioms Table
#print axioms defaultCost
#print axioms cost
#print axioms rank
#print axioms Bounded
#print axioms limited
#print axioms normal
#print axioms gap
#print axioms clear
end
end SigmaSandpiper

/- A search tree certifies every prime in an interval. An upper endpoint of zero stands for infinity. -/

namespace SigmaSandpiper
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h e k m n i j d t u v B K : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def Covers (w : ℕ → ℕ) (B a b : ℕ) (T : Table) :=
  Bounded w → ∀ p : ℕ, p.Prime → 5≤ p → a≤ p → (b=0 ∨ p< b) →
    w p=rank T p → Tail w B p 2

theorem leaf (w : ℕ → ℕ) (B a b : ℕ) (s : List ℕ) (h : gap s B a b=true) :
    Covers w B a b .tip := by
  intro l p g _ u v z e y k m
  by_cases f : e=2
  · rw [f]
    exact normal w l z
  have r : 3≤ e-1 := by rw [Nat.even_iff] at k;omega
  have t := Nat.pow_le_pow_right g.pos r
  have c := clear h g u v
  omega

theorem branch (w : ℕ → ℕ) (B a b p v : ℕ) {L R : Table}
    (t : Tail w B p 2) (l : Covers w B a p L) (r : Covers w B (p+1) b R) :
    Covers w B a b (.atKey p v L R) := by
  intro y q g f u z h
  rw [rank] at h
  split at h
  · exact l y q g f u (Or.inr (by assumption)) h
  split at h
  · exact r y q g f (by omega) z h
  exact (show p=q from by omega) ▸ t

def Verified (B : ℕ) (w : ℕ → ℕ) :=
  ∀ p : ℕ,p.Prime → 5≤ p → Tail w B p 2

theorem root (B : ℕ) (T : Table) (h : Covers (rank T) B 5 0 T) :
    Verified B (rank T) :=
  fun p g v => h (limited T) p g v v (Or.inl rfl) rfl

#print axioms Covers
#print axioms leaf
#print axioms branch
#print axioms Verified
#print axioms root
end
end SigmaSandpiper
