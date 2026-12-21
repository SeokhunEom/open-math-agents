import Mathlib

/-! Price of a common prime-power condition on the exponents in finite divisor-sum chains. -/

/- When e + 1 is a power of a prime, the prime support of the geometric sum is restricted. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def Allowed (ℓ q : ℕ) : Prop := q=ℓ ∨ ℓ∣q-1
def Shape (ℓ n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors,∃ k : ℕ,0< k ∧ n.factorization p+1=ℓ^k

lemma obstruct (l : ℓ.Prime) (pr : p.Prime) (e : a+1=ℓ^k) (t : q.Prime)
    (h : ¬Allowed ℓ q) : q.Coprime (σ 1 (p^a)) := by
  apply t.coprime_iff_not_dvd.mpr
  intro f
  let _ : Fact q.Prime := ⟨t⟩
  rw [sigma_one_apply_prime_pow pr] at f
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr f
  push_cast at z
  have g : (p:ZMod q)^(a+1)=1 := by
    apply sub_eq_zero.mp
    rw [←geom_sum_mul,z,zero_mul]
  have y : (p:ZMod q)≠0 := by
    intro b
    rw [b,zero_pow (by omega)] at g
    exact zero_ne_one g
  have o : orderOf (p:ZMod q)∣ℓ^k := e ▸ orderOf_dvd_of_pow_eq_one g
  have m := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y)
  have cp := l.coprime_iff_not_dvd.mpr (show ¬ℓ∣q-1 from fun j => h (Or.inr j))
  have s : orderOf (p:ZMod q)=1 :=
    ((cp.pow_left k).of_dvd_left o).eq_one_of_dvd m
  have i := pow_orderOf_eq_one (p:ZMod q)
  rw [s,pow_one] at i
  rw [i] at z
  have b : (↑(ℓ^k:ℕ):ZMod q)=0 := by
    rw [←e]
    simpa using z
  have u := t.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp b)
  exact h (Or.inl ((Nat.prime_dvd_prime_iff_eq t l).mp u))

#print axioms Allowed
#print axioms Shape
#print axioms obstruct
end
end SigmaDunlin

/- Every other allowed base contributes a copy of the distinguished prime to the divisor sum. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

lemma expansion (y : n≠0) :
    σ 1 n = ∏ p ∈ n.primeFactors,σ 1 (p^n.factorization p) :=
  isMultiplicative_sigma.multiplicative_factorization _ y

lemma avoid (l : ℓ.Prime) (y : n≠0) (s : Shape ℓ n)
    (t : q.Prime) (h : ¬Allowed ℓ q) : q.Coprime (σ 1 n) := by
  rw [expansion y]
  apply Nat.Coprime.prod_right
  intro p j
  obtain ⟨k,_,e⟩ := s p j
  exact obstruct l (Nat.prime_of_mem_primeFactors j) e t h

lemma gives (pr : p.Prime) (j : ℓ∣p-1) (e : ℓ∣a+1) : ℓ∣σ 1 (p^a) := by
  have h : p ≡ 1 [MOD ℓ] :=
    ((Nat.modEq_iff_dvd' pr.one_lt.le).mpr j).symm
  have g : (∑ k ∈ range (a+1),p^k) ≡ (∑ _ ∈ range (a+1),(1:ℕ)) [MOD ℓ] :=
    Nat.ModEq.sum fun k _ => by simpa using h.pow k
  rw [sigma_one_apply_prime_pow pr]
  apply Nat.modEq_zero_iff_dvd.mp
  apply g.trans
  simpa using (Nat.modEq_zero_iff_dvd.mpr e)

lemma send (s : Shape ℓ n) (h : p ∈ n.primeFactors) (j : ℓ∣p-1) :
    ℓ∣σ 1 (p^n.factorization p) := by
  obtain ⟨k,l,e⟩ := s p h
  exact gives (Nat.prime_of_mem_primeFactors h) j (e.symm ▸ dvd_pow_self _ l.ne')

lemma ceiling (pr : p.Prime) (k : ℕ) : σ 1 (p^k) ≤ 2*p^k := by
  rw [sigma_one_apply_prime_pow pr]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have w : 2*p^k ≤ p^(k+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ pr.two_le
    omega

#print axioms expansion
#print axioms avoid
#print axioms gives
#print axioms send
#print axioms ceiling
end
end SigmaDunlin

/- An allowed factorization at one step precludes the distinguished prime at the next step. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def Regular (ℓ n : ℕ) := Shape ℓ n ∧ ∀ p ∈ n.primeFactors,Allowed ℓ p
def Clean (ℓ n : ℕ) := Regular ℓ n ∧ ¬ℓ∣n

lemma pure (l : ℓ.Prime) (d : ℓ∣n) (s : σ 1 n*(a+1)=b+1)
    (j : ¬ℓ∣a) (h : ∀ p ∈ n.primeFactors,p=ℓ) (g : 1< n) :
    ¬ℓ∣b := by
  have v : n.primeFactors = {ℓ} := by
    ext p
    rw [mem_singleton]
    constructor
    · exact h p
    rintro rfl
    exact Nat.mem_primeFactors.mpr ⟨l,d,by omega⟩
  have t : σ 1 n ≡ 1 [MOD ℓ] := by
    rw [expansion (by omega : n≠0),v,prod_singleton,sigma_one_apply_prime_pow l,
      sum_range_succ',pow_zero]
    have q : ℓ∣∑ i ∈ range (n.factorization ℓ),ℓ^(i+1) :=
      dvd_sum fun i _ => dvd_pow_self _ (by omega)
    simpa using (Nat.modEq_zero_iff_dvd.mpr q).add_right 1
  have e := t.mul_right (a+1)
  rw [s,one_mul] at e
  intro hb
  exact j (Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 e).symm.trans
    (Nat.modEq_zero_iff_dvd.mpr hb)))

lemma edge (l : ℓ.Prime) (h : Regular ℓ n) (g : 1< n) (w : n.Coprime a)
    (s : σ 1 n*(a+1)=b+1) : ¬ℓ∣b := by
  by_cases e : ∃ p ∈ n.primeFactors, ℓ∣p-1
  · obtain ⟨p,i,t⟩ := e
    have j := (send h.1 i t).trans
      (dvd_prod_of_mem (fun q => σ 1 (q^n.factorization q)) i)
    rw [←expansion (by omega : n≠0)] at j
    have v := dvd_mul_of_dvd_left j (a+1)
    rw [s] at v
    intro y
    exact l.not_dvd_one ((Nat.dvd_add_right y).mp v)
  push Not at e
  have z : ∀ p ∈ n.primeFactors,p=ℓ := fun p i => (h.2 p i).resolve_right (e p i)
  obtain ⟨p,i⟩ := Nat.nonempty_primeFactors.mpr g
  have d := Nat.dvd_of_mem_primeFactors i
  rw [z p i] at d
  exact pure l d s (l.coprime_iff_not_dvd.mp (w.of_dvd_left d)) z g

#print axioms Regular
#print axioms Clean
#print axioms pure
#print axioms edge
end
end SigmaDunlin

/- After removing the forced powers, the remaining numerator is at most two thirds of the denominator. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

lemma monoProd {s : Finset ℕ} {f g : ℕ → ℕ} (v : ∀ i ∈ s,f i≤g i) :
    ∏ i ∈ s,f i ≤ ∏ i ∈ s,g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s w ih =>
    rw [prod_insert w,prod_insert w]
    exact Nat.mul_le_mul (v i (mem_insert_self i s))
      (ih fun j h => v j (mem_insert_of_mem h))

#print axioms monoProd

lemma cheaper (l : 3≤ℓ) (k₀ : 0< k) (j : ℓ^k*u≤2^k*n) :
    3*u≤2*n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k₀.ne'
  have a := Nat.pow_le_pow_left (show 2≤ℓ by omega) r
  apply le_of_mul_le_mul_left _ (show 0<2^r by positivity)
  rw [pow_succ,pow_succ,mul_assoc,mul_assoc] at j
  exact (Nat.mul_le_mul a (Nat.mul_le_mul_right _ l)).trans j

lemma strip (l : 3≤ℓ) (h : Clean ℓ n) (v : 1< n) :
    ∃ k u : ℕ,σ 1 n=ℓ^k*u ∧ 3*u≤2*n := by
  have d (p) (i : p∈n.primeFactors) : ℓ ∣ σ 1 (p^n.factorization p) := by
    apply send h.1.1 i
    exact (h.1.2 p i).resolve_left fun e => h.2 (e ▸ Nat.dvd_of_mem_primeFactors i)
  have t := prod_dvd_prod_of_dvd (s:=n.primeFactors) (fun _ => ℓ)
    (fun p => σ 1 (p^n.factorization p)) d
  have u : n≠0 := by omega
  rw [prod_const,←expansion u] at t
  obtain ⟨r,w⟩ := t
  refine ⟨_,_,w,cheaper l (card_pos.mpr (Nat.nonempty_primeFactors.mpr v)) ?_⟩
  rw [←w,expansion u]
  have b : ∏ p ∈ n.primeFactors,p^n.factorization p=n := Nat.prod_factorization_pow_eq_self u
  have a := monoProd (s:=n.primeFactors) (f:=fun p => σ 1 (p^n.factorization p))
    (g:=fun p => 2*p^n.factorization p) fun p i => ceiling (Nat.prime_of_mem_primeFactors i) _
  rwa [prod_mul_distrib,prod_const,b] at a

lemma short (y : n≤ 2^B) : σ 1 n≤2^(2*B) := by
  apply (sigma_le_pow_succ 1 n).trans
  rw [mul_comm 2 B,pow_mul]
  exact Nat.pow_le_pow_left y _

#print axioms cheaper
#print axioms strip
#print axioms short
end
end SigmaDunlin

/- Compare selected factors to the reduced denominator and to the numerator at omitted indices. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def total (c : ℕ → ℕ) (S : Finset ℕ) := ∏ i ∈ S,σ 1 (c i)

structure Window (c : ℕ → ℕ) (B n d : ℕ) : Prop where
  lo : ∀ i< n,1< c i
  hi : ∀ i< n,c i ≤ 2^B
  pos : 0< d
  covers : (∏ i ∈ range n,c i) ∣ d * total c (range n)

lemma select (g : Window c B n d) (s : S⊆ range n) (t : T⊆range n)
    (e : ∀ i ∈ S,x i ∣ c i) : (∏ i ∈ S,x i) ∣ d*total c (range n \ T)*total c T := by
  have a := (prod_dvd_prod_of_dvd x c e).trans ((prod_dvd_prod_of_subset _ _ c s).trans g.covers)
  rw [mul_assoc]
  unfold total
  rw [prod_sdiff t]
  exact a

lemma price (g : Window c B n d) (s : S⊆range n) (h : d≤2^m) :
    0< d*total c S ∧ d*total c S ≤ 2^(m+2*B*S.card) := by
  constructor
  · apply Nat.mul_pos g.pos
    apply prod_pos
    intro i r
    exact sigma_pos _ _ (by have := g.lo i (mem_range.mp (s r));omega)
  rw [pow_add,pow_mul _ (2*B) _,←prod_const]
  exact Nat.mul_le_mul h (monoProd fun i r => short (g.hi _ (mem_range.mp (s r))))

lemma binary (x : ℕ → ℕ) (h : ∀ i ∈ S,2≤ x i) : 2^S.card ≤ ∏ i ∈ S,x i := by
  rw [←prod_const]
  exact monoProd h

#print axioms total
#print axioms select
#print axioms price
#print axioms binary
end
end SigmaDunlin

/- Primes outside the allowed residue classes can only be paid for by exceptional numerators or the denominator. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def exceptions (ℓ : ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  (range n).filter fun i => ¬Shape ℓ (c i)

def irregular (ℓ : ℕ) (c : ℕ → ℕ) (n : ℕ) :=
  (range n).filter fun i => ¬Regular ℓ (c i)

lemma foreign (l : ℓ.Prime) (g : Window c B n d) (h : d≤2^m) :
    (irregular ℓ c n).card ≤ m+(2*B+1)*(exceptions ℓ c n).card := by
  let W := irregular ℓ c n
  let E := exceptions ℓ c n
  let T := (range n) \ E
  let S := W \ E
  have wn : W ⊆ range n := filter_subset _ _
  have ew : E ⊆ W := by
    intro i r
    obtain ⟨a,b⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨a,fun v => b v.1⟩
  have en := ew.trans wn
  have sn : S ⊆ range n := sdiff_subset.trans wn
  have known (i) (v : i ∈ range n) (u : i ∉ E) : Shape ℓ (c i) :=
    of_not_not fun t => u (mem_filter.mpr ⟨v,t⟩)
  have bad (i) (v : i ∈ S) : ∃ p ∈ (c i).primeFactors,¬Allowed ℓ p := by
    by_contra! a
    obtain ⟨r,u⟩ := mem_sdiff.mp v
    exact (mem_filter.mp r).2 ⟨known i (wn r) u,a⟩
  choose! x z q using bad
  have p (i) (v : i ∈ S) := Nat.prime_of_mem_primeFactors (z i v)
  have a := select (x:=x) g sn (show T⊆range n from sdiff_subset)
    (fun i u => Nat.dvd_of_mem_primeFactors (z i u))
  have u : (range n) \ T=E := by
    ext i
    simp only [T,mem_sdiff]
    by_cases r : i∈E
    · simp [r,en r]
    simp [r]
  rw [u] at a
  have cp : (∏ i ∈ S,x i).Coprime (total c T) := by
    apply Nat.Coprime.prod_left
    intro i r
    apply Nat.Coprime.prod_right
    intro j t
    obtain ⟨v,w⟩ := mem_sdiff.mp t
    have := g.lo j (mem_range.mp v)
    exact avoid l (by omega) (known j v w) (p i r) (q i r)
  obtain ⟨f,b⟩ := price g en h
  have e := (binary (S:=S) x fun i t => (p i t).two_le).trans
    ((Nat.le_of_dvd f (cp.dvd_of_dvd_mul_right a)).trans b)
  have j := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp e
  have k : S.card + E.card = W.card := card_sdiff_add_card_eq_card ew
  change W.card ≤ m+(2*B+1)*E.card
  rw [add_mul,one_mul]
  omega

#print axioms exceptions
#print axioms irregular
#print axioms foreign
end
end SigmaDunlin

/- A clean index contributes a fixed factor even after all possible cancellation. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

lemma twice (j : 3^k ≤ 2^k*2^u) : k ≤ 2*u := by
  have t : (2:ℕ)^k*(2^k)^2 ≤ (3^k)^2 := by
    rw [←pow_mul,mul_comm k 2,pow_mul,←mul_pow,
      ←pow_mul,mul_comm k 2,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have y := t.trans (Nat.pow_le_pow_left j 2)
  rw [mul_pow,mul_comm (2^k) ((2^k)^2),←pow_mul _ u, mul_comm u] at y
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
    (le_of_mul_le_mul_left y (by positivity))

lemma clean_count (l : ℓ.Prime) (a : 3≤ℓ) (g : Window c B n d) (h : d≤2^m)
    (s : S⊆range n) (e : ∀ i ∈ S,Clean ℓ (c i)) :
    S.card≤2*(m+2*B*((range n) \ S).card) := by
  choose! k v j b using fun i (t : i ∈ S) => strip a (e i t) (g.lo i (mem_range.mp (s t)))
  let R := (range n) \ S
  let C := ∏ i ∈ S,c i
  let U := ∏ i ∈ S,v i
  let F := ∑ i ∈ S,k i
  have cp : C.Coprime (ℓ^F) := by
    apply Nat.Coprime.pow_right
    exact Nat.Coprime.prod_left fun i r => (l.coprime_iff_not_dvd.mpr (e i r).2).symm
  have y : total c S=ℓ^F*U := by
    unfold total F U
    rw [←prod_pow_eq_pow_sum,←prod_mul_distrib]
    exact prod_congr rfl j
  have t := select (x:=c) g s s (fun _ _ => dvd_rfl)
  rw [y,show d*total c R*(ℓ^F*U)=U*(d*total c R)*ℓ^F by ring] at t
  have d₁ : C ∣ U*(d*total c R) := cp.dvd_of_dvd_mul_right t
  obtain ⟨pos,z⟩ := price g (show R⊆range n from sdiff_subset) h
  have u : 0< U := by
    apply prod_pos
    intro i r
    have w := g.lo i (mem_range.mp (s r))
    have y₁ := sigma_pos 1 (c i) (by omega)
    rw [j i r] at y₁
    exact Nat.pos_of_mul_pos_left y₁
  have r : 3^S.card*U≤2^S.card*C := by
    unfold U C
    rw [←prod_const,←prod_const,←prod_mul_distrib,←prod_mul_distrib]
    exact monoProd b
  have y₁ := Nat.le_of_dvd (Nat.mul_pos u pos) d₁
  apply twice
  apply le_of_mul_le_mul_right _ u
  apply r.trans
  exact (Nat.mul_le_mul_left _ (y₁.trans (Nat.mul_le_mul_left U z))).trans
    (by change 2^S.card*(U*2^(m+2*B*R.card))≤_; rw [mul_comm U,←mul_assoc])

#print axioms twice
#print axioms clean_count
end
end SigmaDunlin

/- Every interval has many departures from the exponent condition or a large reduced denominator. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def transitions (ℓ n : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ i, i+1< n → Regular ℓ (c i) → ¬ℓ∣c (i+1)

lemma cover (z : transitions ℓ n c) :
    ((range n) \ ((range n).filter fun i => Clean ℓ (c i))).card
      ≤ 1+2*(irregular ℓ c n).card := by
  let W := irregular ℓ c n
  have e : ((range n) \ ((range n).filter fun i => Clean ℓ (c i))) ⊆
      ({0} ∪ W) ∪ W.image Nat.succ := by
    intro i h
    obtain ⟨a,b⟩ := mem_sdiff.mp h
    by_cases t : Regular ℓ (c i)
    · cases i with
      | zero => simp
      | succ i =>
        apply mem_union_right
        apply mem_image_of_mem
        have u := mem_range.mp a
        refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩
        intro q
        exact b (mem_filter.mpr ⟨a,t,z i u q⟩)
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a,t⟩))
  apply (card_le_card e).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (card_union_le _ _) card_image_le).trans
  rw [card_singleton,two_mul,add_assoc]

theorem length (l : ℓ.Prime) (a : 3≤ℓ) (g : Window c B n d)
    (z : transitions ℓ n c) (h : d≤2^m) :
    n ≤ (8*B+4)*m + (4*B+1) + (4*B+1)*(4*B+2)*(exceptions ℓ c n).card := by
  let S := (range n).filter fun i => Clean ℓ (c i)
  have s : S⊆ range n := filter_subset _ _
  have v := clean_count l a g h s (fun _ i => (mem_filter.mp i).2)
  have k := card_sdiff_add_card_eq_card s
  rw [card_range] at k
  have e := (cover z).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (foreign l g h)) 1)
  let F := (exceptions ℓ c n).card
  calc
    n = ((range n) \ S).card + S.card := k.symm
    _ ≤ ((range n) \ S).card + 2*(m+2*B*((range n) \ S).card) := Nat.add_le_add_left v _
    _ = 2*m+(4*B+1)*((range n) \ S).card := by ring
    _ ≤ 2*m+(4*B+1)*(1+2*(m+(2*B+1)*F)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _
    _ = _ := by unfold F;ring

#print axioms transitions
#print axioms cover
#print axioms length
end
end SigmaDunlin

/- Simultaneous lower bounds on the number of exceptions for every odd prime. -/

namespace SigmaDunlin
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
variable {p q r a b h ℓ k m n i j d t u v w B K : ℕ}
variable {c x : ℕ → ℕ} {S T : Finset ℕ}

def span (B : ℕ) :=
  (8*B+4)+(4*B+1)+(4*B+1)*(4*B+2)+1

theorem many (l : ℓ.Prime) (a : 3≤ℓ) (g : Window c B (span B*m) d)
    (z : transitions ℓ (span B*m) c) (h : d≤2^m) (v : 0< m) :
    m < (exceptions ℓ c (span B*m)).card := by
  by_contra! e
  have t := (length l a g z h).trans (Nat.add_le_add
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right (4*B+1) v) _)
    (Nat.mul_le_mul_left _ e))
  unfold span at t
  rw [add_mul,add_mul,add_mul,one_mul] at t
  omega

def den (c : ℕ → ℕ) (n : ℕ) :=
  (∏ i ∈ range n,c i) / (∏ i ∈ range n,c i).gcd (total c (range n))

structure Chain (c : ℕ → ℕ) (B n : ℕ) : Prop where
  lo : ∀ i< n,1< c i
  hi : ∀ i< n,c i≤2^B
  step : ∀ i,i+1< n → ∃ p q : ℕ, (c i).Coprime p ∧ σ 1 (c i)*(p+1)=c (i+1)*q+1

lemma Chain.window (s : Chain c B n) : Window c B n (den c n) := by
  let D := ∏ i ∈ range n,c i
  let A := total c (range n)
  have u : 0< D := by
    apply prod_pos
    intro i r
    have := s.lo i (mem_range.mp r)
    omega
  refine ⟨s.lo,s.hi,Nat.div_pos (Nat.le_of_dvd u (Nat.gcd_dvd_left D A)) (Nat.gcd_pos_of_pos_left _ u),?_⟩
  change D ∣ D/D.gcd A * A
  exact (dvd_of_eq (Nat.div_mul_cancel (Nat.gcd_dvd_left D A)).symm).trans
    (mul_dvd_mul_left _ (Nat.gcd_dvd_right D A))

lemma Chain.trans (s : Chain c B n) (l : ℓ.Prime) : transitions ℓ n c := by
  intro i t r d
  obtain ⟨p,q,w,h⟩ := s.step i t
  exact edge l r (s.lo i (by omega)) w h (dvd_mul_of_dvd_left d q)

theorem frequency (s : Chain c B (span B*m)) (h : den c (span B*m)≤2^m)
    (v : 0< m) (l : ℓ.Prime) (a : 3≤ℓ) :
    m < (exceptions ℓ c (span B*m)).card :=
  many l a s.window (s.trans l) h v

#print axioms span
#print axioms many
#print axioms den
#print axioms Chain.window
#print axioms Chain.trans
#print axioms frequency
end
end SigmaDunlin
