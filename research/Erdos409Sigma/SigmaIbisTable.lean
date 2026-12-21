import SigmaIbisFinite

/-! An additive weight table for all even exponents with successor divisible by three, and a finite region of the remaining exponents. -/

/- A sixth-power estimate lets us compare additive scores without using real logarithms. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

lemma sixth (g : p.Prime) (l : 5≤ p) (e : ℕ) :
    (σ 1 (p^e))^6 ≤ p^(6*e+1) := by
  have m : (σ 1 (p^e))*(p-1)≤ p*p^e := by
    rw [geometric g,pow_succ']
    exact Nat.sub_le ..
  have f : 4*σ 1 (p^e) ≤ 5*p^e := by
    apply le_of_mul_le_mul_right _ (show 0< p-1 by omega)
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left 4 m).trans
    rw [←mul_assoc,mul_right_comm 5]
    exact Nat.mul_le_mul_right _ (by omega)
  have a := Nat.pow_le_pow_left f 6
  rw [mul_pow,mul_pow,←pow_mul,mul_comm e] at a
  apply le_of_mul_le_mul_left _ (show (0:ℕ)<4^6 by decide)
  apply a.trans
  rw [pow_succ' p (6*e),←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

lemma compare (v : 1< p) (u : (2^a)^6 ≤ p^b) (l : p^d ≤ 2^m)
    (t : b < d*6) : a< m := by
  by_contra! h
  have i := l.trans (Nat.pow_le_pow_right (by decide) h)
  have y := Nat.pow_le_pow_left i 6
  rw [←pow_mul] at y
  exact (Nat.pow_lt_pow_right v t).not_ge (y.trans u)

#print axioms sixth
#print axioms compare
end
end SigmaIbis

/- Two separate power estimates give the strict drops on and off the table. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

lemma large_key (f : 5≤ p) (y : u^6≤ p^(6*n-5)) (z : v^3 ≤ (p^n)^5)
    (r : 0< n) (l : e+1=3*n) (s : p^24≤2^k)
    (b : 2^a ≤ u^29) (c : 2^m ≤ v^25) :
    a+m< e*k := by
  have j : p^(24*e) ≤ 2^(e*k) := by
    rw [pow_mul,mul_comm e k,pow_mul]
    exact Nat.pow_le_pow_left s e
  apply compare (by omega) (b:=(6*n-5)*29+n*5*50) _ j (by omega)
  rw [pow_add (2:ℕ)]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul b c) 6).trans
  rw [mul_pow,pow_add p,←pow_mul,←pow_mul,mul_comm 29 6,pow_mul u 6 29,
    show (25:ℕ)*6=3*50 by decide,pow_mul v 3 50,pow_mul p _ 29,pow_mul p _ 50,pow_mul p n 5]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left y _) (Nat.pow_le_pow_left z _)

lemma default_key (f : 5≤ p) (y : u^6≤ p^(6*n-5)) (z : (u*v)^6≤ p^(6*e+1))
    (r : 0< n) (l : e+1=3*n) (s : p^28≤2^k)
    (b : 2^a ≤ u^29) (c : 2^m ≤ v^25) :
    a+m< e*k := by
  have j : p^(28*e) ≤ 2^(e*k) := by
    rw [pow_mul,mul_comm e k,pow_mul]
    exact Nat.pow_le_pow_left s e
  apply compare (by omega) (b:=(6*n-5)*4+(6*e+1)*25) _ j (by omega)
  rw [pow_add (2:ℕ)]
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul b c) 6).trans
  rw [show u^29*v^25=u^4*(u*v)^25 by ring,mul_pow,←pow_mul,←pow_mul,
    mul_comm 4 6,mul_comm 25 6,pow_mul u 6 4,pow_mul (u*v) 6 25,
    pow_add p,pow_mul p _ 4,pow_mul p _ 25]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left y _) (Nat.pow_le_pow_left z _)

#print axioms large_key
#print axioms default_key
end
end SigmaIbis

/- Only positively scored primes in class one can charge the norm. At a marked input the charge is clipped by the finite modulus. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

structure Good (w : ℕ → ℕ) (S : ListQ) : Prop where
  high : ∀ q : ℕ, q.Prime → 2^w q ≤ q^29
  low : ∀ q : ℕ, q.Prime → q%3=1 → 2^w q ≤ q^25
  list : Listed w S

variable {S : ListQ}

lemma fixed_pos (b : fixed S M=true) : 0<M := by
  rw [fixed,Bool.and_eq_true] at b
  exact of_decide_eq_true b.1

lemma norm (v : Good w S) (z : ¬3∣tri m) : 2^score w (tri m) ≤ (tri m)^25 :=
  scale (tri_pos _) (fun q r h => v.low q r (class_one r h z).1)

lemma sparse (v : Good w S) (z : ¬3∣tri (p^n)) (u : 0< n) (y : 1< p)
    (b : fixed S M=true) (f : checkPow p S=true) :
    2^score w (tri (p^n)) ≤ (Nat.gcd (tri (p^n)) (M*n))^25 := by
  have r : 0< M := fixed_pos b
  apply clipped (tri_pos _) (mul_pos r u)
    (fun q t h => v.low q t (class_one t h z).1)
  intro q a h e
  have l := class_one a h z
  obtain ⟨k,d⟩ := v.list q a l.1 e
  rw [Nat.factorization_mul r.ne' u.ne',Finsupp.add_apply]
  exact (valuation a l.2 h y u).trans (Nat.add_le_add_right (cap_test b y f d a l.2) _)

lemma member (v : Good w S) (g : p.Prime) (t : 5≤ p) (s : p^24≤2^w p)
    (b : fixed S M=true) (f : checkPow p S=true) (c : sweep M p k=true)
    (l : first p ≤ n) (u : Odd n) (a : e+1=3*n) (z : ¬3∣σ 1 (p^e)) :
    Drops w p e := by
  have n₀ : 0< n := by omega
  have j := split g n₀ a
  have d : ¬3∣tri (p^n) := fun h => z (j ▸ dvd_mul_of_dvd_right h _)
  have r : 0<σ 1 (p^(n-1)) := sigma_pos 1 _ (pow_pos g.pos _).ne'
  have i := sixth g t (n-1)
  rw [show 6*(n-1)+1=6*n-5 by omega] at i
  have p₀ : 0< M := fixed_pos b
  rw [Drops,j,SigmaSandpiper.mul w r (tri_pos _)]
  exact large_key t i (global g.two_le p₀ c l u) n₀ a s
    (scale r (fun q h _ => v.high q h)) (sparse v d n₀ g.one_lt b f)

lemma ordinary (v : Good w S) (g : p.Prime) (t : 5≤ p) (s : p^28≤2^w p)
    (a : e+1=3*n) (z : ¬3∣σ 1 (p^e)) : Drops w p e := by
  have n₀ : 0< n := by omega
  have j := split g n₀ a
  have d : ¬3∣tri (p^n) := fun h => z (j ▸ dvd_mul_of_dvd_right h _)
  have r : 0<σ 1 (p^(n-1)) := sigma_pos 1 _ (pow_pos g.pos _).ne'
  have i := sixth g t (n-1)
  rw [show 6*(n-1)+1=6*n-5 by omega] at i
  have y := sixth g t e
  rw [j] at y
  rw [Drops,j,SigmaSandpiper.mul w r (tri_pos _)]
  exact default_key t i y n₀ a s (scale r (fun q h _ => v.high q h)) (norm v d)

#print axioms Good
#print axioms fixed_pos
#print axioms norm
#print axioms sparse
#print axioms member
#print axioms ordinary
end
end SigmaIbis

/- The finite rows and the norm tests together cover all even exponents in the larger range. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (Table gap clear Tail)
variable {S : ListQ}

def Full (w : ℕ → ℕ) (B p : ℕ) :=
  ∀ e, 2≤ e → Even e → (p^(e-1)≤ B ∨ 3∣e+1) → Row w p e

def Complete (B : ℕ) (w : ℕ → ℕ) :=
  ∀ p : ℕ, p.Prime → 5≤ p → Full w B p

lemma enough (u : 5^13≤ B) (l : 2≤ e) (r : Even e) (v : e≠2)
    (h : B< p^(e-1)) (s : e+1=3*n) : first p ≤ n ∧ Odd n := by
  rw [Nat.even_iff] at r
  have a : Odd n := by rw [Nat.odd_iff];omega
  refine ⟨?_,a⟩
  unfold first
  split
  next t =>
    by_contra! f
    subst p
    have j : e-1≤13 := by omega
    exact h.not_ge ((Nat.pow_le_pow_right (by decide : (0:ℕ)<5) j).trans u)
  omega

def Beyond (w : ℕ → ℕ) (S : ListQ) (p v : ℕ) :=
  Good w S → p.Prime → 5≤ p → w p=v → ∀ e n : ℕ,
    e+1=3*n → first p≤ n → Odd n → ¬3∣σ 1 (p^e) → Drops w p e

theorem skipped (w : ℕ → ℕ) (S : ListQ) (p v : ℕ)
    (t : (p-1)%3=0) : Beyond w S p v := by
  intro _ g _ _ e n r _ _ z
  exact (z (SigmaDunlin.gives g (Nat.dvd_of_mod_eq_zero t) ⟨_,r⟩)).elim

theorem extend (w : ℕ → ℕ) (S : ListQ) (M p v k : ℕ) (t : p^24≤2^v)
    (b : fixed S M=true) (f : checkPow p S=true) (c : sweep M p k=true) :
    Beyond w S p v := by
  intro a g l r e n z q y i
  rw [←r] at t
  exact member a g l t b f c q y z i

lemma full_case (r : Good w S) (t : Tail w B p 2) (j : Beyond w S p v) (u : 5^13≤ B)
    (g : p.Prime) (z : 5≤ p) (m : w p=v) : Full w B p := by
  intro e l a d f y
  by_cases b : e=2 ∨ p^(e-1)≤ B
  · exact t e l a b f y
  push Not at b
  obtain ⟨n,x⟩ := d.resolve_left b.2.not_ge
  obtain ⟨i,v⟩ := enough u l a b.1 b.2 x
  exact j r g z m e n x i v y

#print axioms Full
#print axioms Complete
#print axioms enough
#print axioms Beyond
#print axioms skipped
#print axioms extend
#print axioms full_case
end
end SigmaIbis

/- The default score deals with every missing key and the table records every positively scored prime in class one. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (Table gap clear Tail)
variable {S : ListQ}

def base (p : ℕ) := if p%3=1 then 0 else Nat.log 2 (p^29)

def rank : Table → ℕ → ℕ
  | .tip,q => base q
  | .atKey p v l r,q => if q< p then rank l q else if p< q then rank r q else v

def Sane (S : ListQ) (p v : ℕ) :=
  2^v≤ p^29 ∧ (p%3=1 → 2^v≤ p^25 ∧ ∃ k,(p,k)∈S)

def checkKey (S : ListQ) (p v : ℕ) : Bool :=
  decide (2^v≤ p^29) && ((p%3 != 1) ||
    (decide (2^v≤ p^25) && S.any fun q => q.1 == p))

lemma sane (t : checkKey S p v=true) : Sane S p v := by
  simp only [checkKey,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,bne_iff_ne,
    List.any_eq_true,beq_iff_eq] at t
  refine ⟨t.1,fun h => ?_⟩
  have v := t.2.resolve_left (not_not.mpr h)
  obtain ⟨⟨q,k⟩,a,e⟩ := v.2
  change q=p at e
  subst q
  exact ⟨v.1,_,a⟩

lemma base_big (g : p.Prime) (r : p%3 ≠ 1) : p^28 ≤ 2^base p := by
  simp only [base,r,↓reduceIte]
  have h := Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) (p^29)
  rw [pow_succ 2,pow_succ p 28] at h
  have j := Nat.mul_le_mul_left (p^28) g.two_le
  exact (lt_of_mul_lt_mul_right (j.trans_lt h) (by decide : (0:ℕ)≤2)).le

lemma base_good (S : ListQ) : Good base S where
  high q g := by
    unfold base
    split
    · rw [pow_zero];exact pow_pos g.pos _
    exact Nat.pow_log_le_self _ (pow_pos g.pos _).ne'
  low q g v := by simp only [base,v,↓reduceIte,pow_zero];exact pow_pos g.pos _
  list q _ v h := by simp only [base,v,↓reduceIte] at h;omega

lemma fork {l r : Table} (t : Sane S p v) (u : Good (rank l) S) (b : Good (rank r) S) :
    Good (rank (.atKey p v l r)) S where
  high q g := by
    rw [rank];split
    · exact u.high q g
    split
    · exact b.high q g
    exact (show p=q by omega) ▸ t.1
  low q g h := by
    rw [rank];split
    · exact u.low q g h
    split
    · exact b.low q g h
    have e : p=q := by omega
    subst q;exact (t.2 h).1
  list q g h f := by
    rw [rank] at f
    split at f
    · exact u.list q g h f
    split at f
    · exact b.list q g h f
    have e : p=q := by omega
    subst q;exact (t.2 h).2

#print axioms base
#print axioms rank
#print axioms Sane
#print axioms checkKey
#print axioms sane
#print axioms base_big
#print axioms base_good
#print axioms fork
end
end SigmaIbis

/- A binary tree combines finite inequalities with the unbounded tests. Missing intervals are certified by composite witnesses. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}
open SigmaSandpiper (Table gap clear Tail)
variable {S : ListQ}

def Covers (w : ℕ → ℕ) (S : ListQ) (B a b : ℕ) (T : Table) :=
  Good (rank T) S ∧ (Good w S → 5^13≤ B → ∀ p : ℕ, p.Prime → 5≤ p → a≤ p → (b=0 ∨ p< b) →
    w p=rank T p → Full w B p)

theorem leaf (w : ℕ → ℕ) (S : ListQ) (B a b : ℕ) (s : List ℕ) (h : gap s B a b=true) :
    Covers w S B a b .tip := by
  refine ⟨base_good S,?_⟩
  intro v _ p g f u z r e k t l _ y
  have d : 3∣e+1 := by
    rcases l with b|b
    · by_cases p₀ : e=2
      · subst e;exact dvd_refl 3
      have w : 3≤ e-1 := by have := Nat.even_iff.mp t;omega
      exact ((clear h g u z).not_ge ((Nat.pow_le_pow_right g.pos w).trans b)).elim
    exact b
  obtain ⟨n,j⟩ := d
  have m : p%3≠1 := by
    intro i
    exact y (SigmaDunlin.gives g (by omega) ⟨_,j⟩)
  have i : p^28≤2^w p := by rw [r,rank];exact base_big g m
  exact ordinary v g f i j y

theorem branch (w : ℕ → ℕ) (S : ListQ) (B a b p v : ℕ) {L R : Table}
    (g : checkKey S p v=true) (j : Beyond w S p v) (t : Tail w B p 2)
    (l : Covers w S B a p L) (r : Covers w S B (p+1) b R) :
    Covers w S B a b (.atKey p v L R) := by
  refine ⟨fork (sane g) l.1 r.1,?_⟩
  intro y d q g f u z h
  rw [rank] at h
  split at h
  · exact l.2 y d q g f u (Or.inr (by assumption)) h
  split at h
  · exact r.2 y d q g f (by omega) z h
  have a : p=q := by omega
  subst q
  exact full_case y t j d g f h

theorem root (B : ℕ) (S : ListQ) (T : Table) (u : 5^13≤ B)
    (h : Covers (rank T) S B 5 0 T) : Complete B (rank T) :=
  fun p g v => h.2 h.1 u p g v v (Or.inl rfl) rfl

#print axioms Covers
#print axioms leaf
#print axioms branch
#print axioms root
end
end SigmaIbis
