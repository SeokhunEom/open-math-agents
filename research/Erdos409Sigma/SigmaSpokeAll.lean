import Mathlib

/-! A quantitative restriction on constant runs with two squared primes. The support law used in the last section is supplied separately in SigmaSpokeProof. -/

/- A local bound on constant stretches of repeated prime powers in the sigma-minus-one orbit. -/

/- Normal form and strict growth from the same author's R2.H2.R1 reduction. -/

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/262203 by SeokhunEom.
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat
theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega

#print axioms normal_form
#print axioms no_three
#print axioms strict_step
end
end SigmaExtension

namespace SigmaExtension
noncomputable section
open Finset Function
open scoped Classical

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

variable {c x : ℕ → ℕ} {i j k l n d B : ℕ}
variable {m a b p : ℕ}

def Allowed (n : ℕ) := ∀ a b : ℕ, n=a*b → a.Coprime b →
  a%12∈({0,1,4,9} : Finset ℕ)

def rad (n : ℕ) := UniqueFactorizationMonoid.radical n


def rootOf (n : ℕ) := n / rad n

lemma sigma_bound (n : ℕ) : σ 1 n≤ n^2 := by
  rw [sigma_one_apply,pow_two]
  calc
    _ ≤ ∑ _∈n.divisors, n := sum_le_sum fun _ h => Nat.divisor_le h
    _ = n.divisors.card*n := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.card_divisors_le_self _)


def price (n : ℕ) := n*(σ 1 n-1)

lemma ordinary {c p x y : ℕ} (cp : 0< c) (pr : p.Prime) (co : c.Coprime p)
    (eq : x=c*p) (step : y+1=σ 1 x) : c*y=σ 1 c*x+price c := by
  rw [eq,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 p=p+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow pr)] at step
  rw [eq,price]
  have pos := sigma_pos 1 _ cp.ne'
  have z : y=σ 1 c*p+(σ 1 c-1) := by rw [mul_add,mul_one] at step; omega
  rw [z]
  ring


structure Orbit (x : ℕ → ℕ) : Prop where
  pos : ∀ i, 1< x i
  no : ∀ i, ¬ (x i).Prime
  ok : ∀ i, Allowed (x i)
  step : ∀ i, x (i+1)=σ 1 (x i)-1

lemma Orbit.increasing (h : Orbit x) : StrictMono x := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [h.step]
  exact strict_step (h.pos i) (h.no i)

lemma Orbit.next (h : Orbit x) (i : ℕ) : Allowed (σ 1 (x i)-1) := by
  rw [←h.step]
  exact h.ok _


lemma sigma_ge {x : ℕ} (hx : 1 < x) : x+1 ≤ σ 1 x := by
  have sub : ({x,1} : Finset ℕ) ⊆ x.divisors := by
    simp [Finset.insert_subset_iff,Nat.mem_divisors,show x≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f:=id) sub
  simpa [hx.ne',←sigma_one_apply] using h



#print axioms sigma_bound
#print axioms ordinary
#print axioms sigma_ge
#print axioms Orbit.increasing
end
end SigmaExtension

/- A bounded ratio gives a unique bounded square cofactor in a prime-free orbit. -/

/- Recover the bounded square cofactor using a gcd, including arbitrary prime powers. -/

namespace SigmaPlover
noncomputable section
open Finset SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x : ℕ → ℕ} {i j a p c b B n : ℕ}

def body (n : ℕ) := n.gcd (rootOf n ^ 2)

lemma base (h : n = p*b^2) (d : 0 < n) : b ∣ rootOf n := by
  have q : n ∣ (p*b)^2 := by
    exact ⟨p,by rw [h];ring⟩
  have a := radical_dvd_radical q (by
    intro e
    have t : p*b=0 := by simpa using e
    have y : n=0 := by rw [h,sq,←mul_assoc,t,zero_mul]
    omega)
  rw [radical_pow _ (by decide : 2≠0)] at a
  have u : rad n ∣ p*b := a.trans radical_dvd_self
  rw [rootOf,Nat.dvd_div_iff_mul_dvd (show rad n ∣ n from radical_dvd_self)]
  exact (mul_dvd_mul_right u b).trans (by rw [mul_assoc,h,sq])

lemma positive (h : 0 < n) : 0 < rootOf n :=
  Nat.div_pos (Nat.radical_le_self_iff.mpr h.ne') (Nat.radical_pos n)


def block (t : ℕ) := t*rad t

lemma identify (h : 0 < n) : body n=block (rootOf n) := by
  have p := positive h
  have m : rad (rootOf n) ∣ rad n := radical_dvd_radical
    (Nat.div_dvd_of_dvd (show rad n ∣ n from radical_dvd_self)) h.ne'
  have o : Squarefree ((rad n).gcd (rootOf n)) :=
    Squarefree.squarefree_of_dvd (Nat.gcd_dvd_left ..) UniqueFactorizationMonoid.squarefree_radical
  have u : (rad n).gcd (rootOf n) = rad (rootOf n) :=
    Nat.dvd_antisymm ((UniqueFactorizationMonoid.dvd_radical_iff o.isRadical p.ne').mpr
      (Nat.gcd_dvd_right ..)) (Nat.dvd_gcd m radical_dvd_self)
  have v : rootOf n*rad n=n := Nat.div_mul_cancel (show rad n ∣ n from radical_dvd_self)
  calc
    body n = (rootOf n*rad n).gcd (rootOf n*rootOf n) := by rw [v,←sq];rfl
    _ = block (rootOf n) := by rw [Nat.gcd_mul_left,u];rfl

#print axioms block
#print axioms identify
end
end SigmaPlover

/- Restrictions on every recurrent suffix of the repeated-factor word in an admissible orbit. -/

/- A term without a simple prime factor is exactly the product of its repeated prime powers. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma divisor (n : ℕ) : body n ∣ n := Nat.gcd_dvd_left _ _

lemma full (v : 0 < n) (r : n = p*b^2) (d : p ∣ b) : body n=n := by
  have e : n ∣ b^3 := by rw [r,pow_succ' b 2];exact mul_dvd_mul d dvd_rfl
  have a := radical_dvd_radical e (by
    intro z
    have y : b=0 := by simpa using z
    rw [y] at r;norm_num at r;omega)
  rw [radical_pow _ (by decide : 3≠0)] at a
  have q : p*b ∣ rootOf n := by
    rw [rootOf,Nat.dvd_div_iff_mul_dvd (show rad n ∣ n from radical_dvd_self),mul_comm (rad n)]
    exact (mul_dvd_mul_left (p*b) (show rad n ∣ b from a.trans radical_dvd_self)).trans
      (show p*b*b ∣ n by rw [mul_assoc,r,sq])
  have z : n ∣ (p*b)^2 := ⟨p,by rw [r];ring⟩
  exact Nat.dvd_antisymm (divisor _) (Nat.dvd_gcd dvd_rfl (z.trans (pow_dvd_pow_of_dvd q 2)))

lemma part (v : 0 < n) (r : n = p*b^2) (q : p.Prime) (e : body n≠n) :
    n=body n*p ∧ (body n).Coprime p := by
  have g : b^2 ∣ body n :=
    Nat.dvd_gcd (by rw [r];exact Nat.dvd_mul_left ..) (pow_dvd_pow_of_dvd (base r v) _)
  have w : body n ∣ p*b^2 := by rw [←r];exact divisor n
  obtain ⟨z,f⟩ := g
  have l : 0 < b^2 := pos_of_mul_pos_right (r ▸ v : 0 < p*b^2) (Nat.zero_le _)
  rw [f,mul_comm p] at w
  rcases (Nat.dvd_prime q).mp (Nat.dvd_of_mul_dvd_mul_left l w) with h|h
  · have cop : p.Coprime b := q.coprime_iff_not_dvd.mpr (fun d => e (full v r d))
    rw [f,h,mul_one]
    exact ⟨r.trans (mul_comm ..),cop.symm.pow_left _⟩
  exact (e (f.trans (by rw [h,mul_comm];exact r.symm))).elim

#print axioms divisor
#print axioms full
#print axioms part
end
end SigmaOuzel

/- Split every term into its repeated prime powers and at most one simple prime. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

def Row (n : ℕ) := ∃ p,p.Prime ∧ (body n).Coprime p ∧ n=body n*p

lemma shape (o : Orbit x) (e : body (x i) ≠ x i) : Row (x i) := by
  have v := Nat.zero_lt_of_lt (o.pos i)
  have a : ¬IsSquare (x i) := by
    rintro ⟨b,f⟩
    exact e (full v (p:=1) (b:=b) (by rw [one_mul,sq];exact f) (one_dvd _))
  obtain ⟨p,m,u,pr,_,_,_,r,_,⟨t,g⟩⟩ := normal_form v.ne' (o.ok i) (o.next i) a
  have w : x i=p*(p^t*u)^2 := by rw [r,g,pow_succ,pow_mul,mul_pow];ring
  exact ⟨p,pr,(part v w pr e).2,(part v w pr e).1⟩

lemma big (o : Orbit x) (i : ℕ) : 1 < body (x i) := by
  by_cases e : body (x i) = x i
  · rw [e];exact o.pos _
  obtain ⟨p,q,_,u⟩ := shape o e
  by_contra! w
  have h : 0 < body (x i) := Nat.gcd_pos_of_pos_left _ (Nat.zero_lt_of_lt (o.pos i))
  rw [show body (x i)=1 by omega,one_mul] at u
  exact o.no i (u.symm ▸ q)

lemma succ (o : Orbit x) (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
  rw [o.step]
  have := sigma_ge (o.pos i)
  omega

lemma affine (o : Orbit x) (r : Row (x i)) :
    body (x i)*x (i+1)=σ 1 (body (x i))*x i+price (body (x i)) := by
  obtain ⟨p,h,f,t⟩ := r
  exact ordinary (Nat.zero_lt_of_lt (big o _)) h f t (succ o i)

#print axioms Row
#print axioms shape
#print axioms big
#print axioms succ
#print axioms affine
end
end SigmaOuzel

/- If the entire term consists of repeated prime powers then its next two labels cannot recur together. -/

namespace SigmaOuzel
noncomputable section
open Finset Function SigmaExtension
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body base positive block)
open UniqueFactorizationMonoid (radical_pow radical_dvd_self radical_dvd_radical)
variable {x c : ℕ → ℕ} {i j a p b u n m d k l B : ℕ}

lemma not_prime (n : ℕ) (u : 0 < n) : ¬(body n).Prime := by
  rw [SigmaPlover.identify u,block]
  have z := positive u
  intro h
  have g : rootOf n = 1 ∨ rootOf n=rootOf n*rad (rootOf n) :=
    (Nat.dvd_prime h).mp (dvd_mul_right _ _)
  have e : rootOf n=1 := by
    rcases g with j|j
    · exact j
    have a : rad (rootOf n)=1 := Nat.eq_of_mul_eq_mul_left z (by rw [mul_one];exact j.symm)
    have b := Nat.radical_eq_one_iff.mp a
    omega
  have v := h.one_lt
  simp [e,rad] at v

lemma evaluate (u : p.Prime) (w : (body n).Coprime p) (z : n=body n*p) :
    σ 1 n = σ 1 (body n)*(p+1) := by
  have t : σ 1 p=p+1 := by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p^1)=∑ r∈range (1+1),p^r from sigma_one_apply_prime_pow u)
  calc
    _ = σ 1 (body n*p) := congrArg (σ 1) z
    _ = _ := by rw [isMultiplicative_sigma.map_mul_of_coprime w,t]

lemma forced (o : Orbit x) (v : i < j) (h : body (x i)=body (x j))
    (k : body (x (i+1))=body (x (j+1))) : Row (x i) := by
  apply shape o
  intro e
  have t : body (x j)≠x j := by rw [←h,e];exact (o.increasing v).ne
  obtain ⟨p,q,r,s⟩ := shape o t
  have z := evaluate q r s
  rw [←h,e,←succ o i,←succ o j] at z
  have l : x (j+1) = x (i+1)*(p+1)+p := by
    rw [add_mul,one_mul] at z
    omega
  have m : body (x (i+1)) ∣ x (j+1) := k.symm ▸ divisor (x (j+1))
  rw [l] at m
  have w := (Nat.dvd_add_right (dvd_mul_of_dvd_left (divisor (x (i+1))) (p+1))).mp m
  have y := (Nat.dvd_prime q).mp w
  rcases y with b|b
  · have := big o (i+1);omega
  exact not_prime _ (Nat.zero_lt_of_lt (o.pos (i+1))) (b.symm ▸ q)

#print axioms not_prime
#print axioms evaluate
#print axioms forced
end
end SigmaOuzel

/- An affine block on integral states. The centered value records all powers of the reduced slope at both endpoints. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical

structure Aff where
  d : ℕ
  a : ℕ
  y : ℕ
  pos : 0 < d
  up : d ≤ a

namespace Aff

def slopeN (F : Aff) := F.a / F.a.gcd F.d
def slopeD (F : Aff) := F.d / F.a.gcd F.d
def gap (F : Aff) := F.a - F.d
def mass (F : Aff) (x : ℕ) := F.gap*x + F.y
def Step (F : Aff) (x y : ℕ) := F.d*y=F.a*x+F.y
def Along (F : Aff) (X : ℕ → ℕ) (i r : ℕ) :=
  ∀ t < r, F.Step (X (i+t)) (X (i+t+1))

variable {F : Aff} {X : ℕ → ℕ} {i r x y : ℕ}

lemma top_pos (F : Aff) : 0 < F.a := F.pos.trans_le F.up

lemma coprime (F : Aff) : F.slopeN.Coprime F.slopeD :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ F.top_pos)

lemma mass_step (h : F.Step x y) : F.slopeD * F.mass y = F.slopeN * F.mass x := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left F.d F.top_pos)
  unfold slopeD slopeN mass
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _),
      ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
  have e := Nat.sub_add_cancel F.up
  change F.gap + F.d = F.a at e
  unfold Step at h
  linear_combination F.gap*h + F.y*e

lemma transfer (h : F.Along X i r) :
    F.slopeD^r * F.mass (X (i+r)) = F.slopeN^r * F.mass (X i) := by
  induction r with
  | zero => simp
  | succ n ih =>
    have g := ih (fun t ht => h t (by omega))
    rw [← Nat.add_assoc, pow_succ, mul_assoc, mass_step (h n (by omega)),
      mul_left_comm, g, ← mul_assoc, ← pow_succ']

lemma endpoints (h : F.Along X i r) :
    F.slopeD^r ∣ F.mass (X i) ∧ F.slopeN^r ∣ F.mass (X (i+r)) := by
  have e := F.coprime.pow r r
  exact ⟨e.symm.dvd_of_dvd_mul_left ⟨_,(transfer h).symm⟩,
    e.dvd_of_dvd_mul_left ⟨_,transfer h⟩⟩

end Aff

#print axioms Aff.coprime
#print axioms Aff.mass_step
#print axioms Aff.transfer
#print axioms Aff.endpoints
end
end SigmaRotor

/- Cancellation across an arbitrary affine bridge forces a precise congruence of the two fixed points. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}

def overlap (F G : Aff) (r s : ℕ) := Nat.gcd (F.slopeN^r) (G.slopeD^s)

def lhs (F H G : Aff) := H.a * F.y * G.gap
def rhs (F H G : Aff) := (H.d * G.y + H.y * G.gap) * F.gap

lemma congruence (a : m ∣ F.mass x) (b : m ∣ G.mass y) (h : H.Step x y) :
    lhs F H G ≡ rhs F H G [MOD m] := by
  have u := (Nat.modEq_zero_iff_dvd.mpr a).mul_left (H.a*G.gap)
  have v := (Nat.modEq_zero_iff_dvd.mpr b).mul_left (H.d*F.gap)
  rw [mul_zero] at u v
  let c := H.a*G.gap*F.gap*x
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl c)
  have w : lhs F H G + c = H.a*G.gap*F.mass x := by
    unfold lhs c Aff.mass
    ring
  have t : rhs F H G + c = H.d*F.gap*G.mass y := by
    unfold rhs c Aff.mass
    unfold Aff.Step at h
    symm
    linear_combination F.gap*G.gap*h
  rw [w,t]
  exact u.trans v.symm

theorem bridge (a : F.Along X i r) (h : H.Step (X (i+r)) (X j))
    (b : G.Along X j s) :
    lhs F H G ≡ rhs F H G [MOD overlap F G r s] :=
  congruence ((Nat.gcd_dvd_left _ _).trans (Aff.endpoints a).2)
    ((Nat.gcd_dvd_right _ _).trans (Aff.endpoints b).1) h

theorem cap (a : F.Along X i r) (h : H.Step (X (i+r)) (X j))
    (b : G.Along X j s) (neq : lhs F H G ≠ rhs F H G) :
    overlap F G r s ≤ max (lhs F H G) (rhs F H G) := by
  by_contra! v
  exact neq ((bridge a h b).eq_of_lt_of_lt ((le_max_left _ _).trans_lt v)
    ((le_max_right _ _).trans_lt v))

#print axioms congruence
#print axioms bridge
#print axioms cap
end
end SigmaRotor

/- The composition preserves a common upper bound on centers. Its coefficient bound is multiplicative. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}

namespace Aff

def unit : Aff := ⟨1,1,0,by decide,by decide⟩
def comp (H F : Aff) : Aff := ⟨H.d*F.d,H.a*F.a,H.a*F.y+H.y*F.d,
  Nat.mul_pos H.pos F.pos,Nat.mul_le_mul H.up F.up⟩
def size (F : Aff) := F.a + F.y
def Below (H F : Aff) := H.y * F.gap ≤ H.gap * F.y

lemma unit_step (x : ℕ) : unit.Step x x := by simp [unit,Step]
lemma unit_below (F : Aff) : unit.Below F := by simp [unit,Below,gap]
lemma comp_step (u : F.Step x y) (v : H.Step y z) : (H.comp F).Step x z := by
  change H.d*F.d*z=H.a*F.a*x+(H.a*F.y+H.y*F.d)
  unfold Step at u v
  linear_combination H.a*u+F.d*v

lemma comp_size (F H : Aff) : (H.comp F).size ≤ H.size*F.size := by
  show H.a*F.a+(H.a*F.y+H.y*F.d) ≤ (H.a+H.y)*(F.a+F.y)
  rw [add_mul,mul_add,add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (F.up.trans (Nat.le_add_right _ _))) _) _

lemma comp_gap (F H : Aff) : (H.comp F).gap = H.a*F.gap + H.gap*F.d := by
  have e : F.gap+F.d=F.a := Nat.sub_add_cancel F.up
  have g : H.gap+H.d=H.a := Nat.sub_add_cancel H.up
  change H.a*F.a-H.d*F.d = _
  apply Nat.sub_eq_of_eq_add
  symm
  linear_combination H.a*e + F.d*g

lemma comp_below (u : F.Below G) (v : H.Below G) : (H.comp F).Below G := by
  unfold Below at *
  rw [comp_gap]
  change (H.a*F.y+H.y*F.d)*G.gap ≤ _
  calc
    _ = H.a*(F.y*G.gap)+(H.y*G.gap)*F.d := by ring
    _ ≤ H.a*(F.gap*G.y)+(H.gap*G.y)*F.d :=
      Nat.add_le_add (Nat.mul_le_mul_left _ u) (Nat.mul_le_mul_right _ v)
    _ = _ := by ring

end Aff

#print axioms Aff.comp_step
#print axioms Aff.comp_size
#print axioms Aff.comp_gap
#print axioms Aff.comp_below
end
end SigmaRotor

/- Compress any intervening word of affine transitions, with its coefficient bound and one-sided comparison intact. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}

def Word (u : ℕ → Aff) (i : ℕ) : ℕ → Aff
  | 0 => Aff.unit
  | k+1 => (u (i+k)).comp (Word u i k)

variable {u : ℕ → Aff}

def Path (u : ℕ → Aff) (X : ℕ → ℕ) := ∀ i, (u i).Step (X i) (X (i+1))

lemma run (w : Path u X) (i l : ℕ) : (Word u i l).Step (X i) (X (i+l)) := by
  induction l with
  | zero => exact Aff.unit_step _
  | succ k ih =>
    rw [Word,← Nat.add_assoc]
    exact Aff.comp_step ih (w _)

lemma control (b : ∀ t < l, (u (i+t)).size ≤ B) : (Word u i l).size ≤ B^l := by
  induction l with
  | zero => simp [Word,Aff.size,Aff.unit]
  | succ k ih =>
    rw [Word,pow_succ']
    exact (Aff.comp_size _ _).trans (Nat.mul_le_mul (b k (by omega)) (ih fun _ ht => b _ (by omega)))

lemma bound (b : ∀ t < l, (u (i+t)).Below F) : (Word u i l).Below F := by
  induction l with
  | zero => exact Aff.unit_below _
  | succ k ih =>
    rw [Word]
    exact Aff.comp_below (ih fun _ ht => b _ (by omega)) (b k (by omega))

lemma constant (w : Path u X) (a : ∀ t < r, u (i+t) = F) : F.Along X i r := by
  intro t h
  rw [← a t h]
  exact w _

#print axioms run
#print axioms control
#print axioms bound
#print axioms constant
end
end SigmaRotor

/- A descent from a maximal center gives strict inequality. Both sides have controlled size. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}

lemma ordered (a : H.Below F) (b : G.y*F.gap < G.gap*F.y) :
    rhs F H G < lhs F H G := by
  have e : H.gap + H.d = H.a := Nat.sub_add_cancel H.up
  calc
    _ = H.d*(G.y*F.gap)+G.gap*(H.y*F.gap) := by unfold rhs;ring
    _ < H.d*(G.gap*F.y)+G.gap*(H.gap*F.y) :=
      Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b H.pos) (Nat.mul_le_mul_left _ a)
    _ = _ := by unfold lhs; linear_combination F.y*G.gap*e

lemma left_size (F H G : Aff) : lhs F H G ≤ H.size * F.size * G.size :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _))
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))

lemma right_size (F H G : Aff) : rhs F H G ≤ H.size * F.size * G.size := by
  have g : G.gap ≤ G.size := (Nat.sub_le _ _).trans (Nat.le_add_right _ _)
  have u : H.d*G.y + H.y*G.gap ≤ H.size*G.size := by
    rw [show H.size=H.a+H.y from rfl,add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul H.up (Nat.le_add_left _ _)) (Nat.mul_le_mul_left _ g)
  rw [mul_right_comm]
  exact Nat.mul_le_mul u ((Nat.sub_le _ _).trans (Nat.le_add_right _ _))

#print axioms ordered
#print axioms left_size
#print axioms right_size
end
end SigmaRotor

/- A shared prime of a reduced numerator and denominator forces a linear bound for one of the two runs unless the intervening map identifies the centers. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}

lemma charge (pr : 1 < p) (f : p ∣ F.slopeN) (g : p ∣ G.slopeD)
    (h : overlap F G r s ≤ (p^K)^(l+2)) : min r s ≤ K*(l+2) := by
  have v : p^min r s ∣ overlap F G r s := Nat.dvd_gcd
    ((pow_dvd_pow p (min_le_left _ _)).trans (pow_dvd_pow_of_dvd f r))
    ((pow_dvd_pow p (min_le_right _ _)).trans (pow_dvd_pow_of_dvd g s))
  have z : 0 < overlap F G r s := Nat.gcd_pos_of_pos_left _
    (pow_pos (Nat.div_gcd_pos_of_pos_left _ F.top_pos) _)
  exact (Nat.pow_le_pow_iff_right pr).mp
    ((Nat.le_of_dvd z v).trans (by rw [pow_mul];exact h))

theorem cancellation (w : Path u X) (b : ∀ i, (u i).size ≤ B)
    (a : ∀ t < r, u (i+t) = F) (d : ∀ t < s, u (i+r+l+t) = G)
    (v : 0 < r) (z : 0 < s)
    (ne : lhs F (Word u (i+r) l) G ≠ rhs F (Word u (i+r) l) G) :
    overlap F G r s ≤ B^(l+2) := by
  have x : F.size ≤ B := by rw [← a 0 v];exact b _
  have y : G.size ≤ B := by rw [← d 0 z];exact b _
  have e := cap (constant w a) (run w (i+r) l) (constant w d) ne
  refine e.trans ((max_le (left_size _ _ _) (right_size _ _ _)).trans ?_)
  rw [pow_succ,pow_succ]
  exact Nat.mul_le_mul (Nat.mul_le_mul (control fun t _ => b _) x) y

theorem descent (w : Path u X) (b : ∀ i, (u i).size ≤ p^K)
    (pr : 1 < p) (f : p ∣ F.slopeN) (g : p ∣ G.slopeD)
    (a : ∀ t < r, u (i+t) = F) (d : ∀ t < s, u (i+r+l+t) = G)
    (h : ∀ t < l, (u (i+r+t)).Below F) (v : G.y*F.gap < G.gap*F.y) :
    min r s ≤ K*(l+2) := by
  by_cases y : 0 < min r s
  · exact charge pr f g (cancellation w b a d (lt_min_iff.mp y).1 (lt_min_iff.mp y).2
      (ordered (bound h) v).ne')
  · omega

#print axioms charge
#print axioms cancellation
#print axioms descent
end
end SigmaRotor

/- For a full repeated part use a linear map through zero. At every other position the cofactor formula gives the affine map. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

lemma pick_true {c : Prop} [Decidable c] (h : c) {α : Sort*} {a b : α} :
    (if c then a else b) = a := by split <;> simp_all

lemma pick_false {c : Prop} [Decidable c] (h : ¬ c) {α : Sort*} {a b : α} :
    (if c then a else b) = b := by split <;> simp_all

lemma pick_witness {c : Prop} [Decidable c] (h : c) {α : Sort*}
    {a : c → α} {b : ¬ c → α} : dite c a b = a h := by
  split
  · rfl
  · contradiction

def letter (c : ℕ) : Aff :=
  if h : 1 < c then ⟨c,σ 1 c,price c,by omega,(Nat.le_add_right c 1).trans (sigma_ge h)⟩
  else Aff.unit

def fullLetter (c : ℕ) : Aff :=
  if h : 1 < c then ⟨c,σ 1 c-1,0,by omega,by have := sigma_ge h;omega⟩
  else Aff.unit

def label (x : ℕ) := if body x = x then fullLetter (body x) else letter (body x)
def labels (X : ℕ → ℕ) (i : ℕ) := label (X i)

theorem path (o : Orbit X) : Path (labels X) X := by
  intro i
  have g := big o i
  unfold labels label
  by_cases e : body (X i)=X i
  · rw [pick_true e,fullLetter,pick_witness g]
    change body (X i)*X (i+1)=(σ 1 (body (X i))-1)*X i+0
    rw [e,o.step,add_zero,mul_comm]
  · rw [pick_false e,letter,pick_witness g]
    exact affine o (shape o e)

lemma ordinary_label (o : Orbit X) (u : Row (X i)) :
    labels X i = letter (body (X i)) := by
  obtain ⟨p,q,_,d⟩ := u
  have e := lt_mul_of_one_lt_right (Nat.zero_lt_of_lt (big o i)) q.one_lt
  rw [← d] at e
  exact pick_false e.ne

lemma label_below (x : ℕ) (v : (letter (body x)).Below F) :
    (label x).Below F := by
  unfold label
  split
  · unfold fullLetter
    split
    · change 0 * F.gap ≤ _
      simp
    · exact Aff.unit_below _
  · exact v

#print axioms pick_true
#print axioms pick_false
#print axioms pick_witness
#print axioms path
#print axioms ordinary_label
#print axioms label_below
end
end SigmaRotor

/- Three equal consecutive repeated parts ensure that even the first has a simple prime factor. The slope is then in lowest terms. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

def Stays (X : ℕ → ℕ) (i r a : ℕ) :=
  ∀ t < r, body (X (i+t)) = a

lemma first (o : Orbit X) (w : Stays X i r a) (h : 3 ≤ r) : Row (X i) := by
  have e : body (X i) = a := w 0 (by omega)
  have v : body (X (i+1)) = a := w 1 (by omega)
  exact forced o (by omega : i < i+1) (e.trans v.symm) (v.trans (w 2 (by omega)).symm)

lemma rows (o : Orbit X) (w : Stays X i r a) (h : 3 ≤ r) :
    ∀ t < r, labels X (i+t) = letter a := by
  intro t ht
  have e : Row (X (i+t)) := by
    rcases Nat.eq_zero_or_pos t with z|z
    · rw [z,Nat.add_zero]
      exact first o w h
    apply shape o
    have u := Nat.le_of_dvd (Nat.zero_lt_of_lt (o.pos i)) (divisor (X i))
    have l := o.increasing (by omega : i < i+t)
    have b : body (X i) = a := w 0 (by omega)
    rw [w t ht]
    omega
  rw [ordinary_label o e,w t ht]

lemma reduced (o : Orbit X) (w : Stays X i r a) (h : 3 ≤ r) :
    1 < a ∧ a.Coprime (σ 1 a) := by
  obtain ⟨p,u,v,e⟩ := first o w h
  have g : body (X i) = a := w 0 (by omega)
  have q : a ∣ X (i+1) := (w 1 (by omega)) ▸ divisor (X (i+1))
  have t : σ 1 a ∣ X (i+1)+1 := by
    rw [SigmaOuzel.succ o,e,g,isMultiplicative_sigma.map_mul_of_coprime (g ▸ v)]
    exact dvd_mul_right _ _
  exact ⟨g ▸ big o i,Nat.Coprime.of_dvd q t (Nat.coprime_self_add_right.mpr (by simp))⟩

lemma slope (o : Orbit X) (w : Stays X i r a) (h : 3 ≤ r) :
    (letter a).slopeN = σ 1 a ∧ (letter a).slopeD = a := by
  obtain ⟨p,v⟩ := reduced o w h
  simp [letter,p,Aff.slopeN,Aff.slopeD,v.symm.gcd_eq_one]

#print axioms first
#print axioms rows
#print axioms reduced
#print axioms slope
end
end SigmaRotor

/- All coefficients needed for the link are controlled by the repeated prime powers alone. No bound on the prime of exponent one enters. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

lemma small (h : 1 < c) : (letter c).size ≤ 2*c^3 := by
  rw [letter,pick_witness h]
  change σ 1 c + c*(σ 1 c-1) ≤ _
  have a := sigma_bound c
  calc
    _ ≤ c^2+c*c^2 := Nat.add_le_add a (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans a))
    _ ≤ c*c^2+c*c^2 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
    _ = _ := by ring

lemma compare (h : 1 < c) : (fullLetter c).size ≤ (letter c).size := by
  rw [letter,pick_witness h,fullLetter,pick_witness h]
  change σ 1 c-1+0 ≤ σ 1 c+price c
  omega

lemma size (o : Orbit X) (i : ℕ) : (labels X i).size ≤ 2*(body (X i))^3 := by
  have h := big o i
  unfold labels label
  split
  · exact (compare h).trans (small h)
  · exact small h

def cost (X : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | l+1 => (2*(body (X (i+l)))^3)*cost X i l

lemma weight (o : Orbit X) (i l : ℕ) : (Word (labels X) i l).size ≤ cost X i l := by
  induction l with
  | zero => simp [Word,cost,Aff.size,Aff.unit]
  | succ k ih =>
    rw [Word,cost]
    exact (Aff.comp_size _ _).trans (Nat.mul_le_mul (size o _) ih)

lemma weight_bound (h : ∀ t < l, body (X (i+t)) ≤ B) :
    cost X i l ≤ (2*B^3)^l := by
  induction l with
  | zero => simp [cost]
  | succ k ih =>
    rw [cost,pow_succ' (2*B^3) k]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (h k (by omega)) _))
      (ih fun _ t => h _ (by omega))

#print axioms small
#print axioms compare
#print axioms size
#print axioms weight
#print axioms weight_bound
end
end SigmaRotor

/- In an actual orbit, a downward switch between constant runs has a bounded common factor even when the intervening values are unrestricted in size. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

def NotAbove (c a : ℕ) := price c * (σ 1 a-a) ≤ (σ 1 c-c)*price a
def Lower (b a : ℕ) := price b * (σ 1 a-a) < (σ 1 b-b)*price a

lemma cost_eq (X : ℕ → ℕ) (i l : ℕ) :
    cost X i l = ∏ t ∈ range l, 2*(body (X (i+t)))^3 := by
  induction l with
  | zero => simp [cost]
  | succ k ih => rw [cost,prod_range_succ,ih,mul_comm]

theorem drop (o : Orbit X) (w : Stays X i r a) (v : Stays X (i+r+l) s b)
    (e : 3 ≤ r) (f : 3 ≤ s)
    (h : ∀ t < l, NotAbove (body (X (i+r+t))) a) (d : Lower b a) :
    Nat.gcd ((σ 1 a)^r) (b^s) ≤ cost X (i+r) l * (2*a^3) * (2*b^3) := by
  let H := Word (labels X) (i+r) l
  have u := (reduced o w e).1
  have z := (reduced o v f).1
  have j : H.Below (letter a) := by
    apply bound
    intro t ht
    apply label_below
    have p := big o (i+r+t)
    rw [letter,pick_witness p,letter,pick_witness u]
    exact h t ht
  have m : (letter b).y * (letter a).gap < (letter b).gap * (letter a).y := by
    rw [letter,pick_witness z,letter,pick_witness u]
    exact d
  have y := cap (constant (path o) (rows o w e)) (run (path o) (i+r) l)
    (constant (path o) (rows o v f)) (ordered j m).ne'
  rw [overlap,(slope o w e).1,(slope o v f).2] at y
  exact y.trans ((max_le (left_size _ _ _) (right_size _ _ _)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul (weight o _ _) (small u)) (small z)))

#print axioms cost_eq
#print axioms drop
end
end SigmaRotor

/- A logarithmic factor in the largest repeated part suffices even when the finite interval has no global bound on the rest of the trajectory. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

theorem linear (o : Orbit X) (w : Stays X i r a) (v : Stays X (i+r+l) s b)
    (h : ∀ t < l, NotAbove (body (X (i+r+t))) a) (d : Lower b a)
    (e : a ≤ B) (f : b ≤ B) (g : ∀ t < l, body (X (i+r+t)) ≤ B)
    (pr : 1 < p) (u : p ∣ σ 1 a) (z : p ∣ b) (k : 2*B^3 ≤ p^K) :
    min r s ≤ K*(l+2) := by
  by_cases t : 3 ≤ min r s
  · obtain ⟨ar,bs⟩ := le_min_iff.mp t
    apply charge (F:=letter a) (G:=letter b) pr
    · rw [(slope o w ar).1]; exact u
    · rw [(slope o v bs).2]; exact z
    rw [overlap,(slope o w ar).1,(slope o v bs).2]
    refine (drop o w v ar bs h d).trans (le_trans ?_ (Nat.pow_le_pow_left k (l+2)))
    rw [pow_succ (2*B^3) (l+1),pow_succ (2*B^3) l]
    exact Nat.mul_le_mul (Nat.mul_le_mul (weight_bound g)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e 3)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f 3))
  · have bpos := (Nat.le_of_dvd (show 0 < b by
      have : price b * (σ 1 a-a) < (σ 1 b-b)*price a := d
      by_contra! q
      have b0 : b=0 := by omega
      simp [b0] at this) z).trans f
    have y : 0 < K := by
      by_contra! w'
      rw [show K=0 by omega,pow_zero] at k
      have y := Nat.le_self_pow (by decide : 3≠0) B
      omega
    exact (show min r s ≤ l+2 by omega).trans (Nat.le_mul_of_pos_left _ y)

#print axioms linear
end
end SigmaRotor

/- The upper center itself bounds every intervening repeated part. Thus only the initial value enters the logarithmic factor. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

lemma price_le (u : 1 < a) : price a ≤ (σ 1 a-a)*a^2 := by
  have t := sigma_ge u
  have h : σ 1 a-1 ≤ (σ 1 a-a)*a := by
    have j := Nat.mul_le_mul_left (a-1) (show 1 ≤ σ 1 a-a by omega)
    rw [mul_one] at j
    have e : (σ 1 a-a)*a = (σ 1 a-a)+(a-1)*(σ 1 a-a) := by
      rw [← one_add_mul,show 1+(a-1)=a by omega,mul_comm]
    omega
  unfold price
  exact (Nat.mul_le_mul_left a h).trans_eq (by ring)

lemma limit (u : 1 < a) (t : 1 < c) (v : NotAbove c a) : c ≤ a^2 := by
  have f := sigma_ge u
  have g := sigma_ge t
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < σ 1 c-c)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < σ 1 a-a)
  calc
    _ ≤ price c*(σ 1 a-a) := by
      apply Nat.mul_le_mul_right
      unfold price
      rw [mul_comm]
      exact Nat.mul_le_mul_left c (by omega)
    _ ≤ (σ 1 c-c)*price a := v
    _ ≤ (σ 1 c-c)*((σ 1 a-a)*a^2) := Nat.mul_le_mul_left _ (price_le u)
    _ = _ := by ring

theorem logarithmic (o : Orbit X) (w : Stays X i r a) (v : Stays X (i+r+l) s b)
    (h : ∀ t < l, NotAbove (body (X (i+r+t))) a) (d : Lower b a)
    (pr : 1 < p) (u : p ∣ σ 1 a) (z : p ∣ b) :
    min r s ≤ (Nat.log p (2*a^6)+1)*(l+2) := by
  by_cases t : 3 ≤ min r s
  · obtain ⟨e,f⟩ := le_min_iff.mp t
    have a' := (reduced o w e).1
    have b' := (reduced o v f).1
    have y : NotAbove b a := le_of_lt d
    have k : 2*(a^2)^3 ≤ p^(Nat.log p (2*a^6)+1) := by
      rw [← pow_mul]
      exact (Nat.lt_pow_succ_log_self pr (2*a^6)).le
    exact linear o w v h d (Nat.le_self_pow (by decide : 2≠0) a)
      (limit a' b' y) (fun j hj => limit a' (big o _) (h j hj)) pr u z k
  · exact (show min r s ≤ l+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))

#print axioms price_le
#print axioms limit
#print axioms logarithmic
end
end SigmaRotor

/- A common factor larger than one forbids exact equality of the two centers, by reduction of their numerators modulo that factor. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

lemma strict (e : 1 < a) (f : 1 < b)
    (u : a.Coprime (σ 1 a)) (v : b.Coprime (σ 1 b))
    (pr : 1 < p) (g : p ∣ σ 1 a) (z : p ∣ b) (m : NotAbove b a) :
    Lower b a := by
  have h := sigma_ge e
  have k := sigma_ge f
  have y : (σ 1 a).Coprime (price a) :=
    u.symm.mul_right ((Nat.coprime_self_sub_right (by omega : 1 ≤ σ 1 a)).mpr (by simp))
  have x : b.Coprime (σ 1 b-b) := (Nat.coprime_sub_self_right (by omega)).mpr v
  have o := (Nat.Coprime.of_dvd_left z x).mul_right (Nat.Coprime.of_dvd_left g y)
  apply lt_of_le_of_ne m
  intro r
  have a' : p ∣ price b*(σ 1 a-a) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left z _) _
  exact pr.ne' (o.eq_one_of_dvd (r ▸ a'))

theorem separation (o : Orbit X) (w : Stays X i r a) (v : Stays X (i+r+l) s b)
    (h : ∀ t < l, NotAbove (body (X (i+r+t))) a) (d : NotAbove b a)
    (pr : 1 < p) (u : p ∣ σ 1 a) (z : p ∣ b) :
    min r s ≤ (Nat.log p (2*a^6)+1)*(l+2) := by
  by_cases t : 3 ≤ min r s
  · obtain ⟨e,f⟩ := le_min_iff.mp t
    obtain ⟨n,k⟩ := reduced o w e
    obtain ⟨j,m⟩ := reduced o v f
    exact logarithmic o w v h (strict n j k m pr u z d) pr u z
  · exact (show min r s ≤ l+2 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))

#print axioms strict
#print axioms separation
end
end SigmaRotor

/- In the original question, either an iterate is squarefree or every downward switch receiving a factor obeys the separation bound. -/

namespace SigmaRotor
noncomputable section
open Finset
open scoped Classical
variable {F G H : Aff} {X : ℕ → ℕ} {x y z i j k n m l r s p B t : ℕ}
variable {u : ℕ → Aff} {K : ℕ}
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open SigmaExtension SigmaOuzel
open SigmaPlover (body)
variable {c d a b : ℕ}

theorem direct (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨
    ∀ i r l s a b p : ℕ,
      (∀ t < r, body (X (i+t)) = a) →
      (∀ t < s, body (X (i+r+l+t)) = b) →
      (∀ t < l, NotAbove (body (X (i+r+t))) a) → NotAbove b a →
      1 < p → p ∣ σ 1 a → p ∣ b →
      min r s ≤ (Nat.log p (2*a^6)+1)*(l+2) := by
  intro X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  exact Or.inr fun _ _ _ _ _ _ _ w v h d pr u z => separation o w v h d pr u z

#print axioms direct
end
end SigmaRotor

/- At every prime in the proper-divisor sum of a product of two prime squares, the translation test forces mutual cubic residues. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}

def tri (q : ℕ) := q^2+q+1
def delta (q r : ℕ) := tri q*tri r-q^2*r^2
def regular (q r : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ delta q r → q^2*r^2 ≡ 1 [MOD p]

lemma tri_eval (q r : ℕ) : delta q r + q^2*r^2 = tri q*tri r :=
  Nat.sub_add_cancel (Nat.mul_le_mul (by unfold tri;omega) (by unfold tri;omega))

lemma sigma_eval (a : q.Prime) (b : r.Prime) (v : q ≠ r) :
    σ 1 (q^2*r^2) = tri q*tri r := by
  rw [isMultiplicative_sigma.map_mul_of_coprime
    (((Nat.coprime_primes a b).mpr v).pow 2 2),sigma_one_apply_prime_pow a,
    sigma_one_apply_prime_pow b]
  norm_num [sum_range_succ,tri]
  ring

lemma flip {F : Type*} [Field F] {x y : F} (a : x^2*y^2=1)
    (b : (x^2+x+1)*(y^2+y+1)=1) : y=x^3 := by
  have h : (x+1)*(y-x^3)=0 := by
    linear_combination x^2*(y-1)*b - (x^2+x+1)*y*a
  rcases mul_eq_zero.mp h with f|f
  · have s : x = -1 := eq_neg_of_add_eq_zero_left f
    rw [s] at a b ⊢
    linear_combination b - a
  · exact sub_eq_zero.mp f

lemma turn (v : regular q r) (h : p.Prime) (w : p ∣ delta q r) :
    r ≡ q^3 [MOD p] ∧ q^8 ≡ 1 [MOD p] := by
  let _ : Fact (Nat.Prime p) := ⟨h⟩
  have a : (q:ZMod p)^2*r^2 = 1 := by exact_mod_cast
    ((ZMod.natCast_eq_natCast_iff ..).mpr (v p h w))
  have z := congrArg (Nat.cast : ℕ → ZMod p) (tri_eval q r)
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr w,zero_add] at z
  unfold tri at z
  push_cast at z
  have e := flip a (z.symm.trans a)
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    exact e
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [e] at a
    convert a using 1
    ring

#print axioms tri_eval
#print axioms sigma_eval
#print axioms flip
#print axioms turn
end
end SigmaSpoke

/- After cancelling a common divisor of q+1 and r+1 the possible prime support is controlled by the two remaining parts. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}

lemma eliminate {F : Type*} [Field F] {g n t : F}
    (a : t*n*g^2-3*t*g+n=0) (b : (t*g^2-g*n+1)^2=1) :
    n*(n^2-2*t)*((n^2-4*t)^2+2*t^2)=0 := by
  rcases sq_eq_one_iff.mp b with s|s
  · apply mul_eq_zero_of_left
    have e : g*(t*g-n)=0 := by linear_combination s
    rcases mul_eq_zero.mp e with u|u
    · rw [u] at a
      simp at a
      rw [a,zero_mul]
    · linear_combination t*a - (n*(t*g+n)-3*t)*u
  · apply mul_eq_zero_of_right
    let d := n^2-3*t
    have e : g*d-n=0 := by
      unfold d
      linear_combination a - n*s
    unfold d at e
    linear_combination (n^2-3*t)^2*s -
      (t*(g*(n^2-3*t)+n)-(n^2-3*t)*n)*e

def coverValue (n t : ℕ) := n*(n^2-2*t)*((n^2-4*t)^2+2*t^2)

lemma support (u : 4*t ≤ n^2) (a : d+3*t*g=t*n*g^2+n)
    (b : m+g*n=t*g^2+1) (e : m^2 ≡ 1 [MOD p]) (w : p ∣ d) (v : p.Prime) :
    p ∣ coverValue n t := by
  let _ : Fact (Nat.Prime p) := ⟨v⟩
  have x := congrArg (Nat.cast : ℕ → ZMod p) a
  rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr w,zero_add] at x
  have y := congrArg (Nat.cast : ℕ → ZMod p) b
  have z := (ZMod.natCast_eq_natCast_iff ..).mpr e
  push_cast at x y z
  rw [← ZMod.natCast_eq_zero_iff]
  unfold coverValue
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,
    Nat.cast_sub u,Nat.cast_sub (show 2*t ≤ n^2 by omega)]
  push_cast
  apply eliminate (g:=(g:ZMod p))
  · linear_combination -x
  · have g' : (t:ZMod p)*g^2-g*n+1=m := by linear_combination -y
    rw [g',z]

#print axioms eliminate
#print axioms support
end
end SigmaSpoke

/- Record the scaled quadratic and its positive discriminant correction, keeping the variables integral. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}

structure Frame (g n t d : ℕ) : Prop where
  gp : 0 < g
  tp : 0 < t
  high : 3 ≤ n*g
  am : 4*t ≤ n^2
  eq : d+3*t*g=t*n*g^2+n
  test : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ coverValue n t

lemma expand (a : q+1 = g*x) (b : r+1 = g*y) :
    q*r + g*(x+y)=x*y*g^2+1 ∧
    delta q r + 3*x*y*g^2 = x*y*(x+y)*g^3+g*(x+y) := by
  have u := tri_eval q r
  unfold tri at u
  apply And.intro
  · calc
      _ = q*r+(g*x+g*y) := by rw [mul_add]
      _ = (q+1)*(r+1)+1 := by rw [← a,← b];ring
      _ = _ := by rw [a,b];ring
  · have t : delta q r + 3*((q+1)*(r+1)) =
        (q+1)*(r+1)*((q+1)+(r+1)) + ((q+1)+(r+1)) := by
      linear_combination u
    rw [a,b] at t
    linear_combination t

lemma frame (a : q+1 = g*x) (b : r+1 = g*y) (u : 1 < q) (v : 1 < r)
    (h : regular q r) :
    ∃ d : ℕ, delta q r = g*d ∧ Frame g (x+y) (x*y) d := by
  obtain ⟨e,f⟩ := expand a b
  have w : 0 < g*x := by omega
  have l : 0 < g*y := by omega
  have k : 0 < g := Nat.pos_of_mul_pos_right w
  have j : 0 < x*y := Nat.mul_pos (Nat.pos_of_mul_pos_left w) (Nat.pos_of_mul_pos_left l)
  have t : 3 ≤ (x+y)*g := by rw [mul_comm, mul_add];omega
  have m : 4*(x*y) ≤ (x+y)^2 := by nlinarith [sq_nonneg ((x:ℤ)-y)]
  have g0 : g ∣ delta q r := by
    have d0 : delta q r + g*(3*(x*y)*g) = g*((x*y)*(x+y)*g^2 + (x+y)) := by
      linear_combination f
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,d0⟩
  obtain ⟨d,q0⟩ := g0
  have u0 : d+3*(x*y)*g=x*y*(x+y)*g^2+(x+y) := by
    apply Nat.eq_of_mul_eq_mul_left k
    rw [q0] at f
    linear_combination f
  refine ⟨d,q0,k,j,t,m,u0,?_⟩
  intro p pr dv
  have y0 := h p pr (q0.symm ▸ dvd_mul_of_dvd_right dv g)
  rw [← mul_pow] at y0
  exact support m u0 e y0 dv pr

#print axioms expand
#print axioms frame
end
end SigmaSpoke

/- Complete a square after dividing by the common factor. The correction is positive even for equal quotients. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}

def mid (n g : ℕ) := 2*n*g-3
def offset (n t : ℕ) := 4*n^2-9*t

namespace Frame

lemma positive (h : Frame g n t d) : 0 < n :=
  Nat.pos_of_mul_pos_right (by have := h.high;omega : 0 < n*g)

lemma mid_le (h : Frame g n t d) : n*g ≤ mid n g := by
  unfold mid
  rw [mul_assoc]
  have := h.high
  omega

lemma mid_pos (h : Frame g n t d) : 0 < mid n g := (Nat.mul_pos h.positive h.gp).trans_le h.mid_le

lemma offset_pos (h : Frame g n t d) : 0 < offset n t := by
  unfold offset
  have := h.am
  have := h.tp
  omega

lemma complete (h : Frame g n t d) :
    t*(mid n g)^2+offset n t = 4*n*d := by
  have u : mid n g + 3 = 2*n*g := Nat.sub_add_cancel (by
    rw [mul_assoc];have := h.high;omega)
  have v : offset n t + 9*t = 4*n^2 := Nat.sub_add_cancel (by have := h.am;omega)
  have a := h.eq
  linear_combination (t*(mid n g+2*n*g)*u) - (3*t*u) + v - (4*n*a)

lemma cover_pos (h : Frame g n t d) : 0 < coverValue n t := by
  have a := h.am
  have b := h.tp
  have v : 0 < n^2-2*t := by omega
  have l := h.positive
  unfold coverValue
  positivity

lemma cover_small (h : Frame g n t d) : coverValue n t ≤ 3*n^7 := by
  have a : t ≤ n^2 := by have := h.am;omega
  have e : (n^2-4*t)^2+2*t^2 ≤ (n^2)^2+2*(n^2)^2 := Nat.add_le_add
    (Nat.pow_le_pow_left (Nat.sub_le _ _) _) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _))
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le (n^2) (2*t))) e).trans_eq ?_
  ring

lemma prime_cover (h : Frame g n t d) (hp : p.Prime) (w : p ∣ 4*n*d) :
    p ∣ 4*coverValue n t := by
  rcases hp.dvd_mul.mp w with a|a
  · rcases hp.dvd_mul.mp a with l|l
    · exact dvd_mul_of_dvd_left l _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left l _) _) _
  · exact dvd_mul_of_dvd_right (h.test p hp a) _

end Frame

#print axioms Frame.positive
#print axioms Frame.mid_le
#print axioms Frame.mid_pos
#print axioms Frame.offset_pos
#print axioms Frame.complete
#print axioms Frame.cover_pos
#print axioms Frame.cover_small
#print axioms Frame.prime_cover
end
end SigmaSpoke

/- Use the radical inequality with exponent 22/21. The same constant works for all primes and common factors. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}

def Covers (a b : ℕ) := ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b

def Law (K : ℕ) := ∀ X Y A B : ℕ, 0 < X → X < Y → 0 < A → 0 < B →
  Covers X A → Covers Y B → Y^21 ≤ K*(A*B*(Y-X))^22

lemma Frame.inequality (h : Frame g n t d) (w : Law K) :
    (t*(mid n g)^2)^21 ≤ K*(48*t*mid n g*n^9)^22 := by
  have p := h.tp
  have u := h.mid_pos
  have l := h.offset_pos
  have f := h.cover_pos
  have m := h.complete
  have v : Covers (t*(mid n g)^2) (t*mid n g) := by
    intro r a k
    exact a.dvd_mul.mpr ((a.dvd_mul.mp k).imp_right a.dvd_of_dvd_pow)
  have e : t*(mid n g)^2 < 4*n*d := by omega
  have k := w _ _ _ _ (by positivity) e (by positivity) (by positivity) v
    (fun _ pr dv => h.prime_cover pr dv)
  refine (Nat.pow_le_pow_left e.le 21).trans (k.trans ?_)
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [← m,Nat.add_sub_cancel_left]
  refine (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.cover_small))
    (show offset n t ≤ 4*n^2 from Nat.sub_le _ _)).trans_eq ?_
  ring

lemma cancel (tp : 0 < t) (np : 0 < n) (zp : 0 < z) (h : n*g ≤ z) (s : t ≤ n^2)
    (v : (t*z^2)^21 ≤ K*(48*t*z*n^9)^22) : g ≤ (K*48^22)*n^9 := by
  have u : z^20 ≤ K*48^22*t*n^198 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < t^21*z^22)
    convert v using 1 <;> ring
  have e : g^20 ≤ K*48^22*(n^9)^20 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < n^20)
    rw [← mul_pow]
    apply (Nat.pow_le_pow_left h _).trans
    refine u.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)).trans_eq ?_)
    ring
  apply (Nat.pow_le_pow_iff_left (by decide : 20 ≠ 0)).mp
  rw [mul_pow]
  exact e.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 20≠0) _))

theorem scale (h : Frame g n t d) (w : Law K) : g ≤ K*48^22*n^9 :=
  cancel h.tp h.positive h.mid_pos h.mid_le (by have := h.am;omega) (h.inequality w)

#print axioms Frame.inequality
#print axioms cancel
#print axioms scale
end
end SigmaSpoke

/- Two complete residue cycles inside one constant block force the translation test. Distinct prime cofactors allow at most one zero residue. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}
open SigmaExtension SigmaOuzel SigmaRotor
open SigmaPlover (body)
variable {i j a b : ℕ} {X : ℕ → ℕ}

lemma prime_row (o : Orbit X) (w : Stays X i k a) (h : 3 ≤ k) (u : j < k) :
    ∃ b : ℕ, b.Prime ∧ X (i+j) = a*b ∧ X (i+j+1)+1 = σ 1 a*(b+1) := by
  have e : Row (X (i+j)) := by
    rcases Nat.eq_zero_or_pos j with z|z
    · rw [z,Nat.add_zero]
      exact SigmaRotor.first o w h
    apply shape o
    have v := Nat.le_of_dvd (Nat.zero_lt_of_lt (o.pos i)) (divisor (X i))
    have l := o.increasing (by omega : i < i+j)
    have y : body (X i) = a := w 0 (by omega)
    rw [w j u]
    omega
  obtain ⟨b,g,r,f⟩ := e
  have v := evaluate g r f
  rw [w j u] at v f
  exact ⟨b,g,f,(SigmaOuzel.succ o _).trans v⟩

lemma progress (o : Orbit X) (w : Stays X i k a) (h : 3 ≤ k) (u : j ≤ k)
    (t : (σ 1 a : ZMod p) = (a:ZMod p)) :
    (X (i+j) : ZMod p) = (X i:ZMod p) + j*((a:ZMod p)-1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨b,_,f,g⟩ := prime_row o w h (by omega : j < k)
    have c := congrArg (Nat.cast : ℕ → ZMod p) g
    have m := ih (by omega)
    rw [f] at m
    push_cast at m c ⊢
    rw [t] at c
    rw [← Nat.add_assoc]
    linear_combination c + m

lemma hit (o : Orbit X) (w : Stays X i k a) (h : 3 ≤ k) (u : j < k)
    (v : p.Prime) (f : ¬p ∣ a) (b : (X (i+j) : ZMod p) = 0) :
    X (i+j)=a*p := by
  obtain ⟨z,l,r,_⟩ := prime_row o w h u
  rw [r,ZMod.natCast_eq_zero_iff] at b
  rw [r,(Nat.prime_dvd_prime_iff_eq v l).mp ((v.dvd_mul.mp b).resolve_left f)]

#print axioms prime_row
#print axioms progress
#print axioms hit
end
end SigmaSpoke

/- The support condition follows from a finite run. The argument needs no lower bound on the simple primes. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}
open SigmaExtension SigmaOuzel SigmaRotor
open SigmaPlover (body)
variable {i j a b : ℕ} {X : ℕ → ℕ}

lemma translation (o : Orbit X) (w : Stays X i k a) (v : p.Prime)
    (d : p ∣ σ 1 a-a) (h : 2*p ≤ k) : a ≡ 1 [MOD p] := by
  let _ : Fact (Nat.Prime p) := ⟨v⟩
  have j : 3 ≤ k := by have := v.two_le;omega
  obtain ⟨a1,u⟩ := reduced o w j
  have y := sigma_ge a1
  have t : a ≡ σ 1 a [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr d
  have f : ¬p ∣ a := by
    intro l
    exact v.not_dvd_one (u.gcd_eq_one ▸ Nat.dvd_gcd l ((t.dvd_iff dvd_rfl).mp l) : p ∣ 1)
  have e := (ZMod.natCast_eq_natCast_iff ..).mpr t.symm
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [Nat.cast_one]
  by_contra c
  let r : ZMod p := -(X i:ZMod p) / ((a:ZMod p)-1)
  have l := r.val_lt
  have u0 : (X (i+r.val) : ZMod p) = 0 := by
    rw [progress o w j (by omega) e,ZMod.natCast_zmod_val]
    change (X i:ZMod p)+(-(X i:ZMod p)/((a:ZMod p)-1))*_=0
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr c),add_neg_cancel]
  have u1 : (X (i+(r.val+p)) : ZMod p) = 0 := by
    rw [progress o w j (by omega) e,Nat.cast_add,ZMod.natCast_self,add_zero,
      ← progress o w j (by omega) e]
    exact u0
  exact (o.increasing (by omega : i+r.val < i+(r.val+p))).ne
    ((hit o w j (by omega) v f u0).trans (hit o w j (by omega) v f u1).symm)

theorem regular_of_run (o : Orbit X) (w : Stays X i k (q^2*r^2))
    (v : q.Prime) (u : r.Prime) (e : q ≠ r) (h : 2*delta q r ≤ k) : regular q r := by
  intro p hp dp
  have z : 0 < delta q r := by
    unfold delta
    rw [← sigma_eval v u e]
    exact Nat.sub_pos_of_lt (sigma_ge (one_lt_mul_of_lt_of_le
      (one_lt_pow₀ v.one_lt (by decide : 2≠0)) (one_le_pow₀ u.one_lt.le)))
  exact translation o w hp (by rw [sigma_eval v u e];exact dp)
    ((Nat.mul_le_mul_left _ (Nat.le_of_dvd z dp)).trans h)

#print axioms translation
#print axioms regular_of_run
end
end SigmaSpoke

/- A power saving on the common factor of the two shifted primes, assuming the elementary support form of the radical inequality. -/

namespace SigmaSpoke
noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.sigma
variable {q r s g x y n t d p c k h m z u v B K : ℕ}
open SigmaExtension SigmaOuzel SigmaRotor
open SigmaPlover (body)
variable {i j a b : ℕ} {X : ℕ → ℕ}

theorem constraint (w : Law K) (h : regular q r)
    (u : 1 < q) (v : 1 < r) (a : q+1=g*x) (b : r+1=g*y) :
    g ≤ K*48^22*(x+y)^9 := by
  obtain ⟨_,_,f⟩ := frame a b u v h
  exact scale f w

theorem bound (w : Law K) (h : regular q r) (u : 1 < q) (v : 1 < r) :
    (Nat.gcd (q+1) (r+1))^10 ≤ K*48^22*(q+r+2)^9 := by
  obtain ⟨x,a⟩ := Nat.gcd_dvd_left (q+1) (r+1)
  obtain ⟨y,b⟩ := Nat.gcd_dvd_right (q+1) (r+1)
  have e : q+r+2=Nat.gcd (q+1) (r+1)*(x+y) := by rw [mul_add,← a,← b];omega
  rw [e,mul_pow,pow_succ' _ 9,← mul_assoc]
  convert Nat.mul_le_mul_right ((Nat.gcd (q+1) (r+1))^9) (constraint w h u v a b) using 1
  ring

def Claim (C : ℕ) (X : ℕ → ℕ) : Prop :=
  ∀ i k q r : ℕ, q.Prime → r.Prime → q ≠ r →
    (∀ j < k, body (X (i+j))=q^2*r^2) → 2*(σ 1 (q^2*r^2)-q^2*r^2) ≤ k →
    (Nat.gcd (q+1) (r+1))^10 ≤ C*(q+r+2)^9

theorem direct (w : Law K) (n : ℕ) (hn : 1 < n)
    (ok : ∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨ Claim (K*48^22) X := by
  intro X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  right
  intro i k q r a b e l s
  rw [sigma_eval a b e] at s
  exact bound w (regular_of_run o l a b e s) a.one_lt b.one_lt

#print axioms constraint
#print axioms bound
#print axioms direct
end
end SigmaSpoke
