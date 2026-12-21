import SigmaSandpiperCheckAll

/-! Arithmetic and finite tests for an unbounded family of prime exponents. -/

/- A logarithmic upper bound for additive prime scores with a common integer scale. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

lemma scale_list (g : SigmaSandpiper.Primes s)
    (t : ∀ q ∈ s, 2^w q ≤ q^K) : 2^((s.map w).sum)≤ s.prod^K := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [List.map_cons,List.sum_cons,List.prod_cons,pow_add,mul_pow]
    exact Nat.mul_le_mul (t p List.mem_cons_self) (ih (fun q v => g q (List.mem_cons_of_mem _ v))
      (fun q v => t q (List.mem_cons_of_mem _ v)))

lemma scale (v : 0< n) (g : ∀ q : ℕ, q.Prime → q∣n → 2^w q ≤ q^K) :
    2^score w n≤ n^K := by
  have p : SigmaSandpiper.Primes n.primeFactorsList :=
    fun q h => (Nat.mem_primeFactorsList v.ne').mp h |>.1
  have t := scale_list (K:=K) (w:=w) p (fun q h => g q (p q h)
    ((Nat.mem_primeFactorsList v.ne').mp h).2)
  rwa [Nat.prod_primeFactorsList v.ne'] at t

lemma filter_le (g : SigmaSandpiper.Primes s)
    (b : ∀ q : ℕ, q.Prime → q∣s.prod → 0< w q → s.prod.factorization q≤ H.factorization q)
    (t : 0< H) (k : ∀ q ∈ s, 2^w q ≤ q^K) : 2^((s.map w).sum) ≤ (Nat.gcd s.prod H)^K := by
  let L := s.filter (fun q => decide (0< w q))
  have u : L.Sublist s := List.filter_sublist
  have a := u.subset
  have z : (L.map w).sum=(s.map w).sum := by
    unfold L
    clear u a L b g k
    induction s with
    | nil => rfl
    | cons p s ih =>
      by_cases r : 0< w p
      · simp [r,ih]
      simp [show w p=0 by omega,ih]
  rw [←z]
  have f : SigmaSandpiper.Primes L := fun q h => g q (a h)
  apply (scale_list f (w:=w) (K:=K) (fun q h => k q (a h))).trans
  have d : L.prod ∣ s.prod := u.prod_dvd_prod
  apply Nat.pow_le_pow_left
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (SigmaSandpiper.list_pos g))
  refine Nat.dvd_gcd d ?_
  apply (Nat.factorization_le_iff_dvd (SigmaSandpiper.list_pos f).ne' t.ne').mp
  intro q
  by_cases e : q∈L
  · exact ((Nat.factorization_le_iff_dvd (SigmaSandpiper.list_pos f).ne'
      (SigmaSandpiper.list_pos g).ne').mpr d q).trans (b q (f q e)
        (List.dvd_prod (a e)) (of_decide_eq_true (List.mem_filter.mp e).2))
  have v : L.prod.factorization q=0 := by
    by_cases y : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun r => e (SigmaSandpiper.factor f y r))
    exact Nat.factorization_eq_zero_of_not_prime _ y
  rw [v]
  exact Nat.zero_le _

#print axioms scale_list
#print axioms scale
#print axioms filter_le
end
end SigmaIbis

/- The contribution of a fixed prime to the quadratic norm is bounded by one Fermat valuation and its order in the exponent. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def tri (a : ℕ) := a*a+a+1

lemma tri_pos (a : ℕ) : 0< tri a := Nat.zero_lt_succ _

lemma tri_dvd (v : 0< p) : tri (p^n) ∣ p^(3*n)-1 := by
  refine ⟨p^n-1,?_⟩
  rw [mul_comm 3,pow_mul]
  generalize h : p^n=x
  have a : 1≤ x := h ▸ pow_pos v n
  have t : (1:ℕ)≤ x^3 := pow_pos (show 0<x from a) 3
  have r := Nat.sub_add_cancel a
  unfold tri
  apply Nat.add_right_cancel (m:=1)
  rw [Nat.sub_add_cancel t]
  conv_lhs => rw [←r]
  conv_rhs => lhs; lhs; rw [←r]
  ring

lemma residue (r : q.Prime) (s : q∣tri (p^n)) (u : 0< n) : ¬ q∣p := by
  intro h
  have d : q∣p^n := dvd_pow h u.ne'
  exact r.not_dvd_one (by
    have a := Nat.dvd_sub s (dvd_add (dvd_mul_of_dvd_left d (p^n)) d)
    simpa only [tri,Nat.add_sub_cancel_left] using a)

lemma fermat (r : q.Prime) (s : ¬q∣p) (v : 0< p) : q∣p^(q-1)-1 := by
  let _ : Fact q.Prime := ⟨r⟩
  have t : (p:ZMod q)≠0 := fun h => s ((ZMod.natCast_eq_zero_iff ..).mp h)
  have e := ZMod.pow_card_sub_one_eq_one t
  rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod q),ZMod.natCast_eq_natCast_iff] at e
  exact (Nat.modEq_iff_dvd' (show 1≤ p^(q-1) from pow_pos v _)).mp e.symm

lemma valuation (r : q.Prime) (b : 3< q) (s : q∣tri (p^n)) (v : 1< p) (u : 0< n) :
    (tri (p^n)).factorization q≤(p^(q-1)-1).factorization q + n.factorization q := by
  let _ : Fact q.Prime := ⟨r⟩
  have z := residue r s u
  have f : 1< p^(q-1) := one_lt_pow₀ v (by omega)
  have g : 1<(p^(q-1))^(3*n) := one_lt_pow₀ f (by positivity)
  have a : tri (p^n) ∣ (p^(q-1))^(3*n)-1 := by
    rw [←pow_mul]
    exact (tri_dvd (p:=p) (n:=n) (by omega)).trans (Nat.pow_sub_one_dvd_pow_sub_one p (dvd_mul_left ..))
  have l := (Nat.factorization_le_iff_dvd (tri_pos _).ne' (Nat.sub_ne_zero_of_lt g)).mpr a q
  have e := padicValNat.pow_sub_pow (p:=q) (r.odd_of_ne_two (by omega)) f
    (fermat r z (by omega)) (fun d => z (r.dvd_of_dvd_pow d)) (show 3*n≠0 by positivity)
  rw [one_pow] at e
  have m : (3*n).factorization q=n.factorization q := by
    rw [Nat.factorization_mul (by decide) u.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (show ¬q∣3 from Nat.not_dvd_of_pos_of_lt (by decide) b),zero_add]
  simp only [←Nat.factorization_def _ r,m] at e
  rw [e] at l
  exact l

#print axioms tri
#print axioms tri_pos
#print axioms tri_dvd
#print axioms residue
#print axioms fermat
#print axioms valuation
end
end SigmaIbis

/- A fixed list of prime powers bounds the contribution of the norm at all scored primes. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

abbrev ListQ := List (ℕ × ℕ)

def fixed (S : ListQ) (M : ℕ) := decide (0< M) &&
  S.all fun u => decide (0< u.2) && (M%(u.1^u.2) == 0)

def checkPow (p : ℕ) (S : ListQ) :=
  S.all fun u => decide (fast (u.1^(u.2+1)) 8 p (u.1-1) ≠ 1)

lemma cap_test {S : ListQ} (m : fixed S M=true) (v : 1< p) (l : checkPow p S=true)
    (a : (q,k)∈S) (r : q.Prime) (b : 3< q) :
    (p^(q-1)-1).factorization q≤ M.factorization q := by
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at m
  simp only [checkPow,List.all_eq_true,decide_eq_true_eq] at l
  have g : q^k ∣ M := Nat.dvd_of_mod_eq_zero (m.2 _ a).2
  have t := (r.pow_dvd_iff_le_factorization m.1.ne').mp g
  apply le_trans _ t
  have u : 1< p^(q-1) := one_lt_pow₀ v (by omega)
  by_contra! h
  have e := (r.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt u)).mpr h
  have i := (Nat.modEq_iff_dvd' u.le).mpr e
  have j := l _ a
  rw [fast_eq] at j
  have z : 1 < q^(k+1) := one_lt_pow₀ r.one_lt (by omega)
  rw [Nat.ModEq,Nat.mod_eq_of_lt z] at i
  exact j i.symm

def Listed (w : ℕ → ℕ) (S : ListQ) :=
  ∀ q : ℕ, q.Prime → q%3=1 → 0< w q → ∃ k, (q,k)∈S

lemma clipped (u : 0< n) (t : 0< H)
    (g : ∀ q : ℕ, q.Prime → q∣n → 2^w q ≤ q^K)
    (h : ∀ q : ℕ, q.Prime → q∣n → 0< w q → n.factorization q≤ H.factorization q) :
    2^score w n ≤ (Nat.gcd n H)^K := by
  have p : SigmaSandpiper.Primes n.primeFactorsList :=
    fun q j => ((Nat.mem_primeFactorsList u.ne').mp j).1
  have r := filter_le (K:=K) (w:=w) p (by rwa [Nat.prod_primeFactorsList u.ne']) t
    (fun q j => g q (p q j) ((Nat.mem_primeFactorsList u.ne').mp j).2)
  rwa [Nat.prod_primeFactorsList u.ne'] at r

#print axioms ListQ
#print axioms fixed
#print axioms checkPow
#print axioms cap_test
#print axioms Listed
#print axioms clipped
end
end SigmaIbis

/- An explicit cutoff and a finite scan suffice for all odd exponents in the norm. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

def first (p : ℕ) := if p=5 then 7 else 3

def visit (M p n : ℕ) : Bool :=
  let y := p^n
  decide ((Nat.gcd (tri y) (M*n))^3 ≤ y^5)

def scan (M p : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => visit M p (first p+2*j) && scan M p j

def sweep (M p k : ℕ) : Bool :=
  let n := first p+2*k
  decide ((M*n)^3 ≤ (p^n)^5) && scan M p k

lemma past (u : 2≤ p) (v : 0< n) (b : (M*n)^3 ≤ (p^n)^5) (l : n≤ j) :
    (M*j)^3 ≤ (p^j)^5 := by
  induction j, l using Nat.le_induction with
  | base => exact b
  | succ i l ih =>
    have h := Nat.pow_le_pow_left (Nat.mul_le_mul_left M (by omega : i+1≤ i*2)) 3
    rw [←mul_assoc,mul_pow (M*i) 2] at h
    apply h.trans
    rw [pow_succ p i,mul_pow (p^i) p 5]
    exact Nat.mul_le_mul ih ((by decide : (2:ℕ)^3≤2^5).trans (Nat.pow_le_pow_left u _))

lemma pick (h : scan M p k=true) (u : j< k) : visit M p (first p+2*j)=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with rfl|l
    · exact h.1
    exact ih h.2 l

lemma global (u : 2≤ p) (v : 0< M) (h : sweep M p k=true)
    (z : first p≤ n) (a : Odd n) : (Nat.gcd (tri (p^n)) (M*n))^3 ≤ (p^n)^5 := by
  simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at h
  have t : Odd (first p) ∧ 0< first p := by unfold first;split <;> decide
  rcases le_or_gt (first p+2*k) n with l|l
  · apply le_trans _ (past u (by omega) h.1 l)
    exact Nat.pow_le_pow_left (Nat.le_of_dvd (mul_pos v (by omega)) (Nat.gcd_dvd_right ..)) _
  obtain ⟨m,r⟩ := a
  obtain ⟨b,w⟩ := t.1
  have y : n=first p+2*(m-b) := by omega
  rw [y]
  exact of_decide_eq_true (pick h.2 (j:=m-b) (by omega))

#print axioms first
#print axioms visit
#print axioms scan
#print axioms sweep
#print axioms past
#print axioms pick
#print axioms global
end
end SigmaIbis

/- When three divides the successor of the exponent, all prime factors of the final quadratic factor are one modulo three unless three occurs. -/

namespace SigmaIbis
noncomputable section
open Finset
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open SigmaSandpiper (score Drops Row fast fast_eq)
variable {p q r a b h e k m n i j d t u v B K H M : ℕ}
variable {w : ℕ → ℕ} {s : List ℕ} {c : ℕ → ℕ}

lemma geometric (g : p.Prime) (e : ℕ) : σ 1 (p^e)*(p-1)=p^(e+1)-1 := by
  rw [sigma_one_apply_prime_pow g,geom_sum_mul_of_one_le g.one_lt.le]

lemma split (g : p.Prime) (u : 0< n) (h : e+1=3*n) :
    σ 1 (p^e)=σ 1 (p^(n-1))*tri (p^n) := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt g.one_lt)
  rw [mul_right_comm _ (tri _),geometric g,geometric g,Nat.sub_add_cancel u,h,mul_comm 3,pow_mul]
  have j : 1≤ p^n := pow_pos g.pos _
  have l : 1≤(p^n)^3 := pow_pos (pow_pos g.pos _) _
  apply Nat.add_right_cancel (m:=1)
  rw [Nat.sub_add_cancel l]
  generalize t : p^n=x at j ⊢
  have r := Nat.sub_add_cancel j
  unfold tri
  conv_lhs => rw [←r]
  conv_rhs => lhs; rhs; rw [←r]
  ring

lemma class_one (r : q.Prime) (h : q∣tri m) (b : ¬3∣tri m) :
    q%3=1 ∧ 3< q := by
  let _ : Fact q.Prime := ⟨r⟩
  have f := (ZMod.natCast_eq_zero_iff _ _).mpr h
  unfold tri at f
  push_cast at f
  have t : (m:ZMod q)^3=1 := by
    linear_combination (m-1)*f
  have k : (m:ZMod q) ≠ 1 := by
    intro v
    rw [v] at f
    have l : (↑(3:ℕ):ZMod q)=0 := by norm_num at f ⊢;linear_combination f
    have d := (Nat.prime_dvd_prime_iff_eq r Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff ..).mp l)
    exact b (d ▸ h)
  have y : (m:ZMod q)≠0 := by intro z;rw [z] at f;simp at f
  have v : orderOf (m:ZMod q)=3 :=
    (Nat.prime_three.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one t)).resolve_left
      (fun h => k (by simpa only [h,pow_one] using pow_orderOf_eq_one (m:ZMod q)))
  have c := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one y)
  rw [v] at c
  have := r.two_le
  omega

#print axioms geometric
#print axioms split
#print axioms class_one
end
end SigmaIbis
