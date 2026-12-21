import Mathlib

/-! Local visits, fifth-root truncation and unitary factors in the divisor-sum iteration. -/

/-! At most r members of a finite set have fewer than r predecessors, and similarly for successors. -/

namespace SigmaKestrel
noncomputable section
open Finset Filter
open scoped Classical
variable {S T : Finset ℕ} {k L N r i j : ℕ}

def close (S : Finset ℕ) (r L : ℕ) :=
  S.filter fun i => r≤(S.filter fun j => j< i ∧ i≤ j+L).card ∧
    r≤(S.filter fun j => i< j ∧ j≤ i+L).card

lemma left (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => j< i).card< r).card≤ r := by
  let A := S.filter fun i => (S.filter fun j => j< i).card< r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card≤ r
    simp [e]
  let m := A.max' v
  have t : A.erase m⊆S.filter (fun j => j< m) := by
    intro j h
    obtain ⟨q,e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1,lt_of_le_of_ne (A.le_max' _ e) q⟩
  have s := card_le_card t
  have g : m∈A := A.max'_mem v
  rw [card_erase_of_mem g] at s
  change A.card≤ r
  have b := (mem_filter.mp g).2
  omega

lemma right (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => i< j).card< r).card≤ r := by
  let A := S.filter fun i => (S.filter fun j => i< j).card< r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card≤ r
    simp [e]
  let m := A.min' v
  have t : A.erase m⊆S.filter (fun j => m< j) := by
    intro j h
    obtain ⟨q,e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1,lt_of_le_of_ne (A.min'_le _ e) q.symm⟩
  have s := card_le_card t
  have g : m∈A := A.min'_mem v
  rw [card_erase_of_mem g] at s
  change A.card≤ r
  have b := (mem_filter.mp g).2
  omega

#print axioms left
#print axioms right
end
end SigmaKestrel

/-! In an interval of diameter at most L, only the two ends can lack enough nearby companions. -/

namespace SigmaKestrel
noncomputable section
open Finset Filter
open scoped Classical
variable {S T : Finset ℕ} {k L N r i j : ℕ}

lemma sparse (v : T⊆S) (h : ∀ i∈T,∀ j∈T,i≤ j+L) :
    (T \ close S r L).card≤ r+r := by
  let A := T.filter fun i => (T.filter fun j => j< i).card< r
  let B := T.filter fun i => (T.filter fun j => i< j).card< r
  have y : T \ close S r L⊆A∪B := by
    intro i e
    obtain ⟨t,x⟩ := mem_sdiff.mp e
    have a : T.filter (fun j => j< i)⊆S.filter (fun j => j< i ∧ i≤ j+L) := by
      intro j k
      obtain ⟨k,p⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨v k,p,h _ t _ k⟩
    have b : T.filter (fun j => i< j)⊆S.filter (fun j => i< j ∧ j≤ i+L) := by
      intro j k
      obtain ⟨k,p⟩ := mem_filter.mp k
      exact mem_filter.mpr ⟨v k,p,h _ k _ t⟩
    rw [mem_union]
    by_contra! z
    have l : r≤(T.filter fun j => j< i).card :=
      le_of_not_gt fun w => z.1 (mem_filter.mpr ⟨t,w⟩)
    have q : r≤(T.filter fun j => i< j).card :=
      le_of_not_gt fun w => z.2 (mem_filter.mpr ⟨t,w⟩)
    exact x (mem_filter.mpr ⟨v t,l.trans (card_le_card a),q.trans (card_le_card b)⟩)
  exact (card_le_card y).trans ((card_union_le A B).trans (Nat.add_le_add (left T r) (right T r)))

#print axioms sparse
end
end SigmaKestrel

/-! Elementary bounds for prime contributions, adapted from our reduction R2.H1.R1. -/

namespace SigmaKestrel
noncomputable section
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open Finset Filter Real
open scoped Classical

lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p+1 := by
  simpa [sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) hp

lemma grows {n : ℕ} (hn : 1<n) (hc : ¬n.Prime) : n < (σ 1 n - 1) := by
  obtain ⟨d,hd,hlo,hhi⟩ := Nat.exists_dvd_of_not_prime2 hn hc
  have := divisor_gain hd hlo hhi
  omega

lemma gain_of_dvd {x y q : ℕ} (xp : 1 < x) (xy : x< y) (st : y+1=σ 1 x)
    (ql : 1 < q) (dvd : q∣x) : x ≤ q*(y-x) := by
  obtain ⟨d,eq⟩ := dvd
  have dp : 0< d := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at eq; omega)
  have lt : d< x := by rw [eq]; simpa using Nat.mul_lt_mul_of_pos_right ql dp
  suffices d≤ y-x from eq.le.trans (Nat.mul_le_mul_left _ this)
  by_cases one : d=1
  · omega
  have dvd : d ∣ x := by rw [eq]; exact dvd_mul_left _ _
  have := divisor_gain dvd (by omega) lt
  omega

/- A sharp elementary prime sum, with credit to the original LTS proof. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L213-L226 (via LTS Wiki)
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Green46.green_46.variants.lower.R3.H2.R1.H2.lean#L229-L269 (via LTS Wiki)
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/- Correcting the weight from reciprocal primes to reciprocal predecessors. -/

lemma layer (j : ℕ) :
    ∑ p ∈ Nat.primesLE (2^(j+1)), (log p/(p*((p:ℝ)-1))) ≤
      (∑ p ∈ Nat.primesLE (2^j), (log p/(p*((p:ℝ)-1)))) + 2*log 4*(1/2:ℝ)^j := by
  let P := Nat.primesLE (2^(j+1))
  let Q := Nat.primesLE (2^j)
  have sub : Q ⊆ P := fun p h => by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨le.trans (by rw [pow_succ]; omega),pr⟩
  have D := sum_sdiff sub (f:=fun p : ℕ => log p/(p*((p:ℝ)-1)))
  have M : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1)))*(2:ℝ)^(2*j) ≤ ∑ p ∈ P, log p := by
    apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    · intro p h
      obtain ⟨hp,out⟩ := mem_sdiff.mp h
      have pr := (Nat.mem_primesLE.mp hp).2
      have lt : 2^j < p := by by_contra! no; exact out (Nat.mem_primesLE.mpr ⟨no,pr⟩)
      have a : (2:ℝ)^j+1 ≤ p := by exact_mod_cast lt
      have size : (2:ℝ)^(2*j)≤(p:ℝ)*(p-1) := by
        rw [two_mul,pow_add]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have lg : 0≤ log p := log_nonneg (by exact_mod_cast pr.one_lt.le)
      have both : 0<(p:ℝ)*(p-1) := by
        have z : (1:ℝ) < p := by exact_mod_cast pr.one_lt
        positivity
      rw [div_mul_eq_mul_div,div_le_iff₀ both]
      exact mul_le_mul_of_nonneg_left size lg
  rw [←sum_mul,←Chebyshev.theta_eq_sum_primesLE_log] at M
  have b := M.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  push_cast at b
  have g : ∑ p ∈ P \ Q, (log p/(p*((p:ℝ)-1))) ≤ 2*log 4*(1/2:ℝ)^j := by
    apply le_of_mul_le_mul_right (a:=(2:ℝ)^(2*j)) _ (by positivity)
    convert b using 1
    rw [two_mul,pow_add,one_div,inv_pow,pow_succ]
    field_simp
    rw [two_mul,pow_add]; ring
  linarith only [g,D]

/- Upper growth in terms of distinct prime divisors, including a cutoff at N. -/

lemma charges {p : ℕ} (hp : p.Prime) : 0<((p:ℝ)-1)⁻¹ ∧ ((p:ℝ)-1)⁻¹≤2*(p:ℝ)⁻¹ := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k+1), (p:ℝ)^j) ≤ (p:ℝ)^k*(1+((p:ℝ)-1)⁻¹) := by
  have lo : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : (p:ℝ)≠1 := by linarith
  have eq : (p:ℝ)*((p:ℝ)-1)⁻¹=1+((p:ℝ)-1)⁻¹ := by field_simp; ring
  induction k with
  | zero => simp [hp.one_lt.le]
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    nlinarith only [ih,congrArg (fun v : ℝ => (p:ℝ)^k*v) eq]

theorem step_bound (n : ℕ) (hn : 1< n) (hc : ¬ n.Prime) :
    log ((σ 1 n - 1 : ℕ)) ≤ log n + ∑ p ∈ n.primeFactors, ((p:ℝ)-1)⁻¹ := by
  have nz : n≠0 := by omega
  have baseN : (∏ p ∈ n.primeFactors, p^(n.factorization p))=n := Nat.prod_factorization_pow_eq_self nz
  have base : (∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p))=(n:ℝ) := by exact_mod_cast baseN
  have s := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) nz
  simp only [mul_one] at s
  have sr : ((σ 1 n:ℕ):ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p+1), (p:ℝ)^i := by exact_mod_cast s
  have prod : ((σ 1 n - 1 : ℕ):ℝ)≤ n*∏ p ∈ n.primeFactors, (1+((p:ℝ)-1)⁻¹) := by
    have first : (σ 1 n - 1 : ℕ)≤σ 1 n := Nat.sub_le ..
    calc
      _ ≤ ((σ 1 n:ℕ):ℝ) := by exact_mod_cast first
      _ = _ := sr
      _ ≤ ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p)*(1+((p:ℝ)-1)⁻¹) :=
        Finset.prod_le_prod₀ (by intros; positivity) (fun p h => geometric (Nat.prime_of_mem_primeFactors h) _)
      _ = _ := by rw [prod_mul_distrib,base]
  have pp : 0<((σ 1 n - 1 : ℕ):ℝ) := by exact_mod_cast (show 0<(σ 1 n - 1 : ℕ) from (by omega : 0< n).trans_le (grows hn hc).le)
  have g := log_le_log pp prod
  rw [log_mul (by positivity) (prod_ne_zero_iff.mpr (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)),log_prod (by intro p hp; have := (charges (Nat.prime_of_mem_primeFactors hp)).1; positivity)] at g
  refine g.trans (add_le_add_right ?_ _)
  apply sum_le_sum
  intro p hp
  have h := (charges (Nat.prime_of_mem_primeFactors hp)).1
  simpa using log_le_sub_one_of_pos (show (0:ℝ)<1+((p:ℝ)-1)⁻¹ by positivity)

lemma radical_log {x : ℕ} (xp : 0< x) :
    ∑ p ∈ x.primeFactors, log p ≤ log x := by
  rw [←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply log_le_log (prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd xp x.prod_primeFactors_dvd)

lemma tail {x N : ℕ} (xp : 0< x) (ng : 1< N) :
    ∑ p ∈ x.primeFactors with N < p, ((p:ℝ)-1)⁻¹ ≤ log x/((N:ℝ)*log N) := by
  have nl : (0:ℝ)< log N := log_pos (by exact_mod_cast ng)
  have pos : (0:ℝ)< N*log N := by positivity
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  apply le_trans (sum_le_sum (g:=fun p : ℕ => log p) ?_)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans (radical_log xp)
  · intro p h
    have g := (mem_filter.mp h).2
    have low : (N:ℝ)≤(p:ℝ)-1 := by
      have a : (N:ℝ)+1 ≤ p := by exact_mod_cast g
      linarith
    have np : (0:ℝ)< N := by positivity
    have logle := log_le_log (show 0<(N:ℝ) by positivity) (show (N:ℝ) ≤ p by exact_mod_cast g.le)
    rw [mul_comm,←div_eq_mul_inv, div_le_iff₀ (by linarith : (0:ℝ) < p-1)]
    calc (N:ℝ)*log N≤((p:ℝ)-1)*log p := mul_le_mul low logle nl.le (by linarith)
         _ = _ := mul_comm ..

#print axioms divisor_gain
#print axioms prime_sigma
#print axioms gain_of_dvd
#print axioms layer
#print axioms charges
#print axioms step_bound
#print axioms radical_log
#print axioms tail
end
end SigmaKestrel

/-! Partitioning the observation period localizes the two-sided visits with a controlled loss. -/

namespace SigmaKestrel
noncomputable section
open Finset Filter
open scoped Classical
variable {S T : Finset ℕ} {k L N r i j : ℕ}

lemma pieces (w : 0< L) (h : N≤ k*L) (s : S⊆range N) (r : ℕ) :
    S.card≤(close S r L).card+k*(r+r) := by
  let T := fun j => S.filter fun i => i/L=j
  have d (j) : (T j \ close S r L).card≤ r+r := by
    apply sparse (filter_subset _ _)
    intro a b c e
    have u : a/L=c/L := (mem_filter.mp b).2.trans (mem_filter.mp e).2.symm
    have x := Nat.mod_add_div a L
    rw [u] at x
    have y := Nat.mod_add_div c L
    have z := Nat.mod_lt a w
    omega
  have a : S \ close S r L⊆(range k).biUnion (fun j => T j \ close S r L) := by
    intro i e
    obtain ⟨g,y⟩ := mem_sdiff.mp e
    have c := (Nat.div_lt_iff_lt_mul w).mpr ((mem_range.mp (s g)).trans_le h)
    exact mem_biUnion.mpr ⟨i/L,mem_range.mpr c,mem_sdiff.mpr ⟨mem_filter.mpr ⟨g,rfl⟩,y⟩⟩
  have b : (S \ close S r L).card≤ k*(r+r) := by
    apply (card_le_card a).trans
    refine card_biUnion_le.trans ((sum_le_sum fun j _ => d j).trans ?_)
    simp
  rw [card_sdiff_of_subset (show close S r L⊆S from filter_subset _ _)] at b
  omega

#print axioms pieces
end
end SigmaKestrel

/-! Visits above the fifth root have finite total reciprocal weight in a strictly superquintic orbit. -/

namespace SigmaKestrel
noncomputable section
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open Finset Filter Real
open scoped Classical

lemma distant_four {x : ℕ} (xp : 1< x) :
    ((x).primeFactors.filter (fun p => x < p^5)).card ≤ 4 := by
  let S := (x).primeFactors.filter (fun p => x < p^5)
  have lp : 0< log x := log_pos (by exact_mod_cast xp)
  have term (p : ℕ) (hp : p∈S) : log x < 5*log p := by
    have b := (mem_filter.mp hp).2
    have c : x< p^5 := b
    have l := log_lt_log (show 0<(x:ℝ) by positivity) (show (x:ℝ)<(p:ℝ)^5 by exact_mod_cast c)
    simpa only [log_pow,Nat.cast_ofNat] using l
  have sub : S ⊆ x.primeFactors := filter_subset ..
  have b := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p) sub
    (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans
    (radical_log xp.ne_zero.bot_lt)
  change ∑ p ∈ S, log p ≤ log x at b
  change S.card≤4
  by_contra! many
  have a := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0< S.card)) term
  rw [sum_const,nsmul_eq_mul,←mul_sum] at a
  have c : (5:ℝ)≤ S.card := by exact_mod_cast many
  linarith only [a,b,mul_le_mul_of_nonneg_right c lp.le]

lemma distant_index {x d i p : ℕ} (low : i^(5*d+1) ≤ x^d)
    (high : x < p^5) : i^(5*d+1) ≤ p^(5*d) := by
  rw [pow_mul]
  exact low.trans (Nat.pow_le_pow_left high.le _)

theorem distant_cost {x : ℕ → ℕ} {d : ℕ} (dp : 0< d) (pos : ∀ i, 1< x i)
    (lower : ∃ I : ℕ, ∀ i ≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N, ∑ i ∈ range N, (∑ p ∈ (x i).primeFactors.filter (fun p => x i < p^5), ((p:ℝ)-1)⁻¹) ≤ C := by
  let A := 5*d+1
  let B := 5*d
  have bp : 0< B := by unfold B; positivity
  have ba : B< A := Nat.lt_succ_self _
  let a := (A:ℝ)/B
  have bp' : (0:ℝ)< B := by exact_mod_cast bp
  have ap : 1< a := (one_lt_div bp').mpr (by exact_mod_cast ba)
  let row (i : ℕ) := (∑ p ∈ (x i).primeFactors.filter (fun p => x i < p^5), ((p:ℝ)-1)⁻¹)
  have non (i : ℕ) : 0 ≤ row i :=
    sum_nonneg fun _ hp => (charges (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le
  suffices h : Summable row from ⟨∑' i, row i,fun N => h.sum_le_tsum (range N) (fun i _ => non i)⟩
  obtain ⟨I,hI⟩ := lower
  apply Summable.of_norm_bounded_eventually ((Real.summable_nat_rpow_inv.mpr ap).mul_left 8)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (I+1)] with i late
  have xp := pos i
  have ip : (0:ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  let y := (i:ℝ)^a
  have yp : 0< y := rpow_pos_of_pos ip _
  have term (p : ℕ) (hp : p ∈ (x i).primeFactors.filter (fun p => x i < p^5)) : ((p:ℝ)-1)⁻¹ ≤ 2*y⁻¹ := by
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors h
    have v : y^B ≤ (p:ℝ)^B := by
      dsimp only [y]
      rw [←rpow_mul_natCast ip.le,show a*(B:ℝ)=A from div_mul_cancel₀ _ bp'.ne',rpow_natCast]
      exact_mod_cast distant_index (hI i (by omega)) hp
    have l := (pow_le_pow_iff_left₀ yp.le (Nat.cast_nonneg p) bp.ne').mp v
    exact (charges pr).2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ yp l) (by norm_num))
  rw [Real.norm_eq_abs,abs_of_nonneg (non i)]
  have z := sum_le_sum term
  rw [sum_const,nsmul_eq_mul] at z
  have bound : (((x i).primeFactors.filter (fun p => x i < p^5)).card:ℝ)≤4 := by exact_mod_cast distant_four xp
  change row i ≤ 8*y⁻¹
  change row i ≤ _ at z
  nlinarith only [z,mul_le_mul_of_nonneg_right bound (inv_pos.mpr yp).le]

#print axioms distant_four
#print axioms distant_index
#print axioms distant_cost
end
end SigmaKestrel

/-! Control the full orbit by fifth-root visits, with a finite additive error and a logarithmic tail. -/

namespace SigmaKestrel
noncomputable section
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma
open Finset Filter Real
open scoped Classical

lemma split_step {x N : ℕ} (xp : 1< x) (np : ¬x.Prime) (ng : 1< N) :
    log (σ 1 x - 1 : ℕ) ≤ log x +
      (∑ p ∈ Nat.primesLE N, if p ∣ x ∧ p^5 ≤ x then ((p:ℝ)-1)⁻¹ else 0) +
      (∑ p ∈ (x).primeFactors.filter (fun p => x < p^5), ((p:ℝ)-1)⁻¹) + log x/((N:ℝ)*log N) := by
  let P := x.primeFactors
  let f := fun p : ℕ => ((p:ℝ)-1)⁻¹
  let R := P.filter fun p => p^5≤ x
  have sub : R.filter (·≤ N) ⊆ (Nat.primesLE N).filter (fun p => p ∣ x ∧ p^5 ≤ x) := by
    intro p h
    obtain ⟨mem,le⟩ := mem_filter.mp h
    obtain ⟨h,g⟩ := mem_filter.mp mem
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,pr⟩,dv,g⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=f) sub
    (fun p hp _ => (charges (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1.le)
  conv_rhs at a => rw [sum_filter]
  have sub' : R.filter (N<·) ⊆ P.filter (N<·) := filter_subset_filter _ (filter_subset ..)
  have b := (sum_le_sum_of_subset_of_nonneg (f:=f) sub' (fun _ hp _ =>
    (charges (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le)).trans
    (tail (by omega : 0< x) ng)
  have c := sum_filter_add_sum_filter_not P (fun p => p^5≤ x) f
  have e := sum_filter_add_sum_filter_not R (·≤ N) f
  simp only [not_le] at c e
  have g := step_bound x xp np
  dsimp only [P,R,f] at a b c e
  linarith only [a,b,c,e,g]

/- Summing the log increments and counting visits only once for each prime and term. -/

theorem total_price {x : ℕ → ℕ} {d : ℕ} (dp : 0< d)
    (mono : StrictMono x) (pos : ∀ i, 1< x i) (st : ∀ i, x (i+1)+1=σ 1 (x i))
    (np : ∀ i, ¬(x i).Prime)
    (lower : ∃ I : ℕ, ∀ i ≥ I, i^(5*d+1) ≤ (x i)^d) :
    ∃ C : ℝ, ∀ N : ℕ, 1< N → log (x N) ≤ C +
      (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p^5 ≤ x i).card:ℝ) * ((p:ℝ)-1)⁻¹) + log (x N)/log N := by
  obtain ⟨C,cap⟩ := distant_cost dp pos lower
  refine ⟨C+log (x 0),?_⟩
  intro N ng
  have nl : 0< log N := log_pos (by exact_mod_cast ng)
  let w (i : ℕ) := ∑ p ∈ Nat.primesLE N, if p ∣ x i ∧ p^5 ≤ x i then ((p:ℝ)-1)⁻¹ else 0
  let row (i : ℕ) := (∑ p ∈ (x i).primeFactors.filter (fun p => x i < p^5), ((p:ℝ)-1)⁻¹)
  let E := log (x N)/((N:ℝ)*log N)
  have one (i : ℕ) (hi : i ∈ range N) :
      log (x (i+1))-log (x i) ≤ w i + row i + E := by
    have h := split_step (pos i) (np i) ng
    rw [←st,Nat.add_sub_cancel] at h
    have hl := log_le_log (show 0<(x i:ℝ) by have := pos i; positivity)
      (show (x i:ℝ)≤ x N by exact_mod_cast mono.monotone (mem_range.mp hi).le)
    have hE : log (x i)/((N:ℝ)*log N) ≤ E := by dsimp only [E]; gcongr
    change log (x (i+1)) ≤ log (x i) + w i + row i + _ at h
    linarith only [h,hE]
  have swap : (∑ i ∈ range N, w i) = (∑ p ∈ Nat.primesLE N, (((range N).filter fun i => p ∣ x i ∧ p^5 ≤ x i).card:ℝ) * ((p:ℝ)-1)⁻¹) := by
    unfold w
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    simp only [←sum_filter,sum_const,nsmul_eq_mul]
  have v := sum_le_sum one
  rw [sum_range_sub (fun i => log (x i)),sum_add_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul,swap,
    show (N:ℝ)*E=log (x N)/log N by dsimp only [E]; field_simp] at v
  have b : ∑ i ∈ range N, row i ≤ C := cap N
  linarith only [b,v]

#print axioms split_step
#print axioms total_price
end
end SigmaKestrel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.lean#L43-L298 (via LTS Wiki)
namespace SigmaKestrel.Normal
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

theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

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

#print axioms prime_residue
#print axioms no_three
#print axioms even_step_square
#print axioms normal_form
end SigmaKestrel.Normal
