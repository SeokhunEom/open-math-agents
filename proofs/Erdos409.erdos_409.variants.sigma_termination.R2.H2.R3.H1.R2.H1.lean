import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2

/-!
Isolate the class seven modulo twelve by the three real characters.
Its cutoff contributes 5/28 times log N while the other primes
contribute 3/4 times log N, up to a bounded error. Iterating the
square-root estimate bounds the sum of the weights without logarithms.
-/

namespace SigmaVisitMass
noncomputable section
open Finset Filter Real
open scoped ArithmeticFunction.sigma Classical
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2 (charges)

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
    ∑ p ∈ Nat.primesLE (2^(j + 1)), (log p / (p * ((p : ℝ) - 1))) ≤
      (∑ p ∈ Nat.primesLE (2^j), (log p / (p * ((p : ℝ) - 1)))) + 2 * log 4 * (1 / 2 : ℝ)^j := by
  let P := Nat.primesLE (2^(j + 1))
  let Q := Nat.primesLE (2^j)
  have sub : Q ⊆ P := fun p h => by
    obtain ⟨le, pr⟩ := Nat.mem_primesLE.mp h
    exact Nat.mem_primesLE.mpr ⟨le.trans (by rw [pow_succ]; omega), pr⟩
  have D := sum_sdiff sub (f := fun p : ℕ => log p / (p * ((p : ℝ) - 1)))
  have M : ∑ p ∈ P \ Q, (log p / (p * ((p : ℝ) - 1))) * (2 : ℝ)^(2 * j) ≤ ∑ p ∈ P, log p := by
    apply le_trans (sum_le_sum (g := fun p : ℕ => log p) ?_)
    · exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ => log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
    · intro p h
      obtain ⟨hp, out⟩ := mem_sdiff.mp h
      have pr := (Nat.mem_primesLE.mp hp).2
      have lt : 2^j < p := by by_contra! no; exact out (Nat.mem_primesLE.mpr ⟨no, pr⟩)
      have a : (2 : ℝ)^j + 1 ≤ p := by exact_mod_cast lt
      have size : (2 : ℝ)^(2 * j) ≤ (p : ℝ) * (p - 1) := by
        rw [two_mul, pow_add]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      have lg : 0 ≤ log p := log_nonneg (by exact_mod_cast pr.one_lt.le)
      have both : 0 < (p : ℝ) * (p - 1) := by
        have z : (1 : ℝ) < p := by exact_mod_cast pr.one_lt
        positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ both]
      exact mul_le_mul_of_nonneg_left size lg
  rw [←sum_mul, ←Chebyshev.theta_eq_sum_primesLE_log] at M
  have b := M.trans (Chebyshev.theta_le_log4_mul_x (by positivity))
  push_cast at b
  have g : ∑ p ∈ P \ Q, (log p / (p * ((p : ℝ) - 1))) ≤ 2 * log 4 * (1 / 2 : ℝ)^j := by
    apply le_of_mul_le_mul_right (a := (2 : ℝ)^(2 * j)) _ (by positivity)
    convert b using 1
    rw [two_mul, pow_add, one_div, inv_pow, pow_succ]
    field_simp
    rw [two_mul, pow_add]; ring
  linarith only [g, D]

/- The three real characters needed to isolate 7 modulo 12, with their bounded partial sums. -/

namespace Arc

def tab (j : Fin 3) (n : ℕ) : ℤ :=
  if j = 0 then (if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0)
  else if j = 1 then (if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0)
  else if n = 1 ∨ n = 11 then 1 else if n = 5 ∨ n = 7 then -1 else 0

def pref (j : Fin 3) (n : ℕ) : ℤ :=
  if j = 0 then (if n % 3 = 1 then 1 else 0)
  else if j = 1 then (if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0)
  else if 1 ≤ n ∧ n ≤ 4 then 1 else if 7 ≤ n ∧ n ≤ 10 then -1 else 0

def ch (j : Fin 3) (n : ℕ) : ℝ := tab j (n % 12)
def A (j : Fin 3) (n : ℕ) : ℝ := pref j (n % 12)
def H (j : Fin 3) (n : ℕ) := ∑ k ∈ Icc 1 n, ch j k / k

lemma table_mul : ∀ j : Fin 3, ∀ a b : Fin 12,
    tab j (a.val * b.val % 12) = tab j a.val * tab j b.val := by decide

lemma ch_mul (j : Fin 3) (m n : ℕ) : ch j (m * n) = ch j m * ch j n := by
  unfold ch
  rw [Nat.mul_mod]
  exact_mod_cast table_mul j ⟨_, Nat.mod_lt m (by decide)⟩ ⟨_, Nat.mod_lt n (by decide)⟩

lemma ch_abs (j : Fin 3) (n : ℕ) : |ch j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |tab k a.val|≤ 1 := by decide
  unfold ch
  exact_mod_cast t j ⟨_, Nat.mod_lt n (by decide)⟩

lemma A_abs (j : Fin 3) (n : ℕ) : |A j n| ≤ 1 := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12, |pref k a.val|≤ 1 := by decide
  unfold A
  exact_mod_cast t j ⟨_, Nat.mod_lt n (by decide)⟩

lemma A_succ (j : Fin 3) (n : ℕ) : A j (n + 1) = A j n + ch j (n + 1) := by
  have t : ∀ k : Fin 3, ∀ a : Fin 12,
      pref k ((a.val + 1) % 12) = pref k a.val + tab k ((a.val + 1) % 12) := by decide
  unfold A ch
  rw [Nat.add_mod n 1 12]
  exact_mod_cast t j ⟨_, Nat.mod_lt n (by decide)⟩

lemma H_succ (j : Fin 3) (n : ℕ) :
    H j (n + 1) = H j n + ch j (n + 1) / ((n : ℝ) + 1) := by
  unfold H
  rw [sum_Icc_succ_top (by omega)]
  push_cast
  rfl

end Arc

/- Explicit harmonic character bounds by summation by parts. -/

namespace Arc

def V (j : Fin 3) (n : ℕ) := H j n - A j n / ((n : ℝ) + 1)

lemma v_diff (j : Fin 3) (n : ℕ) :
    |V j (n + 1) - V j n| ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  have g : V j (n + 1) - V j n = A j (n + 1) * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
    unfold V
    rw [H_succ, A_succ, Nat.cast_add_one]
    ring
  have l : 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [g, abs_mul, abs_of_nonneg l]
  exact mul_le_of_le_one_left l (A_abs j _)

lemma v_tail (j : Fin 3) {i n : ℕ} (h : i ≤ n) :
    |V j n - V j i| ≤ 1 / ((i : ℝ) + 1) - 1 / ((n : ℝ) + 1) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    apply (abs_sub_le (V j (n + 1)) (V j n) (V j i)).trans
    rw [Nat.cast_add_one, show (n : ℝ) + 1 + 1 = n + 2 by ring]
    linarith only [v_diff j n, ih]

lemma harmonic_tail (j : Fin 3) {i n : ℕ} (h : i ≤ n) :
    |H j n - H j i| ≤ 2 / ((i : ℝ) + 1) := by
  have de (m : ℕ) : |H j m - V j m| ≤ 1 / ((m : ℝ) + 1) := by
    rw [V, sub_sub_cancel, abs_div, abs_of_pos (by positivity : (0 : ℝ) < m + 1)]
    exact div_le_div_of_nonneg_right (A_abs j m) (by positivity)
  have u := abs_sub_le (H j n) (V j n) (H j i)
  have v := abs_sub_le (V j n) (V j i) (H j i)
  rw [abs_sub_comm (V j i)] at v
  rw [show 2 / ((i : ℝ) + 1) = 1 / ((i : ℝ) + 1) + 1 / ((i : ℝ) + 1) by ring]
  linarith only [de i, de n, v_tail j h, u, v]

lemma harmonic_lower (j : Fin 3) {n : ℕ} (h : 1 ≤ n) : 1 / 6 ≤ H j n := by
  by_cases lo : n < 2
  · have e : n = 1 := by omega
    subst n
    fin_cases j <;> norm_num [H, ch, tab]
  have b : 1 / 2 ≤ V j 2 := by
    fin_cases j <;> norm_num [V, H_succ, H, ch, A, pref, tab, show Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  have d := (abs_le.mp (v_tail j (le_of_not_gt lo))).1
  have r := (abs_le.mp (A_abs j n)).1
  have w := div_le_div_of_nonneg_right r (by positivity : 0 ≤ (n : ℝ) + 1)
  unfold V at b d
  push_cast at b d
  norm_num only [neg_div, show (2 : ℝ) + 1 = 3 by norm_num] at b d w
  linarith only [b, d, w]

end Arc

/- The character-weighted sum of log n / n is uniformly bounded. -/

namespace Arc

def incr (n : ℕ) := log ((n : ℝ) + 1) - log n

lemma integral_log (n : ℕ) : ∑ i ∈ Icc 1 n, incr i = log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, incr, Nat.cast_add_one]
    ring

lemma log_id (j : Fin 3) (n : ℕ) :
    ∑ i ∈ Icc 1 n, ch j i / i * log i =
      H j n * log ((n : ℝ) + 1) - ∑ i ∈ Icc 1 n, H j i * incr i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih, incr, H_succ, Nat.cast_add_one]
    ring

lemma incr_bound {i : ℕ} (ip : 0 < i) :
    0 ≤ incr i ∧ incr i ≤ 1 / (i : ℝ) := by
  have p : (0 : ℝ) < i := by exact_mod_cast ip
  unfold incr
  refine ⟨sub_nonneg.mpr (log_le_log p (by linarith)), ?_⟩
  rw [←log_div (by positivity) p.ne']
  apply (log_le_sub_one_of_pos (by positivity)).trans
  exact le_of_eq (by field_simp; ring)

lemma reciprocal_sum (n : ℕ) :
    ∑ i ∈ Icc 1 n, 2 * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1)) = 2 * (1 - 1 / ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.cast_add_one]
    ring

theorem log_bound (j : Fin 3) (n : ℕ) :
    |∑ i ∈ Icc 1 n, ch j i / i * log i| ≤ 2 := by
  rw [log_id, ←integral_log, mul_sum, ←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum (g := fun i : ℕ => 2 * (1 / (i : ℝ) - 1 / ((i : ℝ) + 1))) ?_)
  · rw [reciprocal_sum]
    linarith [show 0 ≤ 1 / ((n : ℝ) + 1) by positivity]
  intro i hi
  obtain ⟨ip, il⟩ := mem_Icc.mp hi
  have gt : 0 < i := ip
  obtain ⟨a, b⟩ := incr_bound gt
  rw [←sub_mul, abs_mul, abs_of_nonneg a]
  apply (mul_le_mul (harmonic_tail j il) b a (by positivity)).trans
  have : (0 : ℝ) < i := by exact_mod_cast gt
  exact le_of_eq (by field_simp; ring)

end Arc

/- A finite weighted von Mangoldt identity, via a change of variables among multiples. -/

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

lemma multiples (f : ℕ → ℝ) {d N : ℕ} (dp : 0 < d) :
    ∑ m ∈ Icc 1 (N / d), f (m * d) = ∑ n ∈ Icc 1 N with d ∣ n, f n := by
  apply sum_bij (fun m _ => m * d)
  · intro m hm
    obtain ⟨mp, le⟩ := mem_Icc.mp hm
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos mp dp, (Nat.le_div_iff_mul_le dp).mp le⟩,
      dvd_mul_left _ _⟩
  · intro m _ n _ eq
    exact Nat.eq_of_mul_eq_mul_right dp eq
  · intro n hn
    obtain ⟨hn, dv⟩ := mem_filter.mp hn
    obtain ⟨np, le⟩ := mem_Icc.mp hn
    have e := Nat.div_mul_cancel dv
    have pt : 0 < n / d := by
      by_contra! bad
      rw [Nat.eq_zero_of_le_zero bad, zero_mul] at e
      omega
    exact ⟨n / d, mem_Icc.mpr ⟨pt, (Nat.le_div_iff_mul_le dp).mpr (e.le.trans le)⟩, e⟩
  · intro _ _; rfl

theorem convolution (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, f n * log n = ∑ d ∈ Icc 1 N, Λ d * ∑ m ∈ Icc 1 (N / d), f (m * d) := by
  have row (n : ℕ) (hn : n ∈ Icc 1 N) :
      f n * log n = ∑ d ∈ Icc 1 N, if d ∣ n then Λ d * f n else 0 := by
    obtain ⟨np, nl⟩ := mem_Icc.mp hn
    have v : (Icc 1 N).filter (·∣ n) = n.divisors := by
      ext d
      rw [mem_filter, mem_Icc, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, by omega⟩, fun h =>
        ⟨⟨Nat.pos_of_dvd_of_pos h.1 np, (Nat.le_of_dvd np h.1).trans nl⟩, h.1⟩⟩
    rw [←sum_filter, v, ←sum_mul, ArithmeticFunction.vonMangoldt_sum, mul_comm]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [←sum_filter, ←mul_sum, multiples f (mem_Icc.mp hd).1]

lemma psi_bound (N : ℕ) :
    ∑ d ∈ Icc 1 N, Λ d ≤ (log 4 + 4) * N := by
  have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h
  apply le_trans _ h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc (by omega) le_rfl)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

end Arc

/- A uniform elementary bound for the three character twists of the von Mangoldt sum. -/

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

def tw (j : Fin 3) (d : ℕ) := Λ d * (ch j d / d)
def T (j : Fin 3) (N : ℕ) := ∑ d ∈ Icc 1 N, tw j d

lemma convolution_tw (j : Fin 3) (N : ℕ) :
    |∑ d ∈ Icc 1 N, tw j d * H j (N / d)| ≤ 2 := by
  apply le_trans _ (log_bound j N)
  rw [convolution (fun n => ch j n / n)]
  apply le_of_eq
  congr 1
  apply sum_congr rfl
  intro d _
  rw [tw, mul_assoc, H, mul_sum]
  congr 1
  apply sum_congr rfl
  intro m _
  rw [ch_mul, Nat.cast_mul]
  ring

lemma round_tw {N d : ℕ} (dp : 1 ≤ d) :
    (N : ℝ) * (1 / (d : ℝ)) * (2 / (((N / d : ℕ) : ℝ) + 1)) ≤ 2 := by
  have pd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from dp)
  have v : (N : ℝ) ≤ d * (((N / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N dp).le
  field_simp
  linarith

lemma round_error (j : Fin 3) {N d : ℕ} (dp : 1 ≤ d) :
    (N : ℝ)*|tw j d * H j N - tw j d * H j (N / d)| ≤ Λ d * 2 := by
  have non : 0 ≤Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [←mul_sub, tw, abs_mul, abs_mul, abs_of_nonneg non, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
  have u := harmonic_tail j (Nat.div_le_self N d)
  have l := div_le_div_of_nonneg_right (ch_abs j d) (Nat.cast_nonneg (α:=ℝ) d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (round_tw (N := N) dp) non)
  calc
    _ ≤ (N : ℝ) * (Λ d * (1 / d) * (2 / (((N / d : ℕ) : ℝ) + 1))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left l non) u (abs_nonneg _) (by positivity))
        (Nat.cast_nonneg N)
    _ = _ := by ring

theorem twist (j : Fin 3) {N : ℕ} (np : 1 ≤ N) :
    |T j N| ≤ 12 * (log 4 + 5) := by
  have err : |T j N * H j N - ∑ d ∈ Icc 1 N, tw j d * H j (N / d)| ≤ (log 4 + 4) * 2 := by
    rw [T, sum_mul, ←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_of_mul_le_mul_left _ (by exact_mod_cast (show 0 < N from np) : 0 < (N : ℝ))
    rw [mul_sum]
    apply (sum_le_sum (fun d hd => round_error j (N := N) (mem_Icc.mp hd).1)).trans
    rw [←sum_mul]
    linarith only [psi_bound N]
  have h := harmonic_lower j np
  have l := abs_sub_abs_le_abs_sub (T j N * H j N) (∑ d ∈ Icc 1 N, tw j d * H j (N / d))
  rw [abs_mul, abs_of_pos (by linarith : 0 < H j N)] at l
  nlinarith only [l, err, convolution_tw j N, mul_le_mul_of_nonneg_left h (abs_nonneg (T j N))]

end Arc

/- The elementary upper estimate for the untwisted sum. -/

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

def W (N : ℕ) := ∑ d ∈ Icc 1 N, Λ d / d

lemma total {N : ℕ} (np : 1 ≤ N) : W N ≤ log N + (log 4 + 4) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from np)
  have floorSum : ∑ d ∈ Icc 1 N, Λ d * (↑(N / d : ℕ) : ℝ) ≤ N * log N := by
    have id := convolution (fun _ => 1) N
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel] at id
    rw [←id]
    apply le_trans (sum_le_sum (g := fun _ => log N) ?_)
    · simp
    intro i hi
    obtain ⟨ip, ile⟩ := mem_Icc.mp hi
    apply log_le_log (by exact_mod_cast (show 0 < i from ip))
    exact_mod_cast ile
  have h (d : ℕ) (hd : d ∈ Icc 1 N) :
      (N : ℝ) * (Λ d /d) - Λ d ≤ Λ d * (↑(N / d : ℕ) : ℝ) := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    have r : (N : ℝ) / d - 1 ≤ (↑(N / d : ℕ) : ℝ) := by
      simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
        (Nat.sub_one_lt_floor ((N : ℝ) / d)).le
    apply le_trans _ (mul_le_mul_of_nonneg_left r ArithmeticFunction.vonMangoldt_nonneg)
    exact le_of_eq (by ring)
  have u := sum_le_sum h
  rw [sum_sub_distrib, ←mul_sum] at u
  apply le_of_mul_le_mul_left _ hN
  unfold W
  linarith only [u, psi_bound N, floorSum]

end Arc

/- Majorants for the primes in the 7 class and for the complement, using the three twists. -/

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

def flag (n : ℕ) := (1 + ch 0 n - ch 1 n - ch 2 n) / 4
def yes (n : ℕ) := flag n * (Λ n / n)
def no (n : ℕ) := (1 - flag n) * (Λ n / n)

lemma flag_bounds (n : ℕ) : 0 ≤ flag n ∧ flag n ≤ 1 := by
  have t : ∀ i : Fin 12,
      0 ≤ 1 + tab 0 i.val - tab 1 i.val - tab 2 i.val ∧
        1 + tab 0 i.val - tab 1 i.val - tab 2 i.val ≤ 4 := by decide
  let m := n % 12
  have h : (0 : ℝ) ≤ 1 + ch 0 n - ch 1 n - ch 2 n ∧
      1 + ch 0 n - ch 1 n - ch 2 n ≤ 4 := by
    unfold ch
    exact_mod_cast t ⟨m, Nat.mod_lt n (by decide)⟩
  unfold flag
  constructor <;> linarith

lemma flag_yes {p : ℕ} (rp : p % 12 = 7) : flag p = 1 := by
  norm_num [flag, ch, rp, tab, show (2:Fin 3) ≠ 0 by decide]

lemma flag_no {p : ℕ} (pp : p.Prime) (three : p ≠ 3) (rp : p % 12 ≠ 7) : flag p = 0 := by
  have r : p % 12 = 1 ∨ p % 12 = 2 ∨ p % 12 = 5 ∨ p % 12 = 11 := by
    have nt : ¬3 ∣ p := fun d => three ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d).symm
    have o := pp.eq_two_or_odd
    omega
  rcases r with r|r|r|r <;> norm_num [flag, ch, r, tab, show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]

lemma yes_nonneg (n : ℕ) : 0 ≤ yes n := mul_nonneg (flag_bounds _).1
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma no_nonneg (n : ℕ) : 0 ≤ no n := mul_nonneg (sub_nonneg.mpr (flag_bounds _).2)
  (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n))

lemma yes_sum (N : ℕ) :
    4 * ∑ n ∈ Icc 1 N, yes n = W N + T 0 N - T 1 N - T 2 N := by
  unfold W T
  rw [mul_sum, ←sum_add_distrib, ←sum_sub_distrib, ←sum_sub_distrib]
  exact sum_congr rfl fun n _ => by unfold yes flag tw; ring

lemma no_sum (N : ℕ) :
    4 * ∑ n ∈ Icc 1 N, no n = 3 * W N - T 0 N + T 1 N + T 2 N := by
  unfold W T
  rw [mul_sum, mul_sum, ←sum_sub_distrib, ←sum_add_distrib, ←sum_add_distrib]
  exact sum_congr rfl fun n _ => by unfold no flag tw; ring

def residueC : ℝ := 10 * (log 4 + 5)

theorem sums {N : ℕ} (np : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, yes n) ≤ (1 / 4 : ℝ) * log N + residueC ∧
    (∑ n ∈ Icc 1 N, no n) ≤ (3 / 4 : ℝ) * log N + residueC := by
  have h0 := abs_le.mp (twist 0 np)
  have h1 := abs_le.mp (twist 1 np)
  have h2 := abs_le.mp (twist 2 np)
  have ht := total np
  have lg : 0 ≤ log 4 := by positivity
  unfold residueC
  constructor
  · linarith [yes_sum N]
  · linarith [no_sum N]

end Arc

/- The surviving primes are charged to the complement and the 7 class at different cutoffs. -/

def kept (N X : ℕ) := (Nat.primesLE N).filter fun p => p % 12 ≠ 7 ∨ p^7 ≤ X
def w (p : ℕ) := ((p : ℝ) - 1)⁻¹

namespace Arc
open scoped ArithmeticFunction.vonMangoldt

private lemma pick_yes {P : Prop} [Decidable P] {x y : ℝ} (h : P) :
    (if P then x else y) = x := by simp [h]

private lemma pick_no {P : Prop} [Decidable P] {x y : ℝ} (h : ¬P) :
    (if P then x else y) = y := by simp [h]

lemma kept_point {N X p : ℕ} (hp : p ∈ kept N X) :
    log p / p ≤ no p + (if p ≤ Nat.nthRoot 7 X then yes p else 0) +
        (if p = 3 then log 3 / 3 else 0) := by
  obtain ⟨m, h⟩ := mem_filter.mp hp
  have pr := (Nat.mem_primesLE.mp m).2
  have nn := no_nonneg p
  have yn := yes_nonneg p
  by_cases p3 : p = 3
  · rw [pick_yes p3, p3]
    push_cast
    subst p
    split <;> linarith
  rw [pick_no p3, add_zero]
  by_cases y : p ≤ Nat.nthRoot 7 X
  · rw [pick_yes y, no, yes, ArithmeticFunction.vonMangoldt_apply_prime pr]
    exact le_of_eq (by ring)
  have ne := h.resolve_right fun l => y ((Nat.le_nthRoot_iff (by decide : 7 ≠ 0)).mpr l)
  rw [pick_no y, no, flag_no pr p3 ne, ArithmeticFunction.vonMangoldt_apply_prime pr]
  simp

lemma elementary_cap {N X : ℕ} (np : 0 < N) (xp : 0 < X) :
    (∑ p ∈ kept N X, log p / p) ≤ 3 / 4 * log N + 1 / 28 * log X + 2 * residueC + log 3 / 3 := by
  let Y := Nat.nthRoot 7 X
  have yp : 1 ≤ Y := (Nat.le_nthRoot_iff (by decide : 7 ≠ 0)).mpr (by rw [one_pow]; exact xp)
  have ys : Y^7 ≤ X := (Nat.le_nthRoot_iff (by decide : 7 ≠ 0)).mp (le_refl Y)
  have ly := log_le_log (show 0 < (Y : ℝ)^7 by positivity)
    (show (Y : ℝ)^7 ≤ X by exact_mod_cast ys)
  rw [log_pow] at ly
  push_cast at ly
  have sub : kept N X ⊆ Icc 1 N := fun p hp => by
    obtain ⟨l, q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨q.one_le, l⟩
  have a := sum_le_sum (fun p (hp : p ∈ kept N X) => kept_point hp)
  rw [sum_add_distrib, sum_add_distrib, ←sum_filter, sum_ite_eq'] at a
  have sn : ∑ p ∈ kept N X, no p ≤ 3 / 4 * log N + residueC :=
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => no_nonneg _)).trans (sums np).2
  have sb : (kept N X).filter (·≤ Y) ⊆ Icc 1 Y := fun p hp =>
    mem_Icc.mpr ⟨(mem_Icc.mp (sub (mem_filter.mp hp).1)).1, (mem_filter.mp hp).2⟩
  have sy : ∑ p ∈ kept N X with p ≤ Y, yes p ≤ 1 / 4 * log Y + residueC :=
    (sum_le_sum_of_subset_of_nonneg sb (fun _ _ _ => yes_nonneg _)).trans (sums yp).1
  have e : (if 3 ∈ kept N X then log 3 / 3 else 0) ≤ log 3 / 3 := by split <;> first | exact le_rfl | positivity
  dsimp only [Y] at sy ly
  linarith only [a, sn, sy, ly, e]

end Arc

/- A uniform mass bound with the actual visit weight. -/

lemma wpos {p : ℕ} (pr : p.Prime) : 0 < w p :=
  inv_pos.mpr (sub_pos.mpr (by exact_mod_cast pr.one_lt))

lemma correction (k : ℕ) :
    (∑ p ∈ Nat.primesLE (2^k), log p / (p * ((p : ℝ) - 1))) ≤ 4 * log 4 := by
  have sum (j : ℕ) :
      (∑ p ∈ Nat.primesLE (2^j), (log p / (p * ((p : ℝ) - 1)))) ≤ 2 * log 4*∑ i ∈ range j, (1 / 2 : ℝ)^i := by
    induction j with
    | zero =>
      have e : Nat.primesLE 1 = ∅ := by decide
      simp [e]
    | succ j ih => have b := layer j; rw [sum_range_succ]; linarith
  have b := (sum k).trans (mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (show 0 ≤ 2 * log 4 by positivity))
  linarith only [b]

def fixed : ℝ := 2 * Arc.residueC + log 3 / 3 + 4 * log 4

theorem mass {N X : ℕ} (np : 0 < N) (xp : 0 < X) :
    (∑ p ∈ kept N X, log p * w p) ≤ 3 / 4 * log N + 1 / 28 * log X + fixed := by
  have sub : kept N X ⊆ Nat.primesLE (2^N) := fun p hp => by
    obtain ⟨l, q⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨l.trans (Nat.lt_two_pow_self).le, q⟩
  have upper : (∑ p ∈ kept N X, log p / (p * ((p : ℝ) - 1))) ≤ 4 * log 4 := by
    apply le_trans _ (correction N)
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have h : (1 : ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_nonneg (log_nonneg h.le) (by positivity)
  have eq : (∑ p ∈ kept N X, log p * w p) =
      (∑ p ∈ kept N X, log p / p) + ∑ p ∈ kept N X, log p / (p * ((p : ℝ) - 1)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have a : (p : ℝ) ≠ 0 := by exact_mod_cast pr.ne_zero
    have z : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast pr.one_lt))
    unfold w
    field_simp
    ring
  unfold fixed
  linarith only [eq, upper, Arc.elementary_cap np xp]

variable {N : ℕ}

def weight (N : ℕ) := ∑ p ∈ N.primesLE, w p

lemma weight_sqrt (h : 4 ≤ N) : weight N ≤ weight N.sqrt + 8 := by
  have pN : 1 < N := by omega
  have nn : 0 < log N := log_pos (by exact_mod_cast pN)
  have sub : N.sqrt.primesLE ⊆ N.primesLE :=
    Nat.primesLE_mono (Nat.sqrt_lt_self pN).le
  let S := N.primesLE \ N.sqrt.primesLE
  have point (p : ℕ) (hp : p ∈ S) : log N * w p ≤ 4 * (log p / p) := by
    obtain ⟨g, t⟩ := mem_sdiff.mp hp
    obtain ⟨_, pr⟩ := Nat.mem_primesLE.mp g
    have e : N.sqrt < p := lt_of_not_ge fun a => t (Nat.mem_primesLE.mpr ⟨a, pr⟩)
    have b := log_le_log (show 0 < (N : ℝ) by positivity)
      (show (N : ℝ) ≤ (p : ℝ)^2 by exact_mod_cast (show N ≤ p^2 by rw [sq]; exact (Nat.sqrt_lt.mp e).le))
    rw [log_pow] at b
    push_cast at b
    have w2 : w p ≤ 2 * (p : ℝ)⁻¹ := (charges pr).2
    exact (mul_le_mul b w2 (wpos pr).le (by linarith)).trans (le_of_eq (by rw [div_eq_mul_inv]; ring))
  have u := sum_le_sum point
  rw [←mul_sum, ←mul_sum] at u
  have a : (∑ p ∈ S, log p / p) ≤ log N + log 4 := by
    refine le_trans ?_ (sum_prime_log_div_le (N := N) pN.le)
    apply sum_le_sum_of_subset_of_nonneg sdiff_subset
    intro p hp _
    have d := (Nat.mem_primesLE.mp hp).2
    exact div_nonneg (log_nonneg (by exact_mod_cast d.one_le)) (by positivity)
  have e := log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ N by exact_mod_cast h)
  have cap : ∑ p ∈ S, w p ≤ 8 := by
    apply le_of_mul_le_mul_left _ nn
    linarith only [a, u, e]
  have s : (∑ p ∈ S, w p) + weight N.sqrt = weight N := sum_sdiff sub
  linarith only [s, cap]

lemma small_weight (h : N ≤ 3) : weight N ≤ 4 := by
  have t : N.primesLE ⊆ range 4 := fun p hp =>
    mem_range.mpr ((Nat.mem_primesLE.mp hp).1.trans_lt (by omega))
  have b : ∀ p ∈ N.primesLE, w p ≤ 1 := by
    intro p hp
    have q : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    exact (inv_le_one₀ (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)
  refine (sum_le_sum b).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (card_le_card t).trans (le_of_eq (card_range _))

theorem weight_bound (h : 2 ≤ N) : weight N ≤ 20 + 16 * log (log N) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases a : N ≤ 3
    · have b := log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast h)
      have t := log_le_log (by norm_num : (0 : ℝ) < 2⁻¹)
        (show (2 : ℝ)⁻¹ ≤ log N by linarith [log_two_gt_d9])
      rw [log_inv] at t
      linarith only [small_weight a, t, log_two_lt_d9]
    have four : 4 ≤ N := by omega
    have m : 2 ≤ N.sqrt := Nat.le_sqrt.mpr four
    have ih' := ih N.sqrt (Nat.sqrt_lt_self (by omega)) m
    have u : (1 : ℝ) < N.sqrt := by exact_mod_cast (show 1 < N.sqrt by omega)
    have v := log_le_log (show 0 < (N.sqrt : ℝ)^2 by positivity)
      (show (N.sqrt : ℝ)^2 ≤ N by rw [sq]; exact_mod_cast Nat.sqrt_le N)
    rw [log_pow] at v
    push_cast at v
    have t := log_le_log (show 0 < 2 * log N.sqrt by have := log_pos u; positivity) v
    rw [log_mul (by norm_num) (log_pos u).ne'] at t
    linarith only [ih', t, log_two_gt_d9, weight_sqrt four]

lemma kept_weight (h : 2 ≤ N) (X : ℕ) :
    ∑ p ∈ kept N X, w p ≤ 20 + 16 * log (log N) := by
  apply le_trans _ (weight_bound h)
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  exact fun _ b _ => (wpos (Nat.mem_primesLE.mp b).2).le

lemma small_log {δ : ℝ} (e : 0 <δ) {C : ℝ} (c : 0 < C) :
    ∀ᶠ u : ℝ in atTop, C * log u ≤ u^δ := by
  filter_upwards [(isLittleO_log_rpow_atTop e).bound (inv_pos.mpr c),
    eventually_ge_atTop (1 : ℝ)] with u h v
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg v),
    abs_of_nonneg (rpow_nonneg (by linarith) δ)] at h
  exact (le_inv_mul_iff₀ c).mp h

lemma cube (u k : ℝ) (p : 0 < u) (h : k^3 ≤ u) (g : 0 ≤ k) :
    k^2 * u^((1 : ℝ) / 3) ≤ u := by
  have a : (u^((1 : ℝ) / 3))^3 = u := by
    simpa only [Nat.cast_ofNat, one_div] using
      rpow_inv_natCast_pow p.le (by decide : (3 : ℕ) ≠ 0)
  have b : k ≤ u^((1 : ℝ) / 3) := by
    by_contra! w
    have t := pow_lt_pow_left₀ w (show 0 ≤ u^((1 : ℝ) / 3) by positivity) (by decide : (3 : ℕ) ≠ 0)
    linarith only [t, h, a]
  calc
    _ ≤ (u^((1 : ℝ) / 3))^2 * u^((1 : ℝ) / 3) := by gcongr
    _ = _ := by rw [←pow_succ, a]

lemma boundary {ε : ℝ} (e : 0 <ε) :
    ∀ᶠ u : ℝ in atTop, ∀ k : ℕ, (k : ℝ)^3 ≤ u →
      4 * (k : ℝ)^2 * (20 + 16 * log u) ≤ε*u := by
  have s := small_log (by norm_num : (0 : ℝ) < 1 / 3) (show 0 < 144/ε by positivity)
  filter_upwards [s, tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 0] with u h l p
  intro k q
  rw [div_mul_eq_mul_div, div_le_iff₀ e] at h
  have b : 4 * (20 + 16 * log u) ≤ε*u^((1 : ℝ) / 3) := by linarith only [h, l]
  have r := mul_le_mul_of_nonneg_left b (sq_nonneg (k : ℝ))
  have t := mul_le_mul_of_nonneg_left (cube u k p q (by positivity)) e.le
  linarith only [r, t]

theorem distribution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2.H1 := by
  intro b hb
  let ε := (b - 65 / 14) / 2
  have e : 0 <ε := by dsimp only [ε];linarith only [hb]
  have l : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, l.eventually (boundary e),
    l.eventually (eventually_ge_atTop (5 * fixed/ε))] with N n w f
  intro k h
  have m := mass (N := N) (X:=N^5) (by omega) (by positivity)
  rw [Nat.cast_pow, log_pow] at m
  push_cast at m
  have t := mul_le_mul_of_nonneg_left (kept_weight n (N^5))
    (show 0 ≤ 4 * (k : ℝ)^2 by positivity)
  have g := (div_le_iff₀ e).mp f
  change (∑ p ∈ kept N (N^5), (5 * log p + 4 * (k : ℝ)^2) * SigmaVisitMass.w p) ≤ b * log N
  simp only [add_mul, mul_assoc, sum_add_distrib, ←mul_sum]
  have a : b = 65 / 14 + 2*ε := by unfold ε;ring
  rw [a]
  linarith only [m, t, w k h, g]

end
end SigmaVisitMass

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2.H1 :=
  SigmaVisitMass.distribution
