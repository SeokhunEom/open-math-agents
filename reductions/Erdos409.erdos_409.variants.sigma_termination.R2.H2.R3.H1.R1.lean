import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R1 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1
-- Credit: @SeokhunEom

/-!
A criterion for slow growth in terms of common divisors at distinct times.

Write f(n) = log (σ(n)/n). The increments f(p^(k+1)) - f(p^k) are
nonnegative. If x_i divide M, weight each increment by
(u - v*r)^2 where r inputs are divisible by p^(k+1). This gives

  2uv ∑ f(x_i) ≤ u² f(M) + v² ∑∑ f(gcd(x_i,x_j)).

Suppose that C x_N ≥ N^5 for every N. Stop at the first m with
C x_m ≥ N^5, so m ≤ N. The preceding terms have product M with
log M ≤ N³ for large N. On the left, the sum up to m dominates
5 log N minus a constant by telescoping. On the right the diagonal
is the same sum, with a smaller coefficient.

Taking u = 5 log N and v = log log N, H1 forces the off-diagonal
sum through N terms to be at least (25 - o(1)) (log N)^2 / log log N.
H2 asks for a strict saving in this pair statistic infinitely often.
It involves no growth assumption or conclusion on the terms.
-/

open Filter Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma Nat
open Real (log)

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R1

/-- A weak upper estimate for the maximal order of the divisor ratio.
It is enough to have the right leading coefficient on a logarithmic scale. -/
def H1 : Prop :=
  ∀ a : ℝ, 1 < a → ∀ᶠ N : ℕ in atTop, ∀ M : ℕ, 0 < M → log (M:ℝ) ≤ (N:ℝ)^3 →
    log ((σ 1 M : ℝ) / M) ≤ a * log (log (N:ℝ))

/-- Limit the total contribution from divisors shared between distinct times.
There is no bound on the size of an individual term of the orbit. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → StrictMono x → (∀ i, x (i+1)+1 = σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a*b → a.Coprime b → a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    ∃ c : ℝ, c < 25 ∧ ∃ᶠ N : ℕ in atTop,
      log (log (N:ℝ)) * (∑ i ∈ range N, ∑ j ∈ (range N).erase i,
        log ((σ 1 (Nat.gcd (x i) (x j)) : ℝ) / Nat.gcd (x i) (x j))) ≤
        c * log (N:ℝ)^2

lemma sum_layers (f : ℕ → ℝ) (h0 : f 0 = 0) {m a : ℕ} (ha : a ≤ m) :
    f a = ∑ k ∈ range m, (f (k+1) - f k) * if k < a then 1 else 0 := by
  rw [← sum_subset (range_mono ha)]
  · exact (show f a = ∑ k ∈ range a, (f (k+1) - f k) by
      rw [sum_range_sub, h0, sub_zero]).trans (sum_congr rfl fun k hk => by
        rw [if_pos (mem_range.mp hk), mul_one])
  · intro k _ hk
    simp [mem_range.mpr.mt hk]

lemma layer_quadratic (f : ℕ → ℝ) (h0 : f 0 = 0) (hf : Monotone f)
    (g : ℕ → ℕ) (N m : ℕ) (hg : ∀ i < N, g i ≤ m) (u v : ℝ) :
    2 * u * v * (∑ i ∈ range N, f (g i)) ≤ u^2 * f m +
      v^2 * ∑ i ∈ range N, ∑ j ∈ range N, f (min (g i) (g j)) := by
  let D := fun k => f (k+1) - f k
  let b := fun k i => if k < g i then (1:ℝ) else 0
  let A := fun k => ∑ i ∈ range N, b k i
  have one : (∑ i ∈ range N, f (g i)) = ∑ k ∈ range m, D k * A k := by
    simp only [A, mul_sum]
    rw [sum_comm (s := range m)]
    exact sum_congr rfl fun i hi => sum_layers f h0 (hg i (mem_range.mp hi))
  have two : (∑ i ∈ range N, ∑ j ∈ range N, f (min (g i) (g j))) =
      ∑ k ∈ range m, D k * (A k)^2 := by
    simp only [A, sq, sum_mul, mul_sum]
    rw [sum_comm (s := range m)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s := range m)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_layers f h0 ((min_le_left (g i) (g j)).trans (hg i (mem_range.mp hi)))]
    refine sum_congr rfl fun k _ => ?_
    by_cases h : k < g i <;> simp [D, b, h]
  have total : f m = ∑ k ∈ range m, D k := by
    simpa only [D, h0, sub_zero] using (sum_range_sub f m).symm
  rw [one, two, total, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hd : 0 ≤ D k := sub_nonneg.mpr (hf (Nat.le_succ k))
  nlinarith only [mul_nonneg hd (sq_nonneg (u - v * A k))]

variable {f : ℕ → ℝ}

lemma one_value (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n)) : f 1 = 0 := by
  simp [hf, isMultiplicative_sigma.map_one]

lemma power_growth (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {p : ℕ} (hp : p.Prime) : Monotone fun k : ℕ => f (p^k) := by
  apply monotone_nat_of_le_succ
  intro k
  have h := hp.pos
  have hs := sigma_pos 1 (p^k) (by positivity)
  simp only [hf]
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have step : σ 1 (p^(k+1)) = p * σ 1 (p^k) + 1 := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_succ, sigma_one_apply_prime_pow hp]
  rw [step, pow_succ]
  push_cast
  nlinarith only [show 0 ≤ (p:ℝ)^k by positivity]

lemma sum_prime_parts (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {M n : ℕ} (hM : M ≠ 0) (hn : n ∣ M) :
    f n = ∑ p ∈ M.primeFactors, f (p ^ n.factorization p) := by
  have nz := ne_zero_of_dvd_ne_zero hM hn
  rw [← sum_subset (Nat.primeFactors_mono hn hM)]
  · have prod : σ 1 n = ∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) := by
      simpa only [Finsupp.prod, Nat.support_factorization] using
        isMultiplicative_sigma.multiplicative_factorization (σ 1) nz
    have fac : (n:ℝ) = ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ) := by
      rw [← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization nz]
    simp only [hf]
    rw [prod, Nat.cast_prod, fac, ← prod_div_distrib, Real.log_prod]
    intro p hp
    have hp' := (Nat.mem_primeFactors.mp hp).1.pos
    have hs := sigma_pos 1 (p^n.factorization p) (by positivity)
    positivity
  · intro p hp h
    have nd : ¬ p ∣ n :=
      fun hpn => h (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hpn, nz⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd nd, pow_zero, one_value hf]

/-- For any divisors of M, the logarithmic divisor ratios satisfy a quadratic
inequality. A prime power dividing r of the inputs contributes a nonnegative
multiple of (u - v*r)^2. -/
theorem gcd_quadratic {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {M : ℕ} (hM : M ≠ 0) {N : ℕ} {x : ℕ → ℕ} (hx : ∀ i < N, x i ∣ M)
    (u v : ℝ) :
    2 * u * v * (∑ i ∈ range N, f (x i)) ≤ u^2 * f M +
      v^2 * ∑ i ∈ range N, ∑ j ∈ range N, f (Nat.gcd (x i) (x j)) := by
  have nz (i : ℕ) (hi : i < N) := ne_zero_of_dvd_ne_zero hM (hx i hi)
  have one : (∑ i ∈ range N, f (x i)) =
      ∑ p ∈ M.primeFactors, ∑ i ∈ range N, f (p ^ (x i).factorization p) := by
    rw [sum_comm (s := M.primeFactors)]
    exact sum_congr rfl fun i hi => sum_prime_parts hf hM (hx i (mem_range.mp hi))
  have two : (∑ i ∈ range N, ∑ j ∈ range N, f (Nat.gcd (x i) (x j))) =
      ∑ p ∈ M.primeFactors, ∑ i ∈ range N, ∑ j ∈ range N,
        f (p ^ min ((x i).factorization p) ((x j).factorization p)) := by
    rw [sum_comm (s := M.primeFactors)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s := M.primeFactors)]
    refine sum_congr rfl fun j hj => ?_
    have dvd := (Nat.gcd_dvd_left (x i) (x j)).trans (hx i (mem_range.mp hi))
    rw [sum_prime_parts hf hM dvd,
      Nat.factorization_gcd (nz i (mem_range.mp hi)) (nz j (mem_range.mp hj))]
    simp only [Finsupp.inf_apply]
  rw [one, two, sum_prime_parts hf hM (dvd_refl M), mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  apply layer_quadratic (fun k => f (p^k)) (by rw [pow_zero, one_value hf])
    (power_growth hf (Nat.mem_primeFactors.mp hp).1) (fun i => (x i).factorization p)
  exact fun i hi => (Nat.factorization_le_iff_dvd (nz i hi) hM).mpr (hx i hi) p

lemma ratio_nonneg {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {n : ℕ} (hn : n ≠ 0) : 0 ≤ f n := by
  rw [sum_prime_parts hf hn (dvd_refl n)]
  refine sum_nonneg fun p hp => ?_
  have h := power_growth hf (Nat.mem_primeFactors.mp hp).1 (Nat.zero_le (n.factorization p))
  simpa only [pow_zero, one_value hf] using h

lemma pair_bound {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {x : ℕ → ℕ} (hx : ∀ i, 0 < x i) {m N : ℕ} (hm : m ≤ N) :
    (∑ i ∈ range m, ∑ j ∈ range m, f (Nat.gcd (x i) (x j))) ≤
    (∑ i ∈ range m, f (x i)) +
      ∑ i ∈ range N, ∑ j ∈ (range N).erase i, f (Nat.gcd (x i) (x j)) := by
  have nn (i j : ℕ) := ratio_nonneg hf (Nat.gcd_pos_of_pos_left (x j) (hx i)).ne'
  have row (i : ℕ) (hi : i ∈ range m) :
      (∑ j ∈ range m, f (Nat.gcd (x i) (x j))) ≤
      f (x i) + ∑ j ∈ (range N).erase i, f (Nat.gcd (x i) (x j)) := by
    rw [← sum_erase_add _ _ hi, Nat.gcd_self, add_comm]
    exact add_le_add_right
      (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (range_mono hm))
        (fun j _ _ => nn i j)) _
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib]
  exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    fun i _ _ => sum_nonneg fun j _ => nn i j) _

lemma log_path {f : ℕ → ℝ} (hf : ∀ n : ℕ, f n = log ((σ 1 n : ℝ) / n))
    {x : ℕ → ℕ} (hx : ∀ i, 0 < x i) (step : ∀ i, x (i+1)+1 = σ 1 (x i)) (m : ℕ) :
    log (x m) - log (x 0) ≤ ∑ i ∈ range m, f (x i) := by
  rw [← sum_range_sub (fun i => log (x i))]
  refine sum_le_sum fun i _ => ?_
  have xi := hx i
  have yi := hx (i+1)
  have hσ := sigma_pos 1 _ xi.ne'
  rw [hf, Real.log_div (by positivity) (by positivity)]
  exact sub_le_sub (Real.log_le_log (by positivity)
    (by exact_mod_cast (Nat.le_succ _).trans_eq (step i))) le_rfl

/-- Stop at the first crossing. Up to that time all factors in the product
are at most N^5, regardless of later growth. -/
lemma crossing {x : ℕ → ℕ} (hx : ∀ i, 0 < x i) {C N : ℕ} (hC : 0 < C)
    (hn : 5 ≤ N) (h : N^5 ≤ C * x N) :
    ∃ m ≤ N, N^5 ≤ C * x m ∧ log ((∏ i ∈ range m, x i : ℕ) : ℝ) ≤ (N:ℝ)^3 := by
  have ex : ∃ m, N^5 ≤ C * x m := ⟨N, h⟩
  let m := Nat.find ex
  have hm : m ≤ N := Nat.find_min' ex h
  refine ⟨m, hm, Nat.find_spec ex, ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hx i).ne')]
  have hN : (5:ℝ) ≤ N := by exact_mod_cast hn
  calc
    _ ≤ ∑ _i ∈ range m, (N:ℝ)^2 := by
      refine sum_le_sum fun i hi => ?_
      have lt : C * x i < N^5 := lt_of_not_ge (Nat.find_min ex (mem_range.mp hi))
      have le := (Nat.le_mul_of_pos_left (x i) hC).trans lt.le
      have pos : 0 < (x i:ℝ) := by exact_mod_cast hx i
      refine (Real.log_le_log pos (show (x i:ℝ) ≤ (N:ℝ)^5 by exact_mod_cast le)).trans ?_
      rw [Real.log_pow]
      norm_num
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < (N:ℝ) by linarith)]
    _ = (m:ℝ) * N^2 := by simp
    _ ≤ (N:ℝ)^3 := by
      rw [pow_succ' _ 2]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (sq_nonneg _)

lemma collision_floor {L V c ε D F G : ℝ} (hL : 0 < L) (hV : 0 < V)
    (he : ε ≤ 1) (hv : V ≤ ε * L) (hc : c + 40 * ε < 25)
    (hd : (5 - ε) * L ≤ D) (hf : F ≤ (1 + ε) * V) (hg : V * G ≤ c * L^2)
    (hq : 2 * (5 * L) * V * D ≤ (5 * L)^2 * F + V^2 * (D + G)) :
    False := by
  have hu : (10 * L - V) * D ≤ 25 * (1 + ε) * L^2 + V * G := by
    apply le_of_mul_le_mul_left _ hV
    linarith only [hq, mul_le_mul_of_nonneg_left hf (sq_nonneg (5 * L))]
  have hn : (5 - ε) * L ≥ 0 := mul_nonneg (by linarith) hL.le
  have h10 : 0 ≤ 10 * L - V := by
    linarith only [hv, mul_le_mul_of_nonneg_right he hL.le, hL]
  have hl := mul_le_mul (show (10 - ε) * L ≤ 10 * L - V by linarith only [hv])
    hd hn h10
  linarith only [hl, hu, hg, mul_lt_mul_of_pos_right hc (sq_pos_of_pos hL),
    mul_nonneg (sq_nonneg ε) (sq_nonneg L)]

lemma large_scales {ε : ℝ} (he : 0 < ε) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, 5 ≤ N ∧ 0 < log (N:ℝ) ∧ 0 < log (log (N:ℝ)) ∧
      log (log (N:ℝ)) ≤ ε * log (N:ℝ) ∧ B ≤ ε * log (N:ℝ) := by
  have h : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 5, h.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp h).eventually (eventually_gt_atTop 0),
    h.eventually (Real.isLittleO_log_id_atTop.bound he),
    (h.const_mul_atTop he).eventually (eventually_ge_atTop B)] with n hn hL hV hs hB
  refine ⟨hn, hL, hV, ?_, hB⟩
  change 0 < log (log (n:ℝ)) at hV
  simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hL, abs_of_pos hV] using hs

lemma strict_of_floor {x : ℕ → ℕ} (h0 : 1 < x 0) (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    {C : ℕ} (bound : ∀ i, i^5 ≤ C * x i) : StrictMono x := by
  have comp (i : ℕ) : ¬(x i).Prime := by
    intro p
    have hp : σ 1 (x i) = x i + 1 := by
      simpa [sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) p)
    have fix (j : ℕ) : x (i+j) = x i := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc]
        exact Nat.add_right_cancel ((step _).trans (by rw [ih, hp]))
    let k := C * x i + 1
    have h := bound (i+k)
    rw [fix] at h
    exact (show C * x i < i+k by unfold k; omega).not_ge
      ((Nat.le_self_pow (by decide : 5 ≠ 0) (i+k)).trans h)
  have grow (i : ℕ) (hi : 1 < x i) : x i < x (i+1) := by
    have h := OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.strict_step hi (comp i)
    rw [← step] at h
    omega
  have pos (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact ih.trans (grow i ih)
  exact strictMono_nat_of_lt_succ fun i => grow i (pos i)

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H1 := by
  intro size shares x h0 step allowed C
  by_contra! bound
  have hC : 0 < C := by
    by_contra! h
    have hh := bound 1
    simp [Nat.eq_zero_of_le_zero h] at hh
  have mono := strict_of_floor h0 step bound
  have hx (i : ℕ) : 0 < x i := (Nat.zero_lt_of_lt h0).trans_le (mono.monotone (Nat.zero_le i))
  obtain ⟨c, hc, many⟩ := shares x h0 mono step allowed
  let ε := min 1 ((25 - c) / 41)
  have he : 0 < ε := lt_min (by norm_num) (by linarith)
  have gap : c + 40 * ε < 25 := by
    linarith only [hc, show ε ≤ (25 - c) / 41 from min_le_right _ _]
  obtain ⟨N, hg, hs, hn, hL, hV, hv, hb⟩ :=
    (many.and_eventually ((size (1 + ε) (by linarith)).and
      (large_scales he (log (C:ℝ) + log (x 0:ℝ))))).exists
  obtain ⟨m, hm, cross, cap⟩ := crossing hx hC hn (bound N)
  let M := ∏ i ∈ range m, x i
  have nz : M ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (hx i).ne'
  let f := fun n : ℕ => log ((σ 1 n : ℝ) / n)
  have hf (n : ℕ) : f n = log ((σ 1 n : ℝ) / n) := rfl
  have hd : (5 - ε) * log (N:ℝ) ≤ ∑ i ∈ range m, f (x i) := by
    have hpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hh := Real.log_le_log (pow_pos hpos 5)
      (show (N:ℝ)^5 ≤ (C:ℝ) * x m by exact_mod_cast cross)
    rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast (hx m).ne')] at hh
    norm_num at hh
    linarith only [log_path hf hx step m, hb, hh]
  apply collision_floor hL hV (min_le_left _ _) hv gap hd (hs M (Nat.pos_of_ne_zero nz) cap) hg
  have dvd (i : ℕ) (hi : i < m) : x i ∣ M := dvd_prod_of_mem x (mem_range.mpr hi)
  exact (gcd_quadratic hf nz dvd _ _).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (pair_bound hf hx hm) (sq_nonneg _)) _)

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R1
