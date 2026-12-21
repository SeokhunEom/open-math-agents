import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3

-- Reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1.R2 of step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H1
-- Credit: @SeokhunEom

/-!
Two-sided returns to a prime at nearby times and heights.

Suppose C*x(i) ≥ i^5 throughout an admissible orbit. Stop at the first
m with C*x(m) ≥ N^5. There are at most N inputs, all below N^5.

The first hypothesis concerns primes alone. Those congruent to seven
modulo twelve are counted only up to the seventh root of N^5. The
second hypothesis controls the total weight lost by this cutoff.

The third hypothesis counts visits by a prime p at indices i < N
with x(i) < N^5. Count i only if there are at least k earlier and k
later visits at distance at most N/k, with height ratio less than
N^(5/k). The assertion asks for a saving on their weighted excess
above 5 log p for infinitely many N.

The label i/(N/k+1) + log_{N^5}(x(i)^k), using integer quotients
and logarithms, takes at most 2k different values on the inputs.
Both parts are monotone, so equal labels guarantee both proximity
tests. Deleting the ends of every class costs at most 4k^2 per prime.
The first hypothesis allows for this cost. The retained visits must
then contribute excess at least (5/14 - o(1))*log N by telescoping.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2

open Filter Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma Nat Classical
open Real
variable {x : ℕ → ℕ} {p N k m i j : ℕ}

/-- The logarithmic mass of the relevant residue classes, with an allowance for boundaries. -/
def H1 : Prop :=
  ∀ b : ℝ, 65 / 14 < b → ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, (k : ℝ)^3 ≤ log N →
    ∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        (5 * log p + 4 * (k : ℝ)^2) * ((p : ℝ) - 1)⁻¹ ≤ b * log N

/-- The cost of large primes congruent to seven over a bounded prefix. -/
def H2 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → StrictMono x → (∀ i, x (i + 1) + 1 = σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
    ∀ N m : ℕ, (∀ i < m, x i < N^5) →
      (∑ i ∈ range m, ∑ p ∈ (x i).primeFactors with p % 12 = 7 ∧ N^5 < p^7,
        ((p : ℝ) - 1)⁻¹) ≤ 85

/-- A saving on visits with repeated occurrences to both sides in time and height. -/
def H3 : Prop :=
  ∀ x : ℕ → ℕ, 1 < x 0 → StrictMono x → (∀ i, x (i + 1) + 1 = σ 1 (x i)) →
    (∀ i a b : ℕ, x i = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) →
    ∃ c : ℝ, c < 5 / 14 ∧ ∃ᶠ N : ℕ in atTop,
      ∃ k : ℕ, 0 < k ∧ (k : ℝ)^3 ≤ log N ∧
        let S (p : ℕ) := (range N).filter (fun i => x i < N^5 ∧ p ∣ x i)
        let A (i j : ℕ) := i < j ∧ k * (j - i) ≤ N ∧ x j^k < x i^k * N^5
        let T (p : ℕ) := (S p).filter (fun i =>
          k ≤ ((S p).filter (fun j => A j i)).card ∧ k ≤ ((S p).filter (A i)).card)
        (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
          max 0 (((T p).card : ℝ) - 5 * log p) * ((p : ℝ) - 1)⁻¹) ≤ c * log N

-- Elementary divisor bounds used in our R2.H1.R1.
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3 (strict_step)

lemma prime_sigma {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa [sum_range_succ, Nat.add_comm] using sigma_one_apply_prime_pow (i := 1) hp

lemma charges {p : ℕ} (hp : p.Prime) : 0 < ((p : ℝ) - 1)⁻¹ ∧ ((p : ℝ) - 1)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
  have lo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  constructor
  · exact inv_pos.mpr (by linarith)
  · rw [←one_div, ←div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

lemma geometric {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ j ∈ range (k + 1), (p : ℝ)^j) ≤ (p : ℝ)^k * (1 + ((p : ℝ) - 1)⁻¹) := by
  have lo : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have one : (p : ℝ) ≠ 1 := by linarith
  have eq : (p : ℝ) * ((p : ℝ) - 1)⁻¹ = 1 + ((p : ℝ) - 1)⁻¹ := by field_simp; ring
  induction k with
  | zero => simp [hp.one_lt.le]
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith only [ih, congrArg (fun v : ℝ => (p : ℝ)^k * v) eq]

lemma product_bound {S : Finset ℕ} {f g : ℕ → ℝ} (h : ∀ i ∈ S, 0 ≤ f i)
    (t : ∀ i ∈ S, f i ≤ g i) : ∏ i ∈ S, f i ≤ ∏ i ∈ S, g i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact mul_le_mul (t _ (mem_insert_self _ _))
      (ih (fun j hj => h j (mem_insert_of_mem hj)) (fun j hj => t j (mem_insert_of_mem hj)))
      (prod_nonneg fun j hj => h _ (mem_insert_of_mem hj))
      ((h i (mem_insert_self _ _)).trans (t i (mem_insert_self _ _)))

theorem step_bound (n : ℕ) (hn : 1 < n) (hc : ¬ n.Prime) :
    log ((σ 1 n - 1 : ℕ)) ≤ log n + ∑ p ∈ n.primeFactors, ((p : ℝ) - 1)⁻¹ := by
  have nz : n ≠ 0 := by omega
  have baseN : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := Nat.prod_factorization_pow_eq_self nz
  have base : (∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p)) = (n : ℝ) := by exact_mod_cast baseN
  have s := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) nz
  simp only [mul_one] at s
  have sr : ((σ 1 n : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ∑ i ∈ range (n.factorization p + 1), (p : ℝ)^i := by
    exact_mod_cast s
  have prod : ((σ 1 n - 1 : ℕ) : ℝ) ≤ n*∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    have first : (σ 1 n - 1 : ℕ) ≤ σ 1 n := Nat.sub_le ..
    calc
      _ ≤ ((σ 1 n : ℕ) : ℝ) := by exact_mod_cast first
      _ = _ := sr
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p) * (1 + ((p : ℝ) - 1)⁻¹) :=
        product_bound (by intros; positivity) (fun p h => geometric (Nat.prime_of_mem_primeFactors h) _)
      _ = _ := by rw [prod_mul_distrib, base]
  have pp : 0 < ((σ 1 n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (σ 1 n - 1 : ℕ) from (by omega : 0 < n).trans_le (strict_step hn hc).le)
  have g := log_le_log pp prod
  have nzp (p) (hp : p ∈ n.primeFactors) : 1 + ((p : ℝ) - 1)⁻¹ ≠ 0 := by
    have := (charges (Nat.prime_of_mem_primeFactors hp)).1
    positivity
  rw [log_mul (by positivity) (prod_ne_zero_iff.mpr nzp), log_prod nzp] at g
  refine g.trans (add_le_add_right ?_ _)
  apply sum_le_sum
  intro p hp
  have h := (charges (Nat.prime_of_mem_primeFactors hp)).1
  simpa using log_le_sub_one_of_pos (show (0 : ℝ) < 1 + ((p : ℝ) - 1)⁻¹ by positivity)

lemma radical_log {x : ℕ} (xp : 0 < x) :
    ∑ p ∈ x.primeFactors, log p ≤ log x := by
  rw [←log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  apply log_le_log (prod_pos fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)
  simpa only [Nat.cast_prod] using (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd xp x.prod_primeFactors_dvd)

lemma tail {x N : ℕ} (xp : 0 < x) (ng : 1 < N) :
    ∑ p ∈ x.primeFactors with N < p, ((p : ℝ) - 1)⁻¹ ≤ log x / ((N : ℝ) * log N) := by
  have nl : (0 : ℝ) < log N := log_pos (by exact_mod_cast ng)
  have pos : (0 : ℝ) < N * log N := by positivity
  apply (le_div_iff₀ pos).mpr
  rw [sum_mul]
  apply le_trans (sum_le_sum (g := fun p : ℕ => log p) ?_)
  · exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le))).trans (radical_log xp)
  · intro p h
    have g := (mem_filter.mp h).2
    have low : (N : ℝ) ≤ (p : ℝ) - 1 := by
      have a : (N : ℝ) + 1 ≤ p := by exact_mod_cast g
      linarith
    have np : (0 : ℝ) < N := by positivity
    have logle := log_le_log (show 0 < (N : ℝ) by positivity) (show (N : ℝ) ≤ p by exact_mod_cast g.le)
    rw [mul_comm, ←div_eq_mul_inv, div_le_iff₀ (by linarith : (0 : ℝ) < p - 1)]
    calc (N : ℝ) * log N ≤ ((p : ℝ) - 1) * log p := mul_le_mul low logle nl.le (by linarith)
         _ = _ := mul_comm ..

lemma few_before (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => j < i).card < r).card ≤ r := by
  let A := S.filter fun i => (S.filter fun j => j < i).card < r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ r
    simp [e]
  let m := A.max' v
  have t : A.erase m ⊆ S.filter (fun j => j < m) := by
    intro j h
    obtain ⟨q, e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1, lt_of_le_of_ne (A.le_max' _ e) q⟩
  have s := card_le_card t
  have g : m ∈ A := A.max'_mem v
  rw [card_erase_of_mem g] at s
  change A.card ≤ r
  have b := (mem_filter.mp g).2
  omega

lemma few_after (S : Finset ℕ) (r : ℕ) :
    (S.filter fun i => (S.filter fun j => i < j).card < r).card ≤ r := by
  let A := S.filter fun i => (S.filter fun j => i < j).card < r
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card ≤ r
    simp [e]
  let m := A.min' v
  have t : A.erase m ⊆ S.filter (fun j => m < j) := by
    intro j h
    obtain ⟨q, e⟩ := mem_erase.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp e).1, lt_of_le_of_ne (A.min'_le _ e) q.symm⟩
  have s := card_le_card t
  have g : m ∈ A := A.min'_mem v
  rw [card_erase_of_mem g] at s
  change A.card ≤ r
  have b := (mem_filter.mp g).2
  omega

theorem ends (S : Finset ℕ) (f : ℕ → ℕ) (r : ℕ) (A : ℕ → ℕ → Prop) [DecidableRel A]
    (hit : ∀ i ∈ S, ∀ j ∈ S, i < j → f i = f j → A i j) :
    let W := S.filter fun i => r ≤ (S.filter fun j => A j i).card ∧ r ≤ (S.filter (A i)).card
    S.card ≤ W.card + (S.image f).card * (r + r) := by
  intro W
  let T (a) := S.filter fun i => f i = a
  let U (a) := (T a).filter fun i => ((T a).filter fun j => j < i).card < r
  let V (a) := (T a).filter fun i => ((T a).filter fun j => i < j).card < r
  have b (a) : (U a ∪ V a).card ≤ r + r :=
    (card_union_le _ _).trans (Nat.add_le_add (few_before _ _) (few_after _ _))
  have s : S \ W ⊆ (S.image f).biUnion (fun a => U a ∪ V a) := by
    intro i hi
    obtain ⟨v, t⟩ := mem_sdiff.mp hi
    have m : i ∈ T (f i) := mem_filter.mpr ⟨v, rfl⟩
    refine mem_biUnion.mpr ⟨f i, mem_image_of_mem _ v, ?_⟩
    rw [mem_union]
    by_contra! h
    have l : r ≤ ((T (f i)).filter fun j => j < i).card :=
      le_of_not_gt fun w => h.1 (mem_filter.mpr ⟨m, w⟩)
    have q : r ≤ ((T (f i)).filter fun j => i < j).card :=
      le_of_not_gt fun w => h.2 (mem_filter.mpr ⟨m, w⟩)
    apply t
    refine mem_filter.mpr ⟨v, l.trans (card_le_card ?_), q.trans (card_le_card ?_)⟩
    · intro j hj
      obtain ⟨s, u⟩ := mem_filter.mp hj
      obtain ⟨d, e⟩ := mem_filter.mp s
      exact mem_filter.mpr ⟨d, hit j d i v u e⟩
    intro j hj
    obtain ⟨s, u⟩ := mem_filter.mp hj
    obtain ⟨d, e⟩ := mem_filter.mp s
    exact mem_filter.mpr ⟨d, hit i v j d u e.symm⟩
  have w : (S \ W).card ≤ (S.image f).card * (r + r) := by
    apply (card_le_card s).trans
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => b i).trans ?_)
    simp
  rw [card_sdiff_of_subset (show W ⊆ S from filter_subset _ _)] at w
  omega

lemma coincident (inc : StrictMono x) (pos : ∀ n, 1 < x n) (ng : 1 < N)
    (g : 0 < k) (u : i < j)
    (e : i / (N / k + 1) + Nat.log (N^5) (x i^k) = j / (N / k + 1) + Nat.log (N^5) (x j^k)) :
    i < j ∧ k * (j - i) ≤ N ∧ x j^k < x i^k * N^5 := by
  have a : i / (N / k + 1) ≤ j / (N / k + 1) := Nat.div_le_div_right u.le
  have b : Nat.log (N^5) (x i^k) ≤ Nat.log (N^5) (x j^k) :=
    Nat.log_mono_right (Nat.pow_le_pow_left (inc u).le k)
  refine ⟨u, ?_, ?_⟩
  · have m := Nat.lt_div_mul_add (a := j) (Nat.succ_pos (N / k))
    rw [show j / (N / k + 1) = i / (N / k + 1) by omega] at m
    have t := Nat.div_mul_le_self i (N / k + 1)
    simp only [Nat.succ_eq_add_one] at m
    have v : j - i ≤ N / k := by omega
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le g).mp v
  have w : 1 < N^5 := Nat.one_lt_pow (by decide) ng
  have m := Nat.lt_pow_succ_log_self w (x j^k)
  rw [pow_succ, show Nat.log (N^5) (x j^k) = Nat.log (N^5) (x i^k) by omega] at m
  exact m.trans_le (Nat.mul_le_mul_right _ (Nat.pow_log_le_self _
    (pow_ne_zero _ (Nat.zero_lt_of_lt (pos i)).ne')))

theorem localized (inc : StrictMono x) (pos : ∀ n, 1 < x n) (ng : 1 < N) (g : 0 < k) :
    let S (p : ℕ) := (range N).filter (fun i => x i < N^5 ∧ p ∣ x i)
    let A (i j : ℕ) := i < j ∧ k * (j - i) ≤ N ∧ x j^k < x i^k * N^5
    let T (p : ℕ) := (S p).filter (fun i =>
      k ≤ ((S p).filter (fun j => A j i)).card ∧ k ≤ ((S p).filter (A i)).card)
    ∀ p, (S p).card ≤ (T p).card + 4 * k^2 := by
  intro S A T p
  let f : ℕ → ℕ := fun i => i / (N / k + 1) + Nat.log (N^5) (x i^k)
  have e : (S p).image f ⊆ range (k + k) := by
    intro m h
    obtain ⟨i, b, rfl⟩ := mem_image.mp h
    obtain ⟨l, c, _⟩ := mem_filter.mp b
    have t : N < k * (N / k + 1) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k (N / k)]
      exact Nat.lt_div_mul_add g
    have d := (Nat.div_lt_iff_lt_mul (Nat.succ_pos (N / k))).mpr ((mem_range.mp l).trans t)
    have z : Nat.log (N^5) (x i^k) < k :=
      (Nat.log_lt_iff_lt_pow (Nat.one_lt_pow (by decide) ng)
        (pow_ne_zero _ (Nat.zero_lt_of_lt (pos i)).ne')).mpr (Nat.pow_lt_pow_left c g.ne')
    exact mem_range.mpr (Nat.add_lt_add d z)
  have b := card_le_card e
  rw [card_range] at b
  have s := ends (S p) f k A (fun _ _ _ _ u v => coincident inc pos ng g u v)
  apply s.trans
  have m := Nat.mul_le_mul_right (k + k) b
  rw [show (k + k) * (k + k) = 4 * k^2 by ring] at m
  exact Nat.add_le_add_left m _

lemma row {n : ℕ} (ng : 1 < N) (a : 1 < n) (h : n < N^5) (np : ¬n.Prime) :
    log (σ 1 n - 1 : ℕ) - log n ≤
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)) with p ∣ n, ((p : ℝ) - 1)⁻¹) +
      (∑ p ∈ n.primeFactors with p % 12 = 7 ∧ N^5 < p^7, ((p : ℝ) - 1)⁻¹) + 5 / (N : ℝ) := by
  let P := n.primeFactors.filter (·≤ N)
  let w := fun p : ℕ => ((p : ℝ) - 1)⁻¹
  have q : P.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5) ⊆
      (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)).filter (fun p => p ∣ n) := by
    intro p hp
    obtain ⟨m, t⟩ := mem_filter.mp hp
    obtain ⟨b, d⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨d, Nat.prime_of_mem_primeFactors b⟩, t⟩, Nat.dvd_of_mem_primeFactors b⟩
  have kept := sum_le_sum_of_subset_of_nonneg (f := w) q (fun _ hp _ =>
    (charges (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hp).1).1).2).1.le)
  have cut : P.filter (fun p => ¬(p % 12 ≠ 7 ∨ p^7 ≤ N^5)) ⊆
      n.primeFactors.filter (fun p => p % 12 = 7 ∧ N^5 < p^7) := by
    intro p hp
    obtain ⟨m, t⟩ := mem_filter.mp hp
    push Not at t
    exact mem_filter.mpr ⟨(mem_filter.mp m).1, t⟩
  have disc := sum_le_sum_of_subset_of_nonneg (f := w) cut (fun _ hp _ =>
    (charges (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).1.le)
  have nl := log_pos (by exact_mod_cast ng : (1 : ℝ) < N)
  have le := log_le_log (by positivity : 0 < (n : ℝ)) (show (n : ℝ) ≤ (N : ℝ)^5 by exact_mod_cast h.le)
  rw [log_pow] at le
  push_cast at le
  have big : (∑ p ∈ n.primeFactors with N < p, w p) ≤ 5 / (N : ℝ) := by
    apply (tail (by omega : 0 < n) ng).trans
    apply (div_le_div_of_nonneg_right le (by positivity : 0 ≤ (N : ℝ) * log N)).trans
    exact le_of_eq (by field_simp)
  have b := sum_filter_add_sum_filter_not P (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5) w
  have e := sum_filter_add_sum_filter_not n.primeFactors (·≤ N) w
  simp only [not_le] at e
  dsimp only [P, w] at b e big kept disc
  linarith only [b, e, big, kept, disc, step_bound n a np]

lemma prefix_bound (h : H2) (x0 : 1 < x 0) (inc : StrictMono x)
    (st : ∀ i, x (i + 1) + 1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ng : 1 < N) (le : m ≤ N) (small : ∀ i < m, x i < N^5) :
    log (x m) - log (x 0) ≤ (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
      (((range N).filter fun i => x i < N^5 ∧ p ∣ x i).card : ℝ) * ((p : ℝ) - 1)⁻¹) + 90 := by
  let K := (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5))
  let w := fun p : ℕ => ((p : ℝ) - 1)⁻¹
  let f := fun i : ℕ => ∑ p ∈ K with p ∣ x i, w p
  let e := fun i : ℕ => ∑ p ∈ (x i).primeFactors with p % 12 = 7 ∧ N^5 < p^7, w p
  have r (i : ℕ) (hi : i ∈ range m) :
      log (x (i + 1)) - log (x i) ≤ f i + e i + 5 / (N : ℝ) := by
    have np : ¬(x i).Prime := by
      intro q
      exact (inc (Nat.lt_succ_self i)).ne (Nat.add_right_cancel ((st i).trans (prime_sigma q))).symm
    have z := row ng (x0.trans_le (inc.monotone (Nat.zero_le i))) (small i (mem_range.mp hi)) np
    rw [←st, Nat.add_sub_cancel] at z
    exact z
  have bound : (∑ i ∈ range m, f i) ≤ (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
      (((range N).filter fun i => x i < N^5 ∧ p ∣ x i).card : ℝ) * ((p : ℝ) - 1)⁻¹) := by
    conv_lhs => simp only [f, sum_filter]
    rw [sum_comm (s := range m)]
    apply sum_le_sum
    intro p hp
    have u : (range m).filter (fun i => p ∣ x i) ⊆
        (range N).filter (fun i => x i < N^5 ∧ p ∣ x i) := by
      intro i v
      obtain ⟨v, g⟩ := mem_filter.mp v
      exact mem_filter.mpr ⟨range_mono le v, small i (mem_range.mp v), g⟩
    rw [←sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card u)
      (charges (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1.le
  have tail5 : (m : ℝ) * (5 / (N : ℝ)) ≤ 5 := by
    apply (mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ N by exact_mod_cast le)
      (by positivity : 0 ≤ 5 / (N : ℝ))).trans
    exact le_of_eq (by field_simp)
  have a := sum_le_sum r
  rw [sum_range_sub (fun j => log (x j)), sum_add_distrib, sum_add_distrib,
    sum_const, card_range, nsmul_eq_mul] at a
  have disc : ∑ i ∈ range m, e i ≤ 85 := h x x0 inc st ok N m small
  linarith only [bound, disc, a, tail5]

lemma cover (inc : StrictMono x) (pos : ∀ i, 1 < x i) (ng : 1 < N) (g : 0 < k) :
    let S (p : ℕ) := (range N).filter (fun i => x i < N^5 ∧ p ∣ x i)
    let A (i j : ℕ) := i < j ∧ k * (j - i) ≤ N ∧ x j^k < x i^k * N^5
    let T (p : ℕ) := (S p).filter (fun i =>
      k ≤ ((S p).filter (fun j => A j i)).card ∧ k ≤ ((S p).filter (A i)).card)
    (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
      (((range N).filter fun i => x i < N^5 ∧ p ∣ x i).card : ℝ) * ((p : ℝ) - 1)⁻¹) ≤
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        (5 * log p + 4 * (k : ℝ)^2) * ((p : ℝ) - 1)⁻¹) +
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        max 0 (((T p).card : ℝ) - 5 * log p) * ((p : ℝ) - 1)⁻¹) := by
  intro S A T
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have m : (S p).card ≤ (T p).card + 4 * k^2 := localized inc pos ng g p
  have v : ((S p).card : ℝ) ≤ (T p).card + 4 * (k : ℝ)^2 := by exact_mod_cast m
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (charges (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).1.le
  change ((S p).card : ℝ) ≤ _
  linarith only [v, le_max_right (0 : ℝ) (((T p).card : ℝ) - 5 * log p)]

lemma strict_of_floor {x : ℕ → ℕ} (h0 : 1 < x 0) (step : ∀ i, x (i + 1) + 1 = σ 1 (x i))
    {C : ℕ} (bound : ∀ i, i^5 ≤ C * x i) : StrictMono x := by
  have comp (i : ℕ) : ¬(x i).Prime := by
    intro p
    have hp := prime_sigma p
    have fix (j : ℕ) : x (i + j) = x i := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc]
        exact Nat.add_right_cancel ((step _).trans (by rw [ih, hp]))
    let k := C * x i + 1
    have h := bound (i + k)
    rw [fix] at h
    exact (show C * x i < i + k by unfold k; omega).not_ge
      ((Nat.le_self_pow (by decide : 5 ≠ 0) (i + k)).trans h)
  have grow (i : ℕ) (hi : 1 < x i) : x i < x (i + 1) := by
    have h := strict_step hi (comp i)
    rw [← step] at h
    omega
  have pos (i : ℕ) : 1 < x i := by
    induction i with
    | zero => exact h0
    | succ i ih => exact ih.trans (grow i ih)
  exact strictMono_nat_of_lt_succ fun i => grow i (pos i)

theorem crossing (h : H2) (x0 : 1 < x 0) (inc : StrictMono x)
    (st : ∀ i, x (i + 1) + 1 = σ 1 (x i))
    (ok : ∀ i a b : ℕ, x i = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    {C : ℕ} (cp : 0 < C) (reach : N^5 ≤ C * x N) (ng : 1 < N) (g : 0 < k) :
    let S (p : ℕ) := (range N).filter (fun i => x i < N^5 ∧ p ∣ x i)
    let A (i j : ℕ) := i < j ∧ k * (j - i) ≤ N ∧ x j^k < x i^k * N^5
    let T (p : ℕ) := (S p).filter (fun i =>
      k ≤ ((S p).filter (fun j => A j i)).card ∧ k ≤ ((S p).filter (A i)).card)
    5 * log N ≤
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        (5 * log p + 4 * (k : ℝ)^2) * ((p : ℝ) - 1)⁻¹) +
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        max 0 (((T p).card : ℝ) - 5 * log p) * ((p : ℝ) - 1)⁻¹) + 90 + log C + log (x 0) := by
  intro S A T
  have ex : ∃ m, N^5 ≤ C * x m := ⟨N, reach⟩
  let m := Nat.find ex
  have s (i) (hi : i < m) : x i < N^5 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ cp) (lt_of_not_ge (Nat.find_min ex hi))
  have pos (i) : 1 < x i := x0.trans_le (inc.monotone (Nat.zero_le i))
  have r := prefix_bound h x0 inc st ok ng (Nat.find_min' ex reach) s
  have b := cover inc pos ng g
  have u := log_le_log (show 0 < (N : ℝ)^5 by positivity)
    (show (N : ℝ)^5 ≤ C * (x m : ℝ) by exact_mod_cast (show N^5 ≤ C * x m from Nat.find_spec ex))
  rw [log_pow, log_mul (by positivity) (by have := pos m; positivity)] at u
  push_cast at u
  have b' : (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
      (((range N).filter fun i => x i < N^5 ∧ p ∣ x i).card : ℝ) * ((p : ℝ) - 1)⁻¹) ≤
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        (5 * log p + 4 * (k : ℝ)^2) * ((p : ℝ) - 1)⁻¹) +
      (∑ p ∈ (N.primesLE.filter (fun p => p % 12 ≠ 7 ∨ p^7 ≤ N^5)),
        max 0 (((T p).card : ℝ) - 5 * log p) * ((p : ℝ) - 1)⁻¹) := b
  change log (x m) - log (x 0) ≤ _ at r
  linarith only [b', u, r]

theorem main : H1 → H2 → H3 → OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3.H1 := by
  intro mass losses localBound x x0 st ok C
  by_contra! floor
  have cp : 0 < C := Nat.pos_of_ne_zero fun v => by simpa [v] using floor 1
  have inc := strict_of_floor x0 st floor
  obtain ⟨c, t, u⟩ := localBound x x0 inc st ok
  obtain ⟨b, b1, b2⟩ := exists_between (show (65 : ℝ) / 14 < 5 - c by linarith)
  have d : 0 < 5 - b - c := by linarith
  have grow : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hi := grow.eventually (eventually_gt_atTop ((90 + log C + log (x 0)) / (5 - b - c)))
  obtain ⟨N, ⟨k, g, z, v⟩, ng, h, a⟩ :=
    (u.and_eventually ((eventually_gt_atTop 1).and ((mass b b1).and hi))).exists
  have r := crossing losses x0 inc st ok cp (floor N) ng g
  have q := (div_lt_iff₀ d).mp a
  dsimp only at r v
  linarith only [h k z, q, r, v]

end OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2
