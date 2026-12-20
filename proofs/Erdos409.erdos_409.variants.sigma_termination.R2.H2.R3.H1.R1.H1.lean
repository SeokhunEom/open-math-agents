import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R1

/-!
An elementary bound for the divisor ratio.

The weight Λ(k)/k on the divisors of M has total mass at most
log P + 1 when log M ≤ P. To see this, replace P/k by its floor
plus one, then count multiples up to P and apply the divisor sum
identity for Λ. Using the identity once more gives the same upper
bound for the average of log d under the reciprocal weights 1/d
on divisors d of M. At most half the weight can lie above P^4
when log P ≥ 1. A harmonic sum now bounds σ(M)/M by 10 log P.
Taking P = N³ proves the required eventual estimate.
-/

open Filter Finset
open ArithmeticFunction hiding log
open scoped ArithmeticFunction.sigma Nat
open Real (log)

namespace OMA.SigmaMean

lemma average_floor (P M : ℕ) :
    (∑ k ∈ M.divisors, Λ k * (↑(P/k : ℕ) : ℝ)) ≤ P * log (P:ℝ) := by
  calc
    _ = ∑ k ∈ M.divisors, ∑ j ∈ range P, if k ∣ j+1 then Λ k else 0 := by
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.card_multiples, mul_comm]
    _ ≤ ∑ _j ∈ range P, log (P:ℝ) := by
      rw [sum_comm]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter]
      have sub : {k ∈ M.divisors | k ∣ j+1} ⊆ (j+1).divisors := by
        intro k hk
        exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hk).2, Nat.succ_ne_zero _⟩
      refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans ?_
      rw [vonMangoldt_sum]
      exact Real.log_le_log (by positivity)
        (by exact_mod_cast (show j+1 ≤ P from mem_range.mp hj))
    _ = _ := by simp

lemma log_weight {P : ℕ} (hp : 0 < P) {M : ℕ} (hm : log (M:ℝ) ≤ P) :
    (∑ k ∈ M.divisors, Λ k / (k:ℝ)) ≤ log (P:ℝ) + 1 := by
  apply le_of_mul_le_mul_left _ (show 0 < (P:ℝ) by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ M.divisors, (Λ k * (↑(P/k : ℕ) : ℝ) + Λ k) := by
      refine sum_le_sum fun k hk => ?_
      have h := Nat.pos_of_mem_divisors hk
      have hk' : (P:ℝ) ≤ (k:ℝ) * ((↑(P/k : ℕ) : ℝ) + 1) := by
        exact_mod_cast (Nat.lt_mul_div_succ P h).le
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (k:ℝ))]
      linarith only [mul_le_mul_of_nonneg_right hk' (vonMangoldt_nonneg (n := k))]
    _ ≤ _ := by
      rw [sum_add_distrib, vonMangoldt_sum, mul_add, mul_one]
      exact add_le_add (average_floor P M) hm

lemma row {M k : ℕ} (_hk : k ∈ M.divisors) :
    (∑ d ∈ M.divisors, if k ∣ d then Λ k / (d:ℝ) else 0) ≤
      (Λ k / (k:ℝ)) * ∑ t ∈ M.divisors, (t:ℝ)⁻¹ := by
  rw [← sum_filter, mul_sum]
  let S := {d ∈ M.divisors | k ∣ d}
  have mp (d : ℕ) (h : d ∈ S) : d/k ∈ M.divisors := by
    obtain ⟨hd, kd⟩ := mem_filter.mp h
    obtain ⟨dv,nz⟩ := Nat.mem_divisors.mp hd
    exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd kd).trans dv, nz⟩
  have inj : Set.InjOn (fun d : ℕ => d/k) (S : Set ℕ) := by
    intro a ha b hb eq
    have h := congrArg (k * ·) eq
    change k * (a/k) = k * (b/k) at h
    rwa [Nat.mul_div_cancel' (mem_filter.mp ha).2, Nat.mul_div_cancel' (mem_filter.mp hb).2] at h
  have sub : S.image (fun d => d/k) ⊆ M.divisors :=
    image_subset_iff.mpr fun d hd => mp d hd
  refine le_trans (b := ∑ t ∈ S.image (fun d => d/k), (Λ k / (k:ℝ)) * (t:ℝ)⁻¹) ?_
    (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ =>
      mul_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) (by positivity)))
  rw [sum_image inj]
  refine (sum_congr rfl fun d hd => ?_).le
  rw [← div_eq_mul_inv, div_div, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hd).2]

lemma log_moment {P : ℕ} (hp : 0 < P) {M : ℕ} (hm : log (M:ℝ) ≤ P) :
    (∑ d ∈ M.divisors, log (d:ℝ) / d) ≤
      (log (P:ℝ) + 1) * ∑ d ∈ M.divisors, (d:ℝ)⁻¹ := by
  calc
    _ = ∑ d ∈ M.divisors, ∑ k ∈ M.divisors, if k ∣ d then Λ k / (d:ℝ) else 0 := by
      refine sum_congr rfl fun d hd => ?_
      have eq : {k ∈ M.divisors | k ∣ d} = d.divisors := by
        ext k
        rw [mem_filter, Nat.mem_divisors, Nat.mem_divisors]
        have h := Nat.mem_divisors.mp hd
        exact ⟨fun a => ⟨a.2, (Nat.pos_of_mem_divisors hd).ne'⟩,
          fun a => ⟨⟨a.1.trans h.1, h.2⟩, a.1⟩⟩
      rw [← sum_filter, eq, ← sum_div, vonMangoldt_sum]
    _ ≤ (∑ k ∈ M.divisors, Λ k / (k:ℝ)) * ∑ d ∈ M.divisors, (d:ℝ)⁻¹ := by
      rw [sum_comm, sum_mul]
      exact sum_le_sum fun _ hk => row hk
    _ ≤ _ := mul_le_mul_of_nonneg_right (log_weight hp hm)
      (sum_nonneg fun _ _ => by positivity)

lemma reciprocal_sigma {M : ℕ} (hm : 0 < M) :
    (σ 1 M : ℝ) / M = ∑ d ∈ M.divisors, (d:ℝ)⁻¹ := by
  rw [sigma_one_apply, ← Nat.sum_div_divisors M (fun t => t), Nat.cast_sum, sum_div]
  refine sum_congr rfl fun d hd => ?_
  have h := Nat.mem_divisors.mp hd
  have hd' := Nat.pos_of_mem_divisors hd
  have eq : ((↑(M/d : ℕ)) : ℝ) * (d:ℝ) = (M:ℝ) := by
    exact_mod_cast Nat.div_mul_cancel h.1
  field_simp
  linarith only [eq]

lemma reciprocal_partial (M B : ℕ) :
    (∑ d ∈ M.divisors, if d ≤ B then (d:ℝ)⁻¹ else 0) ≤ 1 + log (B:ℝ) := by
  rw [← sum_filter]
  apply le_trans _ (harmonic_le_one_add_log B)
  rw [harmonic_eq_sum_Icc, Rat.cast_sum]
  simp only [Rat.cast_inv, Rat.cast_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1, (mem_filter.mp hd).2⟩
  · exact fun _ _ _ => by positivity

lemma tail {M P : ℕ} (hp : 0 < P) (hL : 1 ≤ log (P:ℝ)) (hm : log (M:ℝ) ≤ P) :
    (∑ d ∈ M.divisors, (d:ℝ)⁻¹) ≤ 10 * log (P:ℝ) := by
  let L := log (P:ℝ)
  let H := ∑ d ∈ M.divisors, (d:ℝ)⁻¹
  have h : 4*L*H ≤ (L+1)*H + 4*L*(1 + 4*L) := by
    have hsum := reciprocal_partial M (P^4)
    rw [Nat.cast_pow, Real.log_pow] at hsum
    norm_num at hsum
    refine le_trans ?_ (add_le_add (log_moment hp hm)
      (mul_le_mul_of_nonneg_left hsum (by unfold L; linarith)))
    unfold H
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have dh := Nat.pos_of_mem_divisors hd
    have hx : (1:ℝ) ≤ d := by exact_mod_cast dh
    by_cases small : d ≤ P^4
    · rw [if_pos small]
      exact le_add_of_nonneg_left (div_nonneg (Real.log_nonneg hx) (by positivity))
    · rw [if_neg small, mul_zero, add_zero, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := Real.log_le_log (show 0 < (P:ℝ)^4 by positivity)
        (show (P:ℝ)^4 ≤ d by exact_mod_cast (le_of_not_ge small))
      rw [Real.log_pow] at hh
      norm_num at hh
      exact hh
  change 1 ≤ L at hL
  change H ≤ 10 * L
  by_contra! hh
  linarith only [h, mul_lt_mul_of_pos_left hh (show 0 < 3*L-1 by linarith),
    mul_nonneg (show 0 ≤ L-1 by linarith) (show 0 ≤ L by linarith)]

end OMA.SigmaMean

open OMA.SigmaMean

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R1.H1 := by
  intro a ha
  have hL : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB := (Real.tendsto_log_atTop.comp hL).const_mul_atTop (show 0 < a-1 by linarith)
  filter_upwards [eventually_gt_atTop 0, hL.eventually (eventually_ge_atTop 1),
    hB.eventually (eventually_ge_atTop (log 30))] with n hn hl hb
  intro M hm hM
  change 1 ≤ log (n:ℝ) at hl
  change log 30 ≤ (a - 1) * log (log (n:ℝ)) at hb
  have eq : log ((↑(n^3 : ℕ)) : ℝ) = 3 * log (n:ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    norm_num
  have h := tail (pow_pos hn 3) (by rw [eq]; linarith)
    (M := M) (by rw [Nat.cast_pow]; exact hM)
  rw [← reciprocal_sigma hm, eq] at h
  have hs := sigma_pos 1 M hm.ne'
  have hl' : 0 < log (n:ℝ) := by linarith
  have h' := Real.log_le_log (by positivity)
    (show (σ 1 M : ℝ) / M ≤ 30 * log (n:ℝ) by linarith only [h])
  rw [Real.log_mul (by norm_num) hl'.ne'] at h'
  linarith only [h', hb]
