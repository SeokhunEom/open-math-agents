import SigmaWideEvaluate

/-! For each prime only a single denominator may have a deficient valuation. -/

namespace SigmaJoint
noncomputable section
open Filter Finset
open scoped Classical
variable {m d k i j : ℕ} {x y : ℚ}

lemma product (m : ℕ) (f : ℕ → ℕ) (s : d≠0) (h : k≠0) (e : ∀ i,f i ≠ 0)
    (a : ∀ i j,i < m+1 → j < m+1 → i≠j → d ∣ k*Nat.lcm (f i) (f j)) :
    d^m ∣ k^m * ∏ i ∈ range (m+1), f i := by
  have u : (∏ i ∈ range (m+1), f i) ≠ 0 := prod_ne_zero_iff.mpr fun i _ => e i
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero m s) (mul_ne_zero (pow_ne_zero m h) u)).mp
  intro p
  rw [Nat.factorization_pow,Nat.factorization_mul (pow_ne_zero _ h) u,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,Nat.factorization_prod_apply (fun i _ => e i)]
  let S := range (m+1)
  obtain ⟨i,hi,g⟩ := exists_min_image S (fun j => (f j).factorization p) (by
    exact ⟨0,mem_range.mpr (Nat.succ_pos _)⟩)
  have b : ∀ j ∈ S.erase i,d.factorization p ≤ k.factorization p+(f j).factorization p := by
    intro j w
    obtain ⟨ne,z⟩ := mem_erase.mp w
    have v := (Nat.factorization_le_iff_dvd s
      (mul_ne_zero h (Nat.lcm_ne_zero (e i) (e j)))).mpr
        (a i j (mem_range.mp hi) (mem_range.mp z) ne.symm) p
    rw [Nat.factorization_mul h (Nat.lcm_ne_zero (e i) (e j)),
      Nat.factorization_lcm (e i) (e j),Finsupp.add_apply,Finsupp.sup_apply,
      sup_eq_right.mpr (g j z)] at v
    exact v
  have r := sum_le_sum b
  have c : (S.erase i).card=m := by rw [card_erase_of_mem hi];simp [S]
  rw [sum_add_distrib,sum_const,sum_const,c,smul_eq_mul,smul_eq_mul] at r
  exact r.trans (Nat.add_le_add_left (sum_le_sum_of_subset (erase_subset i S)) _)

#print axioms product
end
end SigmaJoint
