import SigmaHashVariance

/-! A single outcome simultaneously controls all deviations in any prescribed finite list of tests. -/

namespace SigmaHash
noncomputable section
open Finset
open scoped Classical
variable {Ω I R T H : Type} [Fintype Ω] {p : ℕ}

lemma average [Nonempty Ω] [Fintype T] (X : T → Ω → ℤ) (b : ℤ)
    (h : ∀ t, ∑ w, (X t w)^2 ≤ (Fintype.card Ω:ℤ)*b) :
    ∃ w, ∀ t, (X t w)^2 ≤ (Fintype.card T:ℤ)*b := by
  have u : ∑ w, ∑ t, (X t w)^2 ≤ ∑ _w : Ω, (Fintype.card T:ℤ)*b := by
    rw [sum_comm]
    refine (sum_le_sum (fun t _ => h t)).trans ?_
    simp only [sum_const,card_univ,nsmul_eq_mul]
    exact (mul_left_comm ..).le
  obtain ⟨w,_,v⟩ := Finset.exists_le_of_sum_le univ_nonempty u
  exact ⟨w,fun t => (single_le_sum (f := fun j => (X j w)^2)
    (fun _ _ => sq_nonneg _) (mem_univ t)).trans v⟩

lemma simultaneous [Nonempty Ω] [Fintype T] {Y : Ω → I → Prop} {r : I → R}
    (h : Trial p Y r) (M B L : ℕ) (S : T → Finset I)
    (m : ∀ t, (S t).card ≤ M)
    (b : ∀ t, ∀ i ∈ S t, ((S t).filter fun j => r i = r j).card ≤ B)
    (c : L^2 * Fintype.card T * p * B ≤ M) :
    ∃ w, ∀ t, |(L:ℤ)*err p Y (S t) w| ≤ M := by
  have v (t) : ∑ w, (err p Y (S t) w)^2 ≤ (Fintype.card Ω:ℤ)*((p:ℤ)*M*B) :=
    (variance h B _ (b t)).trans (by gcongr; exact m t)
  obtain ⟨w,u⟩ := average _ _ v
  refine ⟨w,fun t => ?_⟩
  have a : (L:ℤ)^2 * Fintype.card T * p * B ≤ M := by exact_mod_cast c
  apply (sq_le_sq₀ (abs_nonneg _) (Int.natCast_nonneg _)).mp
  rw [sq_abs,mul_pow]
  refine (mul_le_mul_of_nonneg_left (u t) (sq_nonneg _)).trans ?_
  convert! mul_le_mul_of_nonneg_right a (Int.natCast_nonneg M) using 1 <;> ring

#print axioms average
#print axioms simultaneous
end
end SigmaHash
