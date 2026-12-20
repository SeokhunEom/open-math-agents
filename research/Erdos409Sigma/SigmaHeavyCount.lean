import SigmaHeavyRun

/-! Count intervals with two large factors in the square part, using disjoint consecutive segments. -/

namespace SigmaHeavy
noncomputable section
open Finset Filter ArithmeticFunction SigmaVojta.Orbit
open scoped ArithmeticFunction.sigma Nat Classical
open SigmaSupercubic (gain_of_dvd step_formula)
variable {a e u v n M L H k i j b d B N : ℕ} {x : ℕ → ℕ}

def hits (M : ℕ) (x : ℕ → ℕ) (b n : ℕ) :=
  ((Ico b n).filter fun i => Deep M (x i)).card

lemma join (h : b≤ i) (v : i≤ j) : hits M x b j=hits M x b i+hits M x i j := by
  unfold hits
  rw [←Ico_union_Ico_eq_Ico h v,filter_union]
  exact card_union_of_disjoint ((Ico_disjoint_Ico_consecutive b i j).mono
    (filter_subset _ _) (filter_subset _ _))

lemma cover (h : b≤ i) (v : j≤ n) : hits M x i j≤ hits M x b n :=
  card_le_card (filter_subset_filter _ (Ico_subset_Ico h v))

lemma nonempty (h : ∃ i≤ L,Deep M (x (b+i))) : 1 ≤ hits M x b (b+(L+2)) := by
  obtain ⟨i,r,t⟩ := h
  exact card_pos.mpr ⟨b+i,mem_filter.mpr ⟨mem_Ico.mpr (by omega),t⟩⟩

lemma double (s : Chain x) (g : 2^H> x (b+H*L)) :
    ∃ j< H,x (b+(j+1)*L)<2*x (b+j*L) := by
  by_contra! h
  have f (i) (p : i≤ H) : 2^i ≤ x (b+i*L) := by
    induction i with
    | zero => simpa only [pow_zero,zero_mul,add_zero] using (s.gt b).le
    | succ i ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (h i p)
  exact g.not_ge (f H le_rfl)

lemma exponential (d : ℕ) : ∀ᶠ n : ℕ in atTop,n^d < 2^n := by
  filter_upwards [SigmaReach.logs d 1,eventually_ge_atTop 1] with n g h
  rw [pow_one] at g
  exact (Nat.pow_le_pow_right h (Nat.le_succ d)).trans_lt
    ((Nat.lt_pow_succ_log_self (by decide : 1<2) _).trans_le
      (Nat.pow_le_pow_right (by decide) g))

#print axioms join
#print axioms cover
#print axioms nonempty
#print axioms double
#print axioms exponential
end
end SigmaHeavy
