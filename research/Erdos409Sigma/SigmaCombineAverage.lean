import SigmaAlternateException

/-! The averaging inequality works for a simultaneous recovery from two different slopes. -/

namespace SigmaCombine
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaJoint (joint row joint_pos)
variable {B C : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

lemma average {d : ℕ} (p₀ : 0 < d) (m : ℕ) (g : ℕ → ℕ) (n : ∀ i,0 < g i)
    (u₀ : ∀ i j,i < m+1 → j < m+1 → i < j → d ∣ (j-i)*Nat.lcm (g i) (g j))
    (C : ℝ) (h : ∀ i ∈ range (m+1), log (g i) ≤ C) :
    (m:ℝ)*log d ≤ (m:ℝ)*log (Nat.factorial m)+(m+1:ℝ)*C := by
  have k : d^m ∣ (Nat.factorial m)^m * ∏ i ∈ range (m+1), g i := by
    apply SigmaJoint.product m g p₀.ne' (Nat.factorial_pos _).ne' (fun i => (n i).ne')
    intro i j a b c
    rcases c.lt_or_gt with s|s
    · exact (u₀ _ _ a b s).trans
        (mul_dvd_mul_right (Nat.dvd_factorial (Nat.sub_pos_of_lt s) (by omega)) _)
    rw [Nat.lcm_comm]
    exact (u₀ _ _ b a s).trans
      (mul_dvd_mul_right (Nat.dvd_factorial (Nat.sub_pos_of_lt s) (by omega)) _)
  have p := mul_pos (pow_pos (Nat.factorial_pos m) m)
    (prod_pos (s:=range (m+1)) (fun i _ => n i))
  have t := Real.log_le_log (show 0 < ((d^m:ℕ):ℝ) by
    exact_mod_cast pow_pos p₀ m) (show ((d^m:ℕ):ℝ) ≤ _ by
      exact Nat.cast_le.mpr (Nat.le_of_dvd p k))
  push_cast at t
  rw [Real.log_mul (by positivity)
      (prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (n i).ne'),
    Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (n i).ne'),Real.log_pow,Real.log_pow] at t
  have b := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b
  exact t.trans (add_le_add_right b _)

#print axioms average
end
end SigmaCombine
