import SigmaRelativeAreaReduction

/-! Multiplying by one divisor of a common denominator reduces the remaining denominator. -/

namespace SigmaFractional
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
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaAlternate (integer SmallInt)
variable {a₀ b₀ : ℚ} {Y₁ : ℕ → ℕ}

lemma clear {m d : ℕ} {v : ℚ} (n : 0 < d) (h : m ∣ d) (g : v.den ∣ d) :
    m*((m:ℚ)*v).den ≤ d := by
  obtain ⟨b,rfl⟩ := h
  have e : (b:ℚ)*((m:ℚ)*v) = (((m*b/v.den:ℕ):ℚ))*v.num := by
    conv_rhs => rw [←Rat.den_mul_eq_num,←mul_assoc,←Nat.cast_mul,Nat.div_mul_cancel g,Nat.cast_mul]
    ring
  have p : b≠0 := right_ne_zero_of_mul n.ne'
  have s : ((m:ℚ)*v).den ∣ b := by
    have z : (m:ℚ)*v=(b:ℚ)⁻¹*(((m*b/v.den:ℕ):ℚ)*v.num) := by
      rw [←e,inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p)]
    rw [z]
    apply (Rat.mul_den_dvd ..).trans
    rw [Rat.inv_natCast_den_of_pos (Nat.pos_of_ne_zero p)]
    have a := Rat.mul_den_dvd ((m*b/v.den:ℕ):ℚ) (v.num:ℚ)
    simp only [Rat.den_natCast,Rat.den_intCast,one_mul] at a
    rw [Nat.eq_one_of_dvd_one a,mul_one]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero p) s)

#print axioms clear
end
end SigmaFractional
