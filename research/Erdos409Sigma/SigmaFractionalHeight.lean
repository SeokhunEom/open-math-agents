import SigmaRelativeAreaNormalize
import SigmaRelativeAreaSecond

/-! A fraction with specified numerator and denominator shares the Jacobian cost with an integer. -/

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

lemma price_data {m t w : ℕ} {C : ℝ} (p : 0<C) (h : 2*δ < 1)
    (g : 0 < m) (k : 0 < t) (q : 0 < w)
    (v : log (m*w:ℕ) ≤ δ*C) (e : log (t:ℝ) ≤ δ*C) :
    let x := (m:ℚ)
    let y := (t:ℚ)/w
    den x ≤ C ∧ den y ≤ C ∧
      2*(den x+den y)+log (x:ℝ)+log (y:ℝ) ≤ 2*δ*C := by
  intro x y
  have r : den x ≤ 0 := den_nat _
  have l : den y ≤ log w := by
    rw [den_eq,SigmaDenominators.cost]
    have a := SigmaJoint.quotient w q (t:ℚ)
    rw [Rat.den_natCast,mul_one] at a
    exact log_le_nat (Rat.den_pos _) (Nat.le_of_dvd q a)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at v
  have z : (y:ℝ)=(t:ℝ)/w := by unfold y;push_cast;rfl
  have j : (x:ℝ)=(m:ℝ) := by unfold x;push_cast;rfl
  rw [j,z,Real.log_div (by positivity) (by positivity)]
  have b : 0 ≤ log m := Real.log_nonneg (by exact_mod_cast g)
  refine ⟨r.trans p.le,?_,?_⟩
  · linarith only [l,v,p,b,mul_lt_mul_of_pos_right h p]
  linarith only [v,e,r,l]

lemma price_zero {a q r : ℕ} {x y z : ℚ} {C : ℝ} (p : 0 < C) (d : 2*δ<1)
    (b : 2*(den x+den y)+log (x:ℝ)+log (y:ℝ) ≤ 2*δ*C)
    (k : price a q r x y z+C ≤ (1-2*δ)/2*C) (n : z≠0) : False := by
  have w := le_max_right (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  unfold SigmaSharp.price at k
  linarith only [b,k,num_nonneg n,w,mul_pos (sub_pos.mpr d) p]

#print axioms price_data
#print axioms price_zero
end
end SigmaFractional
