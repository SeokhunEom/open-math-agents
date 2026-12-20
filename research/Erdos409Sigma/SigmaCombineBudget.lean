import SigmaCombineAverage

/-! Pass from separate fixed slopes to the limiting simultaneous denominator bound. -/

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

def Budget (u : Ultrafilter ℕ) (N : ℕ → ℕ) (η : ℝ) (B : ℕ → ℕ) :=
  ∀ δ : ℝ,η < δ → ∀ᶠ i in u,log (B i) ≤ δ*rate N i

lemma join (l : Tendsto N u atTop) (p : 0 ≤ η) (d : ∀ i,0 < B i)
    (s : ∀ i j,0 < f i j) (g : ∀ j,Budget u N η (f j))
    (v : ∀ i j : ℕ,i < j → ∀ᶠ t in u,B t ∣ (j-i)*Nat.lcm (f i t) (f j t)) :
    Budget u N η B := by
  intro δ a
  obtain ⟨β,t,h⟩ := exists_between a
  have b := p.trans t.le
  obtain ⟨m,w⟩ := exists_nat_gt ((β+1)/(δ-β))
  have r := (div_lt_iff₀ (sub_pos.mpr h)).mp w
  have n : 0 < (m:ℝ) := lt_trans (by positivity) w
  have z : ∀ᶠ i in u,∀ j ∈ range (m+1),log (f j i) ≤ β*rate N i := by
    rw [eventually_all_finset]
    exact fun j _ => g j β t
  have k : ∀ᶠ t in u,∀ i ∈ range (m+1),∀ j ∈ range (m+1),
      i < j → B t ∣ (j-i)*Nat.lcm (f i t) (f j t) := by
    rw [eventually_all_finset]
    intro i _
    rw [eventually_all_finset]
    intro j _
    by_cases e : i < j
    · exact (v i j e).mono fun _ u _ => u
    exact .of_forall fun _ h => (e h).elim
  filter_upwards [z,k,(rate_top l).eventually (eventually_gt_atTop 0),
    (rate_top l).eventually (eventually_ge_atTop ((m:ℝ)*log (Nat.factorial m)))] with i t₀ c q e
  have y := average (d i) m (fun j => f j i) (fun j => s j i)
    (fun x y h g => c x (mem_range.mpr h) y (mem_range.mpr g)) _ t₀
  apply le_of_mul_le_mul_left _ n
  linarith only [y,e,mul_lt_mul_of_pos_right r q]

#print axioms join
end
end SigmaCombine
