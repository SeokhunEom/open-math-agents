import SigmaJointCommon

/-! Split the numerator of a table divisor into a genuine divisor and a listed factor. -/

namespace SigmaAlternate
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

lemma integer {X Y : ℚ} {d : ℕ} (v : X*Y=(d:ℚ)) :
    Y.num.natAbs ∣ d*(X.den*Y.den) := by
  have h : (X.num:ℚ)*Y.num=(d:ℚ)*(X.den*Y.den) := by
    rw [←Rat.den_mul_eq_num,←Rat.den_mul_eq_num,←v]
    ring
  have e : X.num*Y.num=(d:ℤ)*(X.den*Y.den) := by exact_mod_cast h
  have k := congrArg Int.natAbs e
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at k
  exact k ▸ dvd_mul_left _ _

lemma split (h : x∈ringAt l) (k : y∈ringAt l) (e : x*y=variableAt u Y₀) :
    ∃ M T : ℕ → ℕ, listed u N T ∧ (∀ᶠ i in u,M i ∣ Y₀ i) ∧
      variableAt u T*variableAt u M=variableAt u (fun i => (y.rep i).num.natAbs) := by
  have s := e
  rw [←mk_rep x,←mk_rep y,←map_mul,variableAt] at s
  have a := mk_eq_mk.mp s
  have b : ∀ i,∃ m t : ℕ,x.rep i*y.rep i=(Y₀ i:ℚ) →
      m ∣ Y₀ i ∧ t ∣ (x.rep i).den*(y.rep i).den ∧ m*t=(y.rep i).num.natAbs := by
    intro i
    by_cases j : x.rep i*y.rep i=(Y₀ i:ℚ)
    · obtain ⟨m,t,v⟩ := Nat.dvd_mul.mp (integer j)
      exact ⟨m,t,fun _ => v⟩
    exact ⟨1,1,fun z => (j z).elim⟩
  choose M T z using b
  refine ⟨M,T,(SigmaTables.listed.mul h k).dvd ?_ (.of_forall fun i =>
    Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)),?_,?_⟩
  · exact a.mono fun i v => (z i v).2.1
  · exact a.mono fun i v => (z i v).1
  unfold variableAt
  rw [←map_mul]
  exact mk_eq_mk.mpr (a.mono fun i v => by rw [Pi.mul_apply,←Nat.cast_mul,mul_comm,(z i v).2.2])

#print axioms integer
#print axioms split
end
end SigmaAlternate
