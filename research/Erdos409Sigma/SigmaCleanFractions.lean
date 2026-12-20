import SigmaCleanElementary

/-! A local unit removes the incoming prime and a common multiple clears a denominator. -/

namespace SigmaClean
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
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}

lemma inverse (h : x⁻¹∈place u r) :
    ∀ᶠ i in u,(r i).Coprime ((x.rep i)⁻¹).den := by
  have v : x⁻¹∈place u r ↔ ∀ᶠ i in u,(r i).Coprime ((x.rep i)⁻¹).den := by
    rw [←mk_rep x,←mk_inv,mk_rep]
    exact clear_mk _ _
  exact v.mp h

lemma scale (z : t∈place u q) (h : Fit u B K (t*variableAt u q)) (p : ∀ᶠ i in u,0 < q i) :
    ∀ᶠ i in u,(t.rep i).den ≤ K i := by
  have e := mk_rep (t*variableAt u q)
  conv_rhs at e => rw [←mk_rep t,variableAt,←map_mul]
  filter_upwards [mem_place.mp z,h,p,mk_eq_mk.mp e] with i a b c d
  apply remove a c
  rw [Pi.mul_apply] at d
  exact d ▸ b.1

lemma integral (h : ∀ i,(x.rep i).den ∣ M i) :
    ∀ᶠ i in u,((variableAt u M*x).rep i).den=1 := by
  have e := mk_rep (variableAt u M*x)
  conv_rhs at e => rw [←mk_rep x,variableAt,←map_mul]
  filter_upwards [mk_eq_mk.mp e] with i a
  obtain ⟨z,r⟩ := h i
  rw [a,Pi.mul_apply,r,Nat.cast_mul,mul_comm (↑(x.rep i).den : ℚ),mul_assoc,
    Rat.den_mul_eq_num,←Int.cast_natCast,←Int.cast_mul,Rat.den_intCast]

#print axioms inverse
#print axioms scale
#print axioms integral
end
end SigmaClean
