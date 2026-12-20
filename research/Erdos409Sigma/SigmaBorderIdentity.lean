import SigmaBorderLinearBounds
import SigmaBorderClear

/-! A loss of transversality forces a pole in the cofactor column. -/

namespace SigmaBorder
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
open SigmaPlace (place mem_place prime_nz clear_mk)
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
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}

variable (v : Window a q r b P Q)
include v

lemma Window.identity :
    variableAt u r * rel P r (variableAt u b)
    + 2 * variableAt u b * rel P r (variableAt u r) =
      phi (variableAt u q) := by
  have ha : P (variableAt u a)=1 := v.basis.1
  have hq : P (variableAt u q)=0 := v.basis.2.1
  have w := congrArg P (SigmaBracketBound.step v.step)
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero,ha,hq,
    add_zero,zero_add,mul_zero,mul_one] at w
  unfold rel SigmaCorrespondence.phi
  linear_combination w

lemma Window.obstruction (s : rel P r (variableAt u r)/variableAt u r ∈ place u r) :
    jac P Q (variableAt u r) (variableAt u b) (variableAt u q) ∉place u r := by
  rw [←v.rel_jac]
  intro j
  have h : (variableAt u (SigmaThreeMin.phi ∘ q))⁻¹∈place u r :=
    SigmaPlace.nat_inverse (v.step.mono fun _ t => t.unit_b.2.symm)
      (.of_forall fun _ => by simp [SigmaThreeMin.phi])
  apply no_inverse v.prime
  have n := prime_nz v.prime
  have hn : variableAt u (SigmaThreeMin.phi ∘ q) ≠ 0 :=
    mk_ne_zero.mpr (.of_forall fun _ => Nat.cast_ne_zero.mpr (by simp [SigmaThreeMin.phi]))
  have id : variableAt u (SigmaThreeMin.phi ∘ q) = phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  convert mul_mem (add_mem j (mul_mem (mul_mem (show (2:U u)∈place u r by
    simp) (SigmaPlace.nat_place _ _ b)) s)) h using 1
  rw [←div_eq_mul_inv,eq_div_iff hn,id,←v.identity]
  field_simp

lemma Window.reg (s : rel P r (variableAt u r)/variableAt u r ∈ place u r)
    (t : ok l a q x) : variableAt u r * rel P r x ∈ regular l := by
  rw [v.rel_jac]
  exact v.pays v.bq (qb l a q) (v.obstruction s) t (qb l a q)

#print axioms Window.identity
#print axioms Window.obstruction
#print axioms Window.reg
end
end SigmaBorder
