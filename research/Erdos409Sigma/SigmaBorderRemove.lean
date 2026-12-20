import SigmaBorderDiscrepancy
import SigmaBorderDivision

/-! Remove all powers of the prime that is a unit on the alternate branch. -/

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
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}

lemma remove (v : Window a q r b P Q) (d : D∈regular l) (k : D*variableAt u r/y∈regular l)
    (p : y⁻¹∈place u r) : D/y∈regular l := by
  have n := prime_nz v.prime
  have m := mul_mem (enter l v.prime v.big_r d) p
  rw [←div_eq_mul_inv] at m
  rw [←div_mul_eq_mul_div] at k
  have s := divide_reg v.prime k (by rwa [mul_div_cancel_right₀ _ n])
  rwa [mul_div_cancel_right₀ _ n] at s

lemma payoff (v : Window a q r b P Q) (f : Fork l a q x y t) (p : y⁻¹∈place u r)
    (k : D∈regular l) (i : y*(D*rel P r x)∈regular l) (j : D*rel P r y∈regular l) :
    D/y∈regular l := by
  apply remove v k _ p
  rw [←division v f.scale f.nz f.eq D,mul_div_cancel_right₀ _ (f.high.nz l zero_lt_one)]
  exact sub_mem (mul_mem (add_mem (nat_mem l a) (pow_mem (base_reg f.small) _))
    (add_mem i (mul_mem (mul_mem (by simp) f.first.2) j)))
      (mul_mem (mul_mem (mul_mem k v.rq.2) f.first.2) f.second.2)

#print axioms remove
#print axioms payoff
end
end SigmaBorder
