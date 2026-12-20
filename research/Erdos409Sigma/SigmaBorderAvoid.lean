import SigmaBorderDiscrepancy
import SigmaBorderDivision

/-! A changed scale cannot yield another square factor divisible by the outgoing prime. -/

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

theorem Extension.avoid (v : Extension a q r b z c P Q) (f : Fork l a q x y t) :
    y⁻¹∈place u r := by
  by_contra h
  have w := base_reg f.small
  have g := (qb l a q).2
  have i := invert l v.prime v.big_r (sub_mem f.small (one_mem _)) (sub_ne_zero.mpr f.diff)
  have k : invertible u r (variableAt u q) :=
    ⟨prime_nz (v.step.mono fun _ b => b.src.qp),nat_place ..,v.distinct⟩
  have j : twist t (variableAt u q)∈regular l := by
    unfold twist cubic SigmaCorrespondence.phi
    repeat' first | assumption | apply add_mem | apply mul_mem | apply pow_mem | apply one_mem
  have o := peel_twice l v.prime v.big_r j (v.discrepancy f h) (i.mul k).2.2 (i.mul k).1
  by_cases d : t+1=0
  · have m : twist t (variableAt u q)=1 := by
      rw [show t= -1 from eq_neg_of_add_eq_zero_left d]
      unfold twist cubic SigmaCorrespondence.phi
      ring
    apply no_inverse v.prime
    rw [m] at o
    convert mul_mem (enter l v.prime v.big_r o) (nat_place u r r) using 1
    field_simp [prime_nz v.prime]
  have s := add_mem f.small (one_mem _)
  have p : phi t∈Base l := add_mem (add_mem (pow_mem f.small _) f.small) (one_mem _)
  exact v.simple (mul_mem (pow_mem f.small _) s) (mul_mem f.small (pow_mem s _))
    (mul_mem s p) p (no_disc f.nz d) o

#print axioms Extension.avoid
end
end SigmaBorder
