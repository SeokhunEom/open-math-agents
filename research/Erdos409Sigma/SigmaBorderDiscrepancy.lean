import SigmaBorderInitial
import SigmaBorderSextic
import SigmaBorderConstants

/-! Normalize an alternative pair of regular outputs at a small rescaling of the input. -/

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

structure Fork {u : Ultrafilter ℕ} {N : ℕ → ℕ} (l : Tendsto N u atTop)
    (a q : ℕ → ℕ) (x y t : U u) : Prop where
  small : t∈Base l
  nz : t≠0
  diff : t≠1
  eq : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q) x y
  first : ok l a q x
  second : ok l a q y
  high : High u N 1 y

lemma Fork.scale (f : Fork l a q x y t) : t∈constants l := SigmaTables.initial l f.small

lemma phi_reg (h : t∈regular l) : phi t∈regular l :=
  add_mem (add_mem (pow_mem h _) h) (one_mem _)

lemma Window.discrepancy (v : Window a q r b P Q) (f : Fork l a q x y t)
    (h : y⁻¹∉place u r) :
    twist t (variableAt u q)*((t-1)*variableAt u q)/variableAt u r^2∈regular l := by
  have n := prime_nz v.prime
  have j : SigmaCorrespondence.Step (variableAt u a/t^2) (t*variableAt u q)
      x (y/variableAt u r*variableAt u r) := by
    rw [div_mul_cancel₀ _ n];exact f.eq
  rw [←term_twist,sq (variableAt u r),←div_div,SigmaCorrespondence.residual
    (SigmaBracketBound.step v.step) j f.nz n,mul_div_cancel_left₀ _ n]
  have w := base_reg f.small
  have e := (qb l a q).2
  exact sub_mem (mul_mem (mul_mem (mul_mem (pow_mem w _) f.first.2)
    (pow_mem (fall_reg v.prime h f.second.2) _)) (phi_reg e))
      (mul_mem v.bq.2 (phi_reg (mul_mem w e)))

#print axioms Fork.scale
#print axioms phi_reg
#print axioms Window.discrepancy
end
end SigmaBorder
