import SigmaThirdCyclo

/-! Three differentiations of a quadratic factor identity with a constant velocity. -/

namespace SigmaThird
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

open SigmaBorder (High Scale subpower Order phi_nz base_reg enter 
    no_phi high_nat scale_base frozen_div frozen_phi budget_height level)
variable {α β γ : ℝ} {f g h : U u} {R D₁ D₂ : Partial l} {n : ℕ}

section Jet
variable {K₀ F₀ : Type} [Field K₀] [Field F₀] [Algebra F₀ K₀]
variable {D : Derivation F₀ K₀ K₀} {r z c v : K₀}
lemma euler_second (e : z*D c+2*v*c=r) (f : D r=0) (g : D z=v) (h : D v=0) :
    z*D (D c)+3*v*D c=0 := by
  have m := congrArg D e
  have k : D 2=0 := by simpa using D.map_natCast 2
  simp only [map_add,Derivation.leibniz,smul_eq_mul,g,h,f,k] at m
  linear_combination m

lemma euler_third (e : z*D c+2*v*c=r) (f : D r=0) (g : D z=v) (h : D v=0) :
    z^2*D (D (D c))=12*v^2*D c := by
  have m := euler_second e f g h
  have j := congrArg D m
  have k : D 3=0 := by simpa using D.map_natCast 3
  simp only [map_add,Derivation.leibniz,smul_eq_mul,g,h,k,map_zero] at j
  linear_combination z*j-4*v*m
end Jet

#print axioms euler_second
#print axioms euler_third
end
end SigmaThird
