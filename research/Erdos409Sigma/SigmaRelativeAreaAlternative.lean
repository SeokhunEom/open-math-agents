import SigmaFractionalSplit
import SigmaRelativeAreaBudget

/-! Scale the arithmetic divisibility by any relative area, using the change of coordinates. -/

namespace SigmaRelativeArea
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
open SigmaCombine (ok)
open SigmaBand (den_small)
variable {L : IntermediateField (constants l) (U u)}
variable (f g h : Patch L η)

structure Other (f : Patch L η) (x y t : U u) : Prop where
  xL : x∈L
  yL : y∈L
  xT : x∈ringAt l
  yT : y∈ringAt l
  scale : t∈constants l
  nz : t≠0
  diff : t≠1
  var : y∉constants l
  eq : SigmaCorrespondence.Step (variableAt u f.a/t^2) (t*variableAt u f.q) x y

variable {f}

lemma Other.divisor (e : Other f x y t)
    (d : D*g.ratio f∈ringAt l) (a : D*g.J x (variableAt u f.q)∈ringAt l)
    (b : D*g.J y (variableAt u f.q)∈ringAt l) :
    D*g.ratio f/y∈ringAt l := by
  have n : y ≠ 0 := fun w => e.var (w.symm ▸ zero_mem _)
  have v := SigmaAlternate.avoid f.window e.scale e.nz e.diff e.eq e.xT e.yT
  rw [f.expand g e.xL f.base,f.rel_eq,←mul_assoc] at a
  rw [f.expand g e.yL f.base,f.rel_eq,←mul_assoc] at b
  exact SigmaAlternate.remove f.window d
    (SigmaAlternate.divide f.window e.scale e.nz n e.eq e.xT e.yT d a b) v

#print axioms Other.divisor
end
end SigmaRelativeArea
