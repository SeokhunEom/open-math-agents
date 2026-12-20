import SigmaRelativeAreaPatch

/-! Relative Jacobians compose across arbitrary windows in the word. -/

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

lemma Patch.expand (i : x∈L) (j : y∈L) :
    g.J x y=g.ratio f*f.J x y := by
  rw [←f.mem] at i j
  rw [Patch.ratio]
  have n := f.nz
  unfold J jac
  field_simp
  rw [coordinates f.window.basis i g.P,coordinates f.window.basis j g.Q,
    coordinates f.window.basis i g.Q,coordinates f.window.basis j g.P]
  ring

lemma Patch.chain : f.ratio h=f.ratio g*g.ratio h := by
  apply mul_left_cancel₀ h.nz
  rw [f.multiply,mul_left_comm,g.multiply]
  exact g.expand f h.source h.base

lemma Patch.inverse : f.ratio g*g.ratio f=1 := by rw [←f.chain g f,f.one]

lemma Patch.nonzero : f.ratio g≠0 := left_ne_zero_of_mul (by rw [f.inverse];exact one_ne_zero :
    f.ratio g*g.ratio f≠0)

lemma Patch.member : f.ratio g∈L := by
  apply div_mem _ g.next
  have p := f.next
  have j := g.source
  have k := g.base
  rw [←f.mem] at p j k
  apply f.mem.mp
  have w := SigmaSharp.coord_mem f.window.basis p j k
  rw [SigmaJacobianPlane.eval_coord] at w
  exact w

#print axioms Patch.expand
#print axioms Patch.chain
#print axioms Patch.inverse
#print axioms Patch.nonzero
#print axioms Patch.member
end
end SigmaRelativeArea
