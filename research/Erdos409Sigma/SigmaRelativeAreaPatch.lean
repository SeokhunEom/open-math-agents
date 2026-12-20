import SigmaCombineJoint

/-! Compare two prime windows with the same algebraic closure over the table constants. -/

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

structure Patch {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (L : IntermediateField (constants l) (U u)) (η : ℝ) where
  a : ℕ → ℕ
  q : ℕ → ℕ
  r : ℕ → ℕ
  b : ℕ → ℕ
  P : Partial l
  Q : Partial l
  window : Window a q r b P Q
  cost : margin u N η a q r
  cell : belongs l a q=L

variable (f g h : Patch L η)

abbrev Patch.J (x y : U u) := jac f.P f.Q (variableAt u f.r) x y
def Patch.ratio := f.J (variableAt u g.a) (variableAt u g.q)/variableAt u g.r

lemma Patch.nz : variableAt u f.r ≠ 0 := prime_nz f.window.prime
lemma Patch.mem : x∈belongs l f.a f.q ↔ x∈L := by rw [f.cell]
lemma Patch.source : variableAt u f.a∈L := f.mem.mp (source_mem l f.a f.q true)
lemma Patch.base : variableAt u f.q∈L := f.mem.mp (source_mem l f.a f.q false)
lemma Patch.next : variableAt u f.r∈L := f.mem.mp f.window.next
lemma Patch.target : variableAt u f.b∈L := f.mem.mp f.window.output

lemma Patch.multiply : variableAt u g.r * f.ratio g =
    f.J (variableAt u g.a) (variableAt u g.q) := mul_div_cancel₀ _ g.nz

lemma Patch.own : f.J (variableAt u f.a) (variableAt u f.q)=variableAt u f.r :=
  f.window.basis.norm _

lemma Patch.one : f.ratio f=1 := by rw [ratio,f.own,div_self f.nz]

#print axioms Patch.multiply
#print axioms Patch.own
#print axioms Patch.one
end
end SigmaRelativeArea
