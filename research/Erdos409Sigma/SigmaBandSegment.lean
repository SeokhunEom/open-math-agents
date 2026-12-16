import SigmaBandIncoming

/-! Scale factors and the two consecutive numerator identities without the former size restrictions. -/

namespace SigmaBand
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

structure Segment {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b z c : ℕ → ℕ) (P Q : Partial l) : Prop extends Window a q r b P Q where
  step' : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)
  next' : variableAt u z ∈ belongs l a q

variable (e : Segment a q r b z c P Q)
include e

lemma Segment.b_mem : variableAt u b ∈ belongs l a q := e.toWindow.output

lemma Segment.c_mem : variableAt u c ∈ belongs l a q :=
  SigmaSharp.out_mem e.step' e.b_mem e.next e.next'

lemma Segment.multiply : variableAt u z * factor P Q r b z = area P Q r b r := by
  have n : variableAt u z≠0 := mk_ne_zero.mpr
    (e.step'.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  exact mul_div_cancel₀ _ n

lemma Segment.factor_mem : factor P Q r b z ∈ belongs l a q := by
  apply div_mem _ e.next'
  have k := SigmaSharp.coord_mem e.basis e.next e.b_mem e.next
  rw [SigmaJacobianPlane.eval_coord] at k
  exact k

lemma Segment.change :
    variableAt u (SigmaThreeMin.phi ∘ r) * factor P Q r b z =
      variableAt u z * area P Q r c r + (2*variableAt u c)*area P Q r z r := by
  have n : variableAt u z≠0 := mk_ne_zero.mpr
    (e.step'.mono fun _ t => Nat.cast_ne_zero.mpr t.dst.qp.pos.ne')
  apply mul_left_cancel₀ n
  rw [mul_left_comm,e.multiply,SigmaTwoPartials.phi_lift]
  have p := congrArg P (SigmaBracketBound.step e.step')
  have q' := congrArg Q (SigmaBracketBound.step e.step')
  simp only [pow_two,map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at p q'
  unfold area jac
  linear_combination (variableAt u r)*(P (variableAt u r))*q' -
    (variableAt u r)*(Q (variableAt u r))*p

lemma Segment.represent :
    ∀ᶠ i in u,(z i:ℚ)*(factor P Q r b z).rep i=(area P Q r b r).rep i ∧
      ((SigmaThreeMin.phi (r i)):ℚ)*(factor P Q r b z).rep i =
        (z i:ℚ)*(area P Q r c r).rep i+(((2*c i:ℕ):ℚ))*(area P Q r z r).rep i := by
  have p := e.multiply
  have g := e.change
  rw [←mk_rep (factor P Q r b z),←mk_rep (area P Q r b r)] at p
  rw [←mk_rep (factor P Q r b z),←mk_rep (area P Q r c r),←mk_rep (area P Q r z r)] at g
  unfold variableAt at p g
  simp only [←map_ofNat (liftQ u),←map_mul,←map_add] at p g
  filter_upwards [mk_eq_mk.mp p,mk_eq_mk.mp g] with i pi gi
  push_cast
  exact ⟨pi,gi⟩

#print axioms Segment.multiply
#print axioms Segment.factor_mem
#print axioms Segment.change
#print axioms Segment.represent
end
end SigmaBand
