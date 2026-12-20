import SigmaJointSingle

/-! Apply the arithmetic Jacobian inequality to each fixed linear combination. -/

namespace SigmaJoint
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

lemma slopes (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (h : y ∈ belongs l a q)
    (t : x ∈ regular l) (v : y ∈ regular l) (p : 0 ≤ δ) (k : η < δ) (j : ℕ) :
    ∀ᶠ i in u,log ((rel P r x).rep i+(j:ℚ)*(rel P r y).rep i).den ≤ δ*rate N i := by
  have b := rel_bound f e (add_mem g (mul_mem (_root_.natCast_mem _ j) h))
    (add_mem t (mul_mem (_root_.natCast_mem _ j) v)) p k
  have s : rel P r (x+j*y)=rel P r x+j*rel P r y := by
    simp only [rel,map_add,Derivation.leibniz,Derivation.map_natCast,smul_eq_mul,mul_zero,add_zero]
    ring
  have a := mk_rep (rel P r (x+j*y))
  conv_rhs at a => rw [s,←mk_rep (rel P r x),←mk_rep (rel P r y),
    ←map_natCast (liftQ u),←map_mul,←map_add]
  filter_upwards [b,mk_eq_mk.mp a] with i n w
  rw [w,Pi.add_apply,Pi.mul_apply,Pi.natCast_apply] at n
  exact n

#print axioms slopes
end
end SigmaJoint
