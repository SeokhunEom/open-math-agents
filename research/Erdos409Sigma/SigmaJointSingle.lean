import SigmaWideEvaluate

/-! One relative derivative of an integral function has small denominator. -/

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

def rel (P : Partial l) (r : ℕ → ℕ) (x : U u) := variableAt u r * P x

lemma rel_bound (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (t : x ∈ regular l) (p : 0 ≤ δ) (k : η < δ) :
    ∀ᶠ i in u,log ((rel P r x).rep i).den ≤ δ*rate N i := by
  by_cases h : rel P r x=0
  · filter_upwards [mk_eq_zero.mp (show liftQ u (rel P r x).rep=0 by rwa [mk_rep]),
      (rate_top l).eventually (eventually_gt_atTop 0)] with i v w
    rw [v,Rat.den_zero,Nat.cast_one,Real.log_one]
    exact mul_nonneg p w.le
  have v : rel P r x=jac P Q (variableAt u r) x (variableAt u q) := by
    rw [jac,show Q (variableAt u q)=1 from f.basis.2.2.2,
      show P (variableAt u q)=0 from f.basis.2.1,mul_one,mul_zero,sub_zero,rel]
  have d := (components f.step f.many f.free f.basis (mem_acl.mp g)
    (mem_acl.mp (source_mem l a q false)) t (nat_mem l q) v h).1
  filter_upwards [e,d (δ-η) (sub_pos.mpr k)] with i m n
  linarith only [m,n]

#print axioms rel_bound
end
end SigmaJoint
