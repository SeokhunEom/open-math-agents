import SigmaJointCombination
import SigmaJointLimit

/-! A simultaneous denominator for two derivatives costs only one margin. -/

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

lemma bound (f : Window a q r b P Q) (e : margin u N η a q r)
    (g : x ∈ belongs l a q) (h : y ∈ belongs l a q)
    (t : x ∈ regular l) (v : y ∈ regular l) (p : 0 ≤ η) (k : η < δ) :
    ∀ᶠ i in u,log (joint ((rel P r x).rep i) ((rel P r y).rep i)) ≤ δ*rate N i := by
  obtain ⟨c,s,w⟩ := exists_between k
  exact limit l (p.trans s.le) w (slopes f e g h t v (p.trans s.le) s)

lemma clear (l : Tendsto N u atTop) {D : ℕ → ℕ}
    (h : ∀ᶠ i in u,(x.rep i).den ∣ D i) :
    variableAt u D*x∈regular l := by
  let z i := ((D i/(x.rep i).den:ℕ):ℤ)*(x.rep i).num
  have g : variableAt u D*x=liftQ u (fun i => (z i:ℚ)) := by
    rw [←mk_rep x,variableAt,←map_mul]
    apply mk_eq_mk.mpr
    filter_upwards [h] with i b
    rw [Pi.mul_apply]
    unfold z
    rw [Int.cast_mul,Int.cast_natCast,←Rat.den_mul_eq_num,←mul_assoc,
      ←Nat.cast_mul,Nat.div_mul_cancel b]
  rw [g]
  exact int_mem l _

#print axioms bound
#print axioms clear
end
end SigmaJoint
