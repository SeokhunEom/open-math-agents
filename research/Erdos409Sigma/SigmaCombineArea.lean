import SigmaCombineBudget

/-! For a fixed area we have the denominator budget, including the zero case. -/

namespace SigmaCombine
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
open SigmaJoint (joint row joint_pos)
variable {B C : ℕ → ℕ} {f : ℕ → ℕ → ℕ}

def ok (l : Tendsto N u atTop) (a q : ℕ → ℕ) (x : U u) :=
  x∈belongs l a q ∧ x∈regular l

lemma ok.slope (g : ok l a q x) (h : ok l a q y) (j : ℕ) :
    ok l a q (x+(j:U u)*y) :=
  ⟨add_mem g.1 (mul_mem (_root_.natCast_mem _ j) h.1),
    add_mem g.2 (mul_mem (_root_.natCast_mem _ j) h.2)⟩

lemma budget (f : Window a q r b P Q) (e : margin u N η a q r)
    (p : 0 ≤ η) (g : ok l a q x) (h : ok l a q y) :
    Budget u N η (fun i => ((jac P Q (variableAt u r) x y).rep i).den) := by
  let w := jac P Q (variableAt u r) x y
  intro δ k
  by_cases n : w=0
  · filter_upwards [mk_eq_zero.mp (show liftQ u w.rep=0 by rwa [mk_rep]),
      (rate_top l).eventually (eventually_gt_atTop 0)] with i v t
    change log (w.rep i).den ≤ _
    rw [v,Rat.den_zero,Nat.cast_one,Real.log_one]
    exact mul_nonneg (p.trans k.le) t.le
  have d := (components f.step f.many f.free f.basis (mem_acl.mp g.1)
    (mem_acl.mp h.1) g.2 h.2 rfl n).1
  filter_upwards [e,d (δ-η) (sub_pos.mpr k)] with i m t
  change log (w.rep i).den ≤ _
  linarith only [m,t]

#print axioms budget
end
end SigmaCombine
