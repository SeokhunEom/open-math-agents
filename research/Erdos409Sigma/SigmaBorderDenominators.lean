import SigmaBorderWindow

/-! The common denominator bound at fourth-power height retains the slack in the two square bases. -/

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

lemma Window.den (v : Window a q r b P Q)
    (s : ok l a q x) (t : ok l a q y) :
    Tiny u (rate N) (fun i => log (debt (jac P Q (variableAt u r) x y) i)
      + rate q i + rate r i - 3*rate N i) ∨ jac P Q (variableAt u r) x y=0 := by
  apply or_iff_not_imp_right.mpr
  intro z
  have e := (components v.step v.many v.free v.basis (mem_acl.mp s.1)
    (mem_acl.mp t.1) s.2 t.2 rfl z).1
  apply (e.add v.cap).mono
  filter_upwards [v.lower] with i h
  unfold debt
  linarith only [h.2.2]

lemma Window.budget (v : Window a q r b P Q)
    (s : ok l a q x) (t : ok l a q y) :
    Budget u N 1 (debt (jac P Q (variableAt u r) x y)) := by
  intro δ k
  rcases v.den s t with e|n
  · filter_upwards [e _ (sub_pos.mpr k),v.lower] with i m g
    linarith only [m,g.1,g.2.1]
  rw [n]
  filter_upwards [mk_eq_zero.mp (show liftQ u (0:U u).rep=0 by rw [mk_rep])] with i j
  rw [debt,j,Rat.den_zero,Nat.cast_one,Real.log_one]
  exact mul_nonneg (zero_le_one.trans k.le) (Real.log_natCast_nonneg _)

#print axioms Window.den
#print axioms Window.budget
end
end SigmaBorder
