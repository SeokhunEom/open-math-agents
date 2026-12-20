import SigmaBorderResidue
import SigmaBorderModel

/-! At the quartic boundary, a second properly rescaled regular transition on this surface is impossible. -/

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
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}
open SigmaJacobianPlane (plane plane_act coord eval_coord)
open SigmaBracketBound (fieldAt)
open SigmaOrbit (piece)
variable {L₀ : Set (U u)}

set_option maxHeartbeats 800000 in
theorem Extension.exclusive (v : Extension a q r b z c P Q) (h : Function.Commute P Q)
    (i : Generic l k (pair u a q)) (j : Fork l a q x y t) : False := by
  obtain ⟨S,m⟩ := present v.toWindow j
  have := m.finite i (show (1:ℝ)≤2 by norm_num)
  have := m.finite i (le_refl (2:ℝ))
  have p := v.step.mono fun _ h => h.src.qp
  have s := v.step.mono fun _ h => h.src.lq.le
  have mem : ∀ d∈regular l,d∈place u q := fun _ e => enter l p s e
  refine SigmaForkFlow.Model.impossible h (m.realize v j h) (place u q) ?_
    (prime_plain p).2.2 (prime_factors l p s j.small j.nz).2.2
    rfl (v.d_ratio j) (v.d_residual j) (v.single j)
    (nat_place ..) (mem _ (v.good j v.bq).2) (mem _ (v.good j j.first).2)
    (fun n => mem _ (v.iter j j.first n).2) (fun n => mem _ (v.iter j j.second n).2)
  intro n _
  exact mem _ (base_reg (inv_mem (_root_.natCast_mem _ _)))

#print axioms Extension.exclusive
end
end SigmaBorder
