import SigmaBorderNext
import SigmaBorderZero

/-! A second transition on the same algebraic surface precludes zero transverse residue. -/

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

structure Extension {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r b z c : ℕ → ℕ) (P Q : Partial l) : Prop extends Window a q r b P Q where
  later : ∀ᶠ i in u,Step (N i) (r i) (b i) (z i) (c i)
  mod3 : ∀ᶠ i in u,z i%3=2
  after : variableAt u z∈belongs l a q

theorem Extension.transverse (v : Extension a q r b z c P Q) :
    rel P r (variableAt u r)/variableAt u r ∉ place u r := by
  intro s
  have g := v.future v.later (v.vanish s)
  have d : ok l a q (variableAt u c) :=
    ⟨SigmaSharp.out_mem v.later v.output v.next v.after,nat_mem l _⟩
  have j : ok l a q (variableAt u z) := ⟨v.after,nat_mem l _⟩
  have p := v.later.mono fun _ h => h.dst.qp
  have t := v.later.mono fun _ h => h.dst.lq.le
  apply no_inverse p
  refine factor_unit g (mul_ne_zero (phi_nz u q) (phi_nz u r)) (enter l p t ?_) ?_
  · exact add_mem (mul_mem j.2 (v.reg s d))
      (mul_mem (mul_mem (by simp : (2:U u)∈regular l) d.2) (v.reg s j))
  rw [mul_inv_rev]
  exact mul_mem (phi_coprime p v.mod3 r) (phi_coprime p v.mod3 q)

lemma Extension.test (v : Extension a q r b z c P Q) :
    tangent r P Q (variableAt u q)/variableAt u r ∉ place u r := by
  rw [SigmaPlace.tangent_apply,←v.rel_jac]
  exact v.transverse

#print axioms Extension.transverse
#print axioms Extension.test
end
end SigmaBorder
