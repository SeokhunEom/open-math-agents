import SigmaBorderClosure

/-! The differentiating direction which preserves regularity in the presence of a competing solution. -/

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

abbrev flow (P Q : Partial l) (q r : ℕ → ℕ) (y : U u) :=
  coord (-(y*variableAt u r)) P Q (variableAt u q)

lemma Window.motion (v : Window a q r b P Q) (y x : U u) :
    flow P Q q r y x = y*rel P r x := by
  rw [flow,eval_coord,show Q (variableAt u q)=1 from v.basis.2.2.2,
    show P (variableAt u q)=0 from v.basis.2.1,rel]
  ring

lemma Window.fixed (v : Window a q r b P Q) (h : t∈constants l) (y : U u) :
    flow P Q q r y t=0 := by
  rw [v.motion,rel,show P t=0 from P.map_algebraMap ⟨_,h⟩,mul_zero,mul_zero]

lemma Window.flat (v : Window a q r b P Q) (y : U u) :
    flow P Q q r y (variableAt u q)=0 := by
  rw [v.motion,rel,show P (variableAt u q)=0 from v.basis.2.1,mul_zero,mul_zero]

lemma Extension.good (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
    (e : ok l a q f) : ok l a q (flow P Q q r y f) := by
  refine ⟨SigmaSharp.coord_mem v.basis (neg_mem (mul_mem j.second.1 v.next))
    (qb l a q).1 e.1,?_⟩
  rw [v.motion,v.rel_jac]
  exact v.paid j e (qb l a q)

lemma Extension.iter (v : Extension a q r b z c P Q) (j : Fork l a q x y t)
    (e : ok l a q f) (n : ℕ) : ok l a q ((flow P Q q r y)^[n] f) := by
  induction n with
  | zero => exact e
  | succ n ih => rw [Function.iterate_succ_apply'];exact v.good j ih

#print axioms Window.motion
#print axioms Window.fixed
#print axioms Window.flat
#print axioms Extension.good
#print axioms Extension.iter
end
end SigmaBorder
