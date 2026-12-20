import SigmaBorderPresentation

/-! Two finite-dimensional spaces on a common finite presentation. -/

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

abbrev space (l : Tendsto N u atTop) (S : Set (U u)) (α : ℝ) :=
  Submodule.span (constants l) (piece l (level N α) S)

variable (v : Extension a q r b z c P Q) (j : Fork l a q x y t) (S : Chart l a q r b x y t L₀)
include S

lemma Chart.ok (i : f∈piece l (level N α) L₀) : ok l a q f :=
  ⟨mem_acl.mpr (SigmaTables.within S.subset i.1),i.2.1⟩

lemma Chart.finite (e : Generic l k (pair u a q)) (g : α≤2) :
    FiniteDimensional (constants l) (space l L₀ α) := by
  refine SigmaTables.finite_piece (m:=2) e S.fin S.subset (.of_forall fun i => ?_)
  change α*rate N i ≤ ((2:ℕ):ℝ)*rate N i
  exact mul_le_mul_of_nonneg_right (by simpa using g) (Real.log_natCast_nonneg _)

include v j
lemma Chart.closed (w : 1≤α) (i : f∈piece l (level N 1) L₀) (m : g∈piece l (level N α) L₀) :
    jac P Q (-(y*variableAt u r)) f g ∈ piece l (level N α) L₀ :=
  ⟨v.basis.member S.subset (neg_mem (mul_mem S.my S.mr)) i.1 m.1,
    v.keeps j (S.ok i) (S.ok m) (sized i.2) (sized m.2) w⟩

lemma Chart.act (h : Function.Commute P Q) :
    SigmaOrbit.Action (plane (-(y*variableAt u r)) h) (space l L₀ 1) (space l L₀ 2) := by
  refine ⟨SigmaJacobianPlane.span_stable _ ?_,Submodule.span_mono ?_,SigmaOrbit.mixed _ ?_⟩
  · intro f i g m
    rw [plane_act]
    exact Submodule.subset_span (S.closed v j le_rfl i m)
  · intro f i
    exact ⟨i.1,budget_height l (by norm_num) i.2.1 ((sized i.2).up (by norm_num))⟩
  intro f i g m
  rw [plane_act]
  exact Submodule.subset_span (S.closed v j (by norm_num) i m)

#print axioms Chart.ok
#print axioms Chart.finite
#print axioms Chart.closed
#print axioms Chart.act
end
end SigmaBorder
