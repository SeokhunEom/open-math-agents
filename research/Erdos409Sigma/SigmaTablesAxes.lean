import SigmaTablesSpan

/-! Choose commuting partial derivatives over the field of bounded-height tables. -/

namespace SigmaTables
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
open SigmaBracketBound (fieldAt finite_mem base_iff alg_deriv)
open SigmaJacobianPlane
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight piece)
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y c s : U u} {S T A : Set (U u)} {k m : ℕ}
variable {z : Bool → U u} {H : ℕ → ℝ}

abbrev Partial (l : Tendsto N u atTop) := Derivation (constants l) (U u) (U u)

def jac (P Q : Partial l) (c x y : U u) :=
  c * (P x * Q y - Q x * P y)

variable {P Q : Partial l}

def axes (P Q : Partial l) (z : Bool → U u) :=
  P (z true)=1 ∧ P (z false)=0 ∧ Q (z true)=0 ∧ Q (z false)=1

lemma axes.norm (a : axes P Q z) (s : U u) : jac P Q s (z true) (z false)=s := by
  simp only [jac,a.1,a.2.1,a.2.2.1,a.2.2.2,mul_one,zero_mul,sub_zero]

theorem axes_exist (a : AlgebraicIndependent (constants l) z) :
    ∃ P Q : Partial l, axes P Q z ∧ Function.Commute P Q := by
  obtain ⟨S,i,f⟩ := exists_isTranscendenceBasis_superset a.to_subtype_range
  let k (b : Bool) : S := ⟨z b,i ⟨b,rfl⟩⟩
  let e (b : Bool) (s : S) := if s.val=z b then (1:U u) else 0
  obtain ⟨P,p⟩ := exists_derivation f.1 (e true)
  obtain ⟨Q,q⟩ := exists_derivation f.1 (e false)
  refine ⟨P,Q,?_,?_⟩
  · have ne := a.injective.ne (by decide : true≠false)
    exact ⟨(p (k true)).trans (ite_eq_left rfl),(p (k false)).trans (ite_eq_right ne.symm),
      (q (k true)).trans (ite_eq_right ne),(q (k false)).trans (ite_eq_left rfl)⟩
  have u1 : ⁅P,Q⁆=0 := by
    apply deriv_ext f
    intro s
    rw [Derivation.commutator_apply,p,q]
    unfold e
    split_ifs <;> simp
  intro x
  apply sub_eq_zero.mp
  rw [←Derivation.commutator_apply,u1]
  rfl

lemma original (ai : Generic l k z) : AlgebraicIndependent (constants l) z := by
  have k : Short k u N (fun _ => ()) := by
    refine ⟨fun _ => {()},?_,by simp⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa using hn
  have v : AlgebraicIndependent (localField l plain) z := ai _ k
  exact v.restrictScalars (algebraMap (constants l) (localField l plain)).injective

#print axioms axes.norm
#print axioms axes_exist
#print axioms original
end
end SigmaTables
