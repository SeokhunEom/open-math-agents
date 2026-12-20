import SigmaShiftPowers

/-! Polynomially bounded powers have table exponents. -/

namespace SigmaShift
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
open SigmaProbes (sample lift lift_sample form_lift)
open SigmaCoarse
variable {q b₀ d : ℕ} {X Y : I → A p l} {e f g : I → U u} {r t : ℕ → ℕ}

lemma low_exponent (l : Tendsto N u atTop) {d : ℕ}
    (h : ∀ᶠ i in u,p^j i≤ N i^d) : Dash u N j := by
  apply (SigmaRange.fromSlow l (SigmaReach.logs d)).mono
  filter_upwards [h,l.eventually (eventually_ge_atTop 1)] with i t w
  have a : 2^j i≤ N i^(d+1) :=
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _).trans
      (t.trans (Nat.pow_le_pow_right w (Nat.le_succ d)))
  exact (Nat.le_log_of_pow_le (by decide : 1<2) a).trans (Nat.le_succ _)

lemma diminish (l : Tendsto N u atTop) (x : A p l) :
    ∃ j, Light p u N j ∧ ∀ᶠ i in u,
      padicNorm p ((x.val*sh u p j).rep i) ≤ 1 := by
  obtain ⟨j,t,g⟩ := repr x
  have h : liftQ u (fun i => x.val.rep i*(p:ℚ)^j i)=x.val*sh u p j := by
    conv_rhs => rw [sh,←mk_rep x.val,←map_mul]
    rfl
  refine ⟨j,t,?_⟩
  filter_upwards [g,mk_eq_mk.mp ((mk_rep _).trans h.symm)] with i e v
  rw [v,padicNorm.mul,power,←div_eq_mul_inv]
  exact (div_le_one (positive _ _)).mpr e

#print axioms low_exponent
#print axioms diminish
end
end SigmaShift
