import SigmaShiftAttained

/-! Residue zero admits a further shift of non-negligible precision. -/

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

lemma higher {e : A p l} (w : res p l e=0) :
    ∃ j,Dash u N j ∧ ¬Light p u N j ∧ e.val/sh u p j ∈ A p l := by
  have t := (fades (x:=e) (mk_rep _)).mp w
  let P (i r : ℕ) := padicNorm p (e.val.rep i) < ((p:ℚ)^r)⁻¹
  let j i := Nat.findGreatest (P i) (Nat.log p (N i))
  have m : ∀ᶠ i in u,p^(j i) ≤ N i^1 := by
    filter_upwards [l.eventually (eventually_ge_atTop 1)] with i hi
    rw [pow_one]
    exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.findGreatest_le _)).trans
      (Nat.pow_log_le_self p (Nat.ne_of_gt hi))
  refine ⟨j,low_exponent l m,?_,?_⟩
  · intro s
    have c : Light p u N (fun _ => 1) := SigmaRange.const l (p^1)
    obtain ⟨i,a,b⟩ := ((t _ (s.add c)).and ((s.add c) 1)).exists
    rw [pow_one] at b
    have r := Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt b
    exact (Nat.not_succ_le_self (j i)) (Nat.le_findGreatest (P:=P i) r a)
  · rw [sh,←mk_rep e.val,div_eq_mul_inv,←mk_inv,←map_mul,mkA]
    apply cheap l
    filter_upwards [t _ (Light.zero p l)] with i hi
    have h : P i (j i) := Nat.findGreatest_spec (P:=P i) (Nat.zero_le _) hi
    rw [Pi.mul_apply,Pi.inv_apply,padicNorm.mul,SigmaCoarse.norm_inv,power,inv_inv]
    unfold P at h
    rw [←one_div] at h
    exact ((lt_div_iff₀ (positive p _)).mp h).le

#print axioms higher
end
end SigmaShift
