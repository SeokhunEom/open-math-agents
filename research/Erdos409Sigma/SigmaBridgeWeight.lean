import SigmaBridgeReindex
import SigmaBridgeLink
import SigmaFourthInput

/-! The fourth-power geometric factor lies in the parameter hull. -/

namespace SigmaBridge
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
open ArithmeticJacobian
open SigmaSaving (Axis join rat multipliers balance shared large_unit swap_root profit columns
  root_dual prime_dual front blocks slopes_det diag roots)
open SigmaTall (Chart point factor Cell)
open SigmaUltralog (Z N)
open SigmaSaving (Params params data shift_back lift_affine)
open SigmaUltralog (N_add N_mul N_ne)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {x : ℕ → I → Path} {s : ℕ → A → ℕ}
variable {lvl Q B : ℕ → ℕ} {c : ℕ → Fin 2 → ℕ}
variable (e : ∀ n,Pack (lvl n) (Q n) (B n) (c n) (x n))

include e
lemma weights (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) :
    Link (Z u (fixed s x)) (Z u (col x Path.x)) (Z u (col x (SigmaFourth.geom ∘ Path.t)))
      (Z u (col x Path.q)) (Z u (col x Path.a)) := by
  constructor
  · intro i
    have h : variableAt u (fun n => (x n i).t)∈Hull (Z u (fixed s x)) :=
      axis (Z u (fixed s x)) (.inr i)
    change variableAt u (SigmaFourth.geom ∘ fun n => (x n i).t)∈_
    rw [SigmaFourth.geom_lift]
    exact add_mem (add_mem (add_mem (add_mem (pow_mem h 4) (pow_mem h 3))
      (pow_mem h 2)) h) (one_mem _)
  · intro i
    exact N_ne u (y:=fun n => (x n i).q) (fun n => ((e n).row i).next.xp)
  intro i
  simp only [Z,N,liftQ,←map_one (Ultrafield.mk (u:=u) (F:=fun _ => ℚ)),
    ←map_mul,←map_pow,←map_add]
  apply mk_eq_mk.mpr
  filter_upwards with n
  simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply,Pi.one_apply,col,Function.comp_apply]
  exact_mod_cast ((e n).row i).eq

#print axioms weights
end
end SigmaBridge
