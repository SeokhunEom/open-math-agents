import SigmaBridgeWeight
import SigmaBridgeSmall

/-! An independent family of sufficiently many selected paths violates the determinant bound. -/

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
variable [Fintype A] [Fintype I]

include e
theorem obstruction (l : Tendsto lvl u atTop) (sp : ∀ n i,0< s n i ∧ s n i ≤ lvl n)
    (h : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s))
    (count : 4*(Fintype.card A+1)≤ Fintype.card I)
    (v : AlgebraicIndependent ℚ (Z u (fun n =>
      Sum.elim (fun p : I × Option (Fin 2) => entry (x n p.1) p.2) (s n)))) : False := by
  obtain ⟨d,f⟩ := coordinates (independent v)
  have w := weights e u s
  have k := projection e h
  have r := (family_boxes e u sp).bound (rate_top l) (moderate e l sp) d f w.mem
    k.mem (k.dual f) (w.zero f) (w.slope f) (ε:=1/2) (by norm_num)
  obtain ⟨n,z,b⟩ := (r.and ((rate_top l).eventually
    (eventually_gt_atTop (2*charge ℚ ℚ)))).exists
  have j : rate lvl n≤ balance (Q n) (fixed s x n) (col x Path.x n) (col x Path.q n)
      (col x Path.y n) :=
    (e n).total (s:=s n) (fun i => (sp n i).1) (fun i => (sp n i).2) count
  linarith only [j,z,b]

#print axioms obstruction
end
end SigmaBridge
