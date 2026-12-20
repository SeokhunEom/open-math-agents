import SigmaBridgeReindex
import SigmaBridgeSlice

/-! The affine forms give the required common slope in the lifted coordinates. -/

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

abbrev offsets (Q B : ℕ → ℕ) (c : ℕ → Fin 2 → ℕ) (x : ℕ → I → Path) :=
  fun n => shift (Q n) (B n) (c n) ∘ x n

include e
lemma projection (h : ∀ i,Z u (data Q B c) i ∈ Hull (Z u s)) :
    Slice (Z u (fixed s x)) (Z u (col x Path.x)) (Z u (offsets Q B c x))
      (Z u (col x Path.q)) (N u Q) (Z u c 1)
      (fun j => N u B + Z u c 0 * Z u (col x Path.t) j) := by
  have p := inc (u:=u) (s:=s) (x:=x)
  have f (j : Fin 2) : Z u c j ∈ Hull (Z u (fixed s x)) :=
    p (shift_back (B:=fun n => c n j) (h (some (some j))))
  refine ⟨N_ne u (fun n => (e n).pos),p (h none),f 1,?_,?_⟩
  · intro i
    exact add_mem (p (shift_back (B:=B) (h (some none))))
      (mul_mem (f 0) (axis (Z u (fixed s x)) (.inr i)))
  intro i
  have l := lift_affine u (Q:=Q) (B:=B) (X:=fun n => (x n i).x)
    (z:=fun n => offsets Q B c x n i) (c:=c) (q:=fun n j => entry (x n i) (some j))
    (fun n => (e n).eq i)
  rw [Fin.sum_univ_two] at l
  change N u Q*N u (fun n => offsets Q B c x n i)=_
  rw [l]
  change N u B + Z u (col x Path.x) i +
    (Z u c 0 * Z u (col x Path.t) i + Z u c 1 * Z u (col x Path.q) i) = _
  ring

#print axioms projection
end
end SigmaBridge
