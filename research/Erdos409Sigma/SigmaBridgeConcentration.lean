import SigmaBridgeEscape
import SigmaBridgeSample

/-! A bounded-degree surface captures a fixed fraction of every sufficiently large family. -/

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
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {T : ℕ → Type} [∀ n,Fintype (T n)] [∀ n,Nonempty (T n)]
variable {n M K : ℕ}

theorem impossible : ∃ n, IsEmpty (Sample n) := by
  by_contra! h
  let f (n) : Sample n := Classical.choice (h n)
  let T n := (f n).T
  let : ∀ n, Fintype (T n) := fun n => (f n).ft
  let : ∀ n, Nonempty (T n) := fun n => (f n).ne
  exact escape (T:=T) (lvl:=fun n => (f n).M) (Q:=fun n => (f n).Q)
    (B:=fun n => (f n).B) (c:=fun n => (f n).c) (fun n => (f n).level)
    (fun n => (f n).x) (fun n => (f n).pack) (fun n => (f n).sparse)

theorem concentration :
    ∃ K d L : ℕ, 0 < K ∧ ∀ᶠ M : ℕ in atTop,
      ∀ {I : Type} [Fintype I] (x : I → Path), (∀ i,Fit M (x i)) →
      Function.Injective (fun i => entry (x i)) →
      M^K ≤ (Fintype.card I)^(K+1) →
      ¬ SigmaPaint.Sparse (fun i => entry (x i)) d L := by
  have dim : 2 ≤ Fintype.card (Option (Fin 2)) := by
    rw [Fintype.card_option,Fintype.card_fin]
    omega
  obtain ⟨n,e⟩ := impossible
  obtain ⟨K,h,w⟩ := SigmaSieveHash.affine_selection none dim 8 4
  obtain ⟨d,L,t⟩ := w n 2 (by decide)
  refine ⟨K,d,L,h,?_⟩
  filter_upwards [t,eventually_ge_atTop n,eventually_gt_atTop 0] with M f b z
  intro I inst x r v g sp
  have p := f _ v (fun i => (r i).cap) g sp
  obtain ⟨s⟩ := sample b z x r p
  exact e.false s

#print axioms impossible
#print axioms concentration
end
end SigmaBridge
