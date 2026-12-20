import SigmaBridgePack

/-! Collect paths with a common affine congruence at a chosen precision. -/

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

structure Sample (n : ℕ) where
  M : ℕ
  level : n ≤ M
  T : Type
  ft : Fintype T
  ne : Nonempty T
  Q : ℕ
  B : ℕ
  c : Fin 2 → ℕ
  x : T → Path
  pack : Pack M Q B c x
  sparse : letI := ft; SigmaPaint.Sparse (fun i => entry (x i)) n 2

lemma sample [Fintype I] (l : n ≤ M) (mp : 0 < M)
    (x : I → Path) (r : ∀ i,Fit M (x i))
    (h : Hashed (fun i => entry (x i)) none M 4 K n 2) :
    Nonempty (Sample n) := by
  obtain ⟨Q,J,t,g,p,_,b,w,_,_,len,sp,B,c,e,f,co,v⟩ := h
  have j : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by
    intro z
    rw [z,zero_pow (by omega)] at len
    omega))
  refine ⟨⟨M,l,J,t,j,Q,B,(fun i => c (some i)),x ∘ g,
    ⟨by omega,b,w,e,fun i => co (some i),fun i => r (g i),?_⟩,sp⟩⟩
  intro i
  have t := v i
  rw [Fintype.sum_option] at t
  simpa only [affine,Function.comp_apply,entry,f,one_mul,add_assoc] using t

#print axioms sample
end
end SigmaBridge
