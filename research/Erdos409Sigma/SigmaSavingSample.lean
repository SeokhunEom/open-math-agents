import SigmaSavingEscape

/-! Extract a nonempty congruence sample at any level satisfying the finite selection theorem. -/

namespace SigmaSaving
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
open SigmaUltralog (N Z N_add N_mul)
open SigmaRank (nextVal Run)
variable {u : Ultrafilter ℕ} {A I R : Type} {m : ℕ}
open SigmaPaint (Sparse)
open SigmaSieveHash (Hashed)
variable {M K D n : ℕ}

structure Sample (m D n : ℕ) where
  M : ℕ
  level : n ≤ M
  T : Type
  ft : Fintype T
  ne : Nonempty T
  Q : ℕ
  B : ℕ
  c : Fin m → ℕ
  q : T → ℕ → ℕ
  a : T → ℕ → ℕ
  pack : Pack D M Q B c q a
  sparse : letI := ft; SigmaPaint.Sparse (fun i => entries m (q i) (a i)) n 2

lemma sample [Fintype I] (l : n ≤ M) (mp : 0 < M)
    (q a : I → ℕ → ℕ) (r : ∀ i,Margin m D M (q i) (a i))
    (h : Hashed (fun i => entries m (q i) (a i)) none M (2*D) K n 2) :
    Nonempty (Sample m D n) := by
  obtain ⟨Q,J,t,g,p,_,b,w,_,_,len,sp,B,c,e,f,co,v⟩ := h
  have j : Nonempty J := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by
    intro z
    rw [z,zero_pow (by omega)] at len
    omega))
  refine ⟨⟨M,l,J,t,j,Q,B,(fun i => c (some i)),q ∘ g,a ∘ g,
    ⟨by omega,b,w,e,fun i => co (some i),fun i => r (g i),?_⟩,sp⟩⟩
  intro i
  have t := v i
  rw [Fintype.sum_option] at t
  simpa only [linear,Function.comp_apply,entries,f,one_mul,add_assoc] using t

theorem impossible (m : ℕ) (dp : 0 < D) : ∃ n, IsEmpty (Sample m D n) := by
  by_contra! h
  let f (n) : Sample m D n := Classical.choice (h n)
  let T n := (f n).T
  let : ∀ n, Fintype (T n) := fun n => (f n).ft
  let : ∀ n, Nonempty (T n) := fun n => (f n).ne
  exact escape (T:=T) (lvl:=fun n => (f n).M) (Q:=fun n => (f n).Q)
    (B:=fun n => (f n).B) (c:=fun n => (f n).c) dp (fun n => (f n).level)
    (fun n => (f n).q) (fun n => (f n).a) (fun n => (f n).pack) (fun n => (f n).sparse)

#print axioms sample
#print axioms impossible
end
end SigmaSaving
