import SigmaSavingRows

/-! Lexicographic ordering respects the temporal order of every chain in the array. -/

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
variable {lvl : ℕ → ℕ} {s : ℕ → A → ℕ} {q a : ℕ → I → ℕ → ℕ}

lemma row_flow [LinearOrder I] [Finite I] (u : Ultrafilter ℕ)
    (r : ∀ n i,Run m (lvl n) (q n i) (a n i)) :
    Flow (Z u (starts q a)) (Z u (input m q)) (Z u (input m a)) := by
  constructor
  · intro j
    exact N_ne u (y:=fun n => input m q n j)
      (fun n => ((r n (ofLex j).1).row _ (ofLex j).2.isLt).xp)
  · intro j
    exact N_ne u (y:=fun n => input m a n j)
      (fun n => ((r n (ofLex j).1).row _ (ofLex j).2.isLt).ap)
  intro j
  obtain ⟨⟨i,⟨j,t⟩⟩,rfl⟩ := toLex.surjective j
  cases j with
  | zero =>
    left
    exact ⟨i,(SigmaRank.eval_state (q:=fun n => q n i 0) (a:=fun n => a n i 0) u).symm⟩
  | succ j =>
    right
    refine ⟨atStep i (⟨j,by omega⟩ : Fin m),
      Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)⟩),?_⟩
    exact lift_next u (b:=fun n => a n i (j+1)) (y:=fun n => q n i (j+1))
      (q:=fun n => q n i j) (a:=fun n => a n i j) (fun n => ((r n i).row j (by omega)).eq)

#print axioms row_flow
end
end SigmaSaving
