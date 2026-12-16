import SigmaPivotsMatrix

/-! Algebraic dependence of the later bases on the anchors obstructs independence of many starting pairs. -/

namespace SigmaPivots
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
open SigmaSaving (rat)
open SigmaUltralog (N Z)
variable {A I : Type} {u : Ultrafilter ℕ}
variable {s : ℕ → A → ℕ} {x y b t : ℕ → I → ℕ}
variable {H : ℕ → ℝ}
variable [Fintype A] [Fintype I]
variable {q a : ℕ → I → ℕ → ℕ} {lvl : ℕ → ℕ} {D : ℕ}
open SigmaSieve (Chain)
open SigmaUltralog (N_mul N_add)
open SigmaSaving (lift_one lift_next)

abbrev shared (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (q : ℕ → I → ℕ → ℕ) :=
  Hull (Z u (anchor s (col q 0)))

omit [Fintype A] [Fintype I] in
lemma triple (r : ∀ n i, Chain (lvl n) 3 (a n i) (q n i)) (i : I)
    (d : ∀ j, j ≤ 3 → Z u (col q j) i ∈ shared u s q) :
    Triple (shared u s q) (Z u (col q 0) i) (Z u (col a 0) i)
      (Z u (col q 1) i) (Z u (col a 1) i) (Z u (col q 2) i) (Z u (col a 2) i)
      (Z u (col q 3) i) (Z u (col a 3) i) := by
  have e (j : ℕ) (v : j < 3) :
      Z u (col a (j+1)) i * Z u (col q (j+1)) i^2 =
        SigmaRank.nextVal (Z u (col q j) i) (Z u (col a j) i) :=
    lift_next u (fun n => step (r n i) v)
  have k (j : ℕ) (v : j ≤ 3) : Z u (col q j) i ≠ 0 :=
    N_ne u (y:=fun n => q n i j) (fun n => ((r n i).1 j v).2.1.pos)
  exact ⟨d 0 (by decide),d 1 (by decide),d 2 (by decide),d 3 (by decide),
    k 1 (by decide),k 2 (by decide),k 3 (by decide),
    e 0 (by decide),e 1 (by decide),e 2 (by decide)⟩

theorem dependent (l : Tendsto lvl u atTop) (p : ∀ n,0 < lvl n)
    (r : ∀ n i, Chain (lvl n) 3 (a n i) (q n i))
    (sp : ∀ n i,0 < s n i ∧ s n i ≤ lvl n^D)
    (d : ∀ i j,j ≤ 3 → Z u (col q j) i ∈ shared u s q)
    (c : D*Fintype.card A+1 ≤ Fintype.card I)
    (w : AlgebraicIndependent ℚ (allVars u s (col q 0) (col a 0))) : False := by
  apply obstruction (s:=s) (q:=col q 0) (x:=col a 0) (y:=col a 3) (b:=nums q) (t:=dens q)
    l p (fun n => valid (r n) (fun j => (sp n j).1)) (fun n i => (sp n i).2)
    (fun n i => (side (r n i)).1) (fun n i => (side (r n i)).2)
    (fun n i => high (r n i)) c w
  · intro i
    exact (triple r i (d i)).mem (x:=Z u (col a 0)) (axis (allVars u s (col q 0) (col a 0)) (.inr i))
  intro δ h i j
  rw [lift_nums,lift_dens]
  exact (triple r j (d j)).dual h i j rfl

#print axioms triple
#print axioms dependent
end
end SigmaPivots
