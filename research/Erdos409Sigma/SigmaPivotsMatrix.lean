import SigmaPivotsArithmetic

/-! Encode a collection of independent three-step samples along with a list of shared parameters. -/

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

abbrev col (q : ℕ → I → ℕ → ℕ) (k n : ℕ) (i : I) := q n i k
abbrev nums (q : ℕ → I → ℕ → ℕ) (n : ℕ) (i : I) := top (q n i)
abbrev dens (q : ℕ → I → ℕ → ℕ) (n : ℕ) (i : I) := bottom (q n i)

omit [Fintype I] [Fintype A] in
lemma valid {N₀ : ℕ} (h : ∀ i,Chain (lvl N₀) 3 (a N₀ i) (q N₀ i))
    (p : ∀ j,0 < s N₀ j) :
    Valid (anchor s (col q 0) N₀) (col a 0 N₀) (col a 3 N₀) (nums q N₀) (dens q N₀) := by
  refine ⟨?_,fun i => ((h i).1 0 (by decide)).1.pos,fun i => ((h i).1 3 (by decide)).1.pos,
    ?_,?_,fun i => coprime (h i)⟩
  · rintro (j|i)
    · exact p j
    exact ((h i).1 0 (by decide)).2.1.pos
  · intro i
    unfold nums top SigmaShape.tri
    positivity
  intro i
  have x := ((h i).1 1 (by decide)).2.1.pos
  have y := ((h i).1 2 (by decide)).2.1.pos
  have z := ((h i).1 3 (by decide)).2.1.pos
  unfold dens bottom
  positivity

omit [Fintype I] in
lemma lift_nums (u : Ultrafilter ℕ) (q : ℕ → I → ℕ → ℕ) (i : I) :
    Z u (nums q) i = tri (Z u (col q 0) i)*tri (Z u (col q 1) i)*tri (Z u (col q 2) i) := by
  simp only [Z,nums,top,SigmaShape.tri,col,tri,sq,N_mul,N_add,lift_one]

omit [Fintype I] in
lemma lift_dens (u : Ultrafilter ℕ) (q : ℕ → I → ℕ → ℕ) (i : I) :
    Z u (dens q) i = Z u (col q 1) i^2*Z u (col q 2) i^2*Z u (col q 3) i^2 := by
  simp only [Z,dens,bottom,col,sq,N_mul]

#print axioms valid
#print axioms lift_nums
#print axioms lift_dens
end
end SigmaPivots
