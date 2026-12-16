import SigmaOrbitTests

/-! A two-height Jacobian estimate would give a new transcendental square base. -/

namespace SigmaOrbit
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
open SigmaBracketBound SigmaJacobianPlane
open SigmaThreeMin (Step)
variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {x y c : U u} {S T : Set (U u)} {I J : Type} {k m : ℕ}
variable {z : Bool → U u} {A : Set (U u)} {G H : ℕ → ℝ}
open SigmaGenericPair (pair)

theorem criterion
    (e : ∀ᶠ i in u, Step (N i) (q i) (a i) (r i) (b i))
    (g : Generic l 100 (pair u a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mb : boundedHeight l (rate N) (variableAt u b))
    (mq : boundedHeight l H (variableAt u q))
    (lo : ∀ᶠ i in u,rate N i≤H i) (hi : ∀ᶠ i in u,H i≤ m*rate N i)
    (keep : ∀ P Q : Partial l,SigmaBracketBound.axes P Q (pair u a q) →
      Function.Commute P Q →
      ∀ B : ℕ → ℝ,B=rate N ∨ B=H →
      ∀ x∈piece l (rate N) (Set.range (pair u a q)),∀ y∈piece l B (Set.range (pair u a q)),
        boundedHeight l B (jac P Q (variableAt u r) x y)) :
    Transcendental (IntermediateField.adjoin ℚ (Set.range (pair u a q))) (variableAt u r) := by
  obtain ⟨P,Q,ax,co⟩ := SigmaBracketBound.axes_exist (SigmaBracketBound.original g)
  intro alg
  obtain ⟨B,hB,x,hx,y,hy,v⟩ := tests e g ax co ma mb mq lo hi
    (Set.finite_range _) Set.Subset.rfl Set.subset_union_right (mem_acl.mpr alg)
  exact v (keep P Q ax co B hB x hx y hy)

#print axioms criterion
end
end SigmaOrbit
