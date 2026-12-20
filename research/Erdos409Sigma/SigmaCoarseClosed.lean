import SigmaCoarseRoot

/-! No new algebraic elements occur over the residue subfield of tables. -/

namespace SigmaCoarse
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
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}

open Polynomial

theorem closed (p : ℕ) [Fact p.Prime] (l : Tendsto N u atTop) :
    SigmaJets.Closed (K p l) := by
  intro x e
  obtain ⟨w,rfl⟩ := IsLocalRing.residue_surjective (R:=A p l) x
  have i := e.isIntegral
  obtain ⟨y,t,h⟩ := root _ (x:=w) (minpoly.aeval (K p l) (res p l w))
  let c : K p l := ⟨y,t⟩
  have m := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) h (minpoly.monic i)
  have z := minpoly.aeval (K p l) (res p l w)
  have b : minpoly (K p l) y=X-C c := minpoly.eq_X_sub_C (L p l) c
  rw [m,b,map_sub,aeval_X,aeval_C,sub_eq_zero] at z
  exact z.symm ▸ (show algebraMap (K p l) (L p l) c ∈ K p l from t)

#print axioms closed
end
end SigmaCoarse
