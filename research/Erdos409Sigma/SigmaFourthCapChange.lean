import SigmaFourthCapSurfaces
import SigmaFourthCapExchange

/-! Relative algebraic dependence survives enlargement to the full field of tables. -/

namespace SigmaFourthCap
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
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (exps expansion witness)
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma enlarge {x : U u} (m : x∈belongs l a q) :
    x∈(adjoin (Tables l) (Set.range (pair u a q))).acl := by
  let B := (Tables l).toIntermediateField (K:=constants l)
    (fun t => SigmaTables.plain_le l plain t.2)
  let H := adjoin B (Set.range (pair u a q))
  let G := SigmaTables.Surface l (pair u a q)
  have h : G ≤ H.restrictScalars (constants l) := by
    apply adjoin_le_iff.mpr
    intro x e
    exact subset_adjoin B _ e
  let f : G →+* H := (inclusion h).toRingHom
  let e : Algebra G H := f.toAlgebra
  have t : IsScalarTower G H (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have r : IsAlgebraic H x := (mem_acl.mp m).tower_top H
  exact mem_acl.mpr r

abbrev Track.table (l : Tendsto N u atTop) :=
  (adjoin (Tables l) (Set.range (pair u (t.A v) (t.Q v)))).acl

lemma Track.common (l : Tendsto N u atTop) (w : ℤ) :
    t.table w l=t.table v l :=
  SigmaSurfaceRank.exchange (t.free w l) (fun i => enlarge (t.inside v l w i))

#print axioms enlarge
#print axioms Track.common
end
end SigmaFourthCap
