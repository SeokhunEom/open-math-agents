import SigmaTrack3Common

/-! The same common chart works after adjoining all table entries. -/

namespace SigmaTrack3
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
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaPlace (prime_nz place table_mem)
open SigmaTables (ringAt)
variable {t : Track u N} (g : t.Full l) (v : ℤ)

lemma enlarge {x : U u} (m : x∈space l a q r) :
    x∈(adjoin (Tables l) (Set.range (coords u (triple a q r)))).acl := by
  let B := (Tables l).toIntermediateField (K:=constants l)
    (fun t => SigmaTables.plain_le l plain t.2)
  let H := adjoin B (Set.range (coords u (triple a q r)))
  let G := adjoin (constants l) (Set.range (coords u (SigmaJac3.triple a q r)))
  have h : G ≤ H.restrictScalars (constants l) := by
    apply adjoin_le_iff.mpr
    intro x e
    exact subset_adjoin B _ e
  let f : G →+* H := (inclusion h).toRingHom
  let e : Algebra G H := f.toAlgebra
  have t : IsScalarTower G H (U u) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have r : IsAlgebraic H x := (mem_acl.mp m).tower_top H
  exact mem_acl.mpr r

abbrev Track.table (t : Track u N) (v : ℤ) (l : Tendsto N u atTop) :=
  (adjoin (Tables l) (Set.range (t.triad v))).acl

include g

lemma Track.Full.common (v w : ℤ) :
    t.table w l=t.table v l :=
  SigmaTrack3.exchange (g.ai w) (fun i => enlarge (g.inside v w i))

#print axioms enlarge
#print axioms Track.Full.common
end
end SigmaTrack3
