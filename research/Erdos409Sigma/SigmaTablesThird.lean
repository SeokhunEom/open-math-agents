import SigmaTablesRecord

/-! At a strict two-step margin a generic input forces the next prime to be algebraic over moving polynomial-height coefficients. -/

namespace SigmaTables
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
open SigmaSaving (entries Margin initial)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A : ℕ → ℕ → ℕ} {m D k : ℕ}
open SigmaGenericPair (pair)
open SigmaOrbit (boundedHeight)
open SigmaThreeMin (Step)

theorem next_base (dp : 0 < D)
    (h : ∀ᶠ i in u,Margin 2 D (N i) (Q i) (A i))
    (a : Broad u N (record Q A 2))
    (g : Generic l k (pair u (atIndex A 0) (atIndex Q 0))) :
    IsAlgebraic (Surface l (pair u (atIndex A 0) (atIndex Q 0)))
      (variableAt u (atIndex Q 1)) := by
  by_contra t
  apply dependence (l:=l) (by decide : 0<2) dp h a
  apply arbitrary _ (capped h l)
  exact scale_first (original g) t rfl rfl (base Q A u)

#print axioms next_base
end
end SigmaTables
