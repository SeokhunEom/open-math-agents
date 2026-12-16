import SigmaTablesRing

/-! Linear independence over the constant tables persists on any label field on which the inputs stay independent. -/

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
open SigmaLinear hiding rational
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {I J T : Type} {c : ℕ → J} {d k m r : ℕ}
variable {z : T → U u} {W : Submodule (U u) Ω[(U u)⁄ℚ]} {x : I → U u}

lemma from_alg {y : U u} (a : IsAlgebraic (constants l) y) :
    ∃ p : constants l,algebraMap (constants l) (U u) p=y :=
  ⟨⟨y,algebraic a⟩,rfl⟩

theorem transport [Fintype I] (a : AlgebraicIndependent (lookup l c) z)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin (constants l) (Set.range z)) (x i))
    (v : LinearIndependent (constants l) x) :
    LinearIndependent (lookup l c) x := by
  change AlgebraicIndependent (localField l c) z at a
  change LinearIndependent (localField l c) x
  have j := IntermediateField.AlgebraicDisjoint.of_ai a le_rfl
  apply j.li_of_li_alg _ (fun i => IntermediateField.mem_acl.mpr (h i))
  rw [Fintype.linearIndependent_iff]
  intro b e i
  choose p hp using fun t => from_alg (l := l) (mem_algebraicClosure_iff.mp (b t).property.2)
  have k : ∑ t,p t • x t=0 := by
    refine Eq.trans (sum_congr rfl fun t _ => ?_) e
    rw [Algebra.smul_def,hp]
    rfl
  apply Subtype.ext
  rw [←hp,Fintype.linearIndependent_iff.mp v _ k i,map_zero]
  rfl

#print axioms from_alg
#print axioms transport
end
end SigmaTables
