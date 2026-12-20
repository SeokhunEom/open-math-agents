import SigmaShortRankPair

/-! Transport linear independence when a second label preserves a transcendence basis. -/

namespace SigmaShortRank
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
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
variable {I J T B : Type} {c : ℕ → J} {b : ℕ → B} {d k m r : ℕ}
variable {z : T → U u} {x : I → U u} {S : Set (U u)}

lemma from_alg {y : U u} (a : IsAlgebraic (pool l c) y) :
    ∃ p : pool l c,algebraMap (pool l c) (U u) p=y := by
  obtain ⟨P,v,e⟩ := a
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact ⟨⟨_,SigmaTables.read_closed (l:=l) c (algebraMap (pool l c) (U u))
      (fun t => t.property) P v e⟩,rfl⟩

theorem transport [Fintype I] (j : pool l c ≤ pool l b) (a : AlgebraicIndependent (pool l b) z)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin (pool l c) (Set.range z)) (x i))
    (v : LinearIndependent (pool l c) x) :
    LinearIndependent (pool l b) x := by
  let E := (pool l b).toIntermediateField (K:=pool l c) (fun t => j t.2)
  change AlgebraicIndependent (E) z at a
  change LinearIndependent (E) x
  have j := IntermediateField.AlgebraicDisjoint.of_ai a le_rfl
  apply j.li_of_li_alg _ (fun i => IntermediateField.mem_acl.mpr (h i))
  rw [Fintype.linearIndependent_iff]
  intro b e i
  choose p hp using fun t => from_alg (l := l) (c:=c) (mem_algebraicClosure_iff.mp (b t).property.2)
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
end SigmaShortRank
