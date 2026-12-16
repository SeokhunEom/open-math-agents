import SigmaLabelsChoice

/-! Descent of bounded-height linear dependence for exact labels. -/

namespace SigmaLabels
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
open SigmaGenericPair (variableAt)
open SigmaFrame SigmaSharp Polynomial
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y : U u} {I J R S : Type} {d k m : ℕ}
variable {c : ℕ → J} {f : ℕ → R} {g : ℕ → S}

theorem descend [Fintype I] {v x : I → U u}
    (w : ∀ i,v i∈exactField u N c) (a : ∀ i,x i∈small (rate_top l))
    (j : I) (n : x j≠0) (eq : ∑ i,x i*v i=0) :
    ∃ y : I → scalars l c,y j≠0 ∧ ∑ i,y i • v i=0 := by
  let V := fun t i => (v i).rep t
  have b : Known u N c V := tuple fun i => w i
  choose C h using fun i => mem_bddHeight.mp (a i)
  let L := fun (m : ℕ) (z p : I → ℚ) => p j ≠ 0 ∧
    (∀ i, height (p i) ≤ C i * log m) ∧ ∑ i,p i*z i=0
  have f : liftQ u (∑ i,(x i).rep*(v i).rep)=0 := by
    simp only [map_sum,map_mul,liftQ,mk_rep,eq]
  have k : ∀ᶠ t in u,∃ p,L (N t) (V t) p := by
    filter_upwards [eventually_all.mpr h,away n,mk_eq_zero.mp f] with t u₁ u₂ u₃
    refine ⟨fun i => (x i).rep t,u₂,u₁,?_⟩
    simpa only [Finset.sum_apply,Pi.mul_apply,V] using u₃
  obtain ⟨y,m,e⟩ := choose_entry (L:=L) b k
  let Y := fun i t => y t i
  have good (i : I) : liftQ u (Y i)∈scalars l c :=
    ⟨mk_mem_bddHeight.mpr ⟨C i,e.mono fun _ v => v.2.1 i⟩,
      (of_mk (u:=u) (N:=N) (c:=c) (v:=Y i)).mpr (m.map fun p => p i)⟩
  refine ⟨fun i => ⟨_,good i⟩,?_,?_⟩
  · apply Subtype.coe_ne_coe.mp
    exact mk_ne_zero.mpr (e.mono fun _ v => v.1)
  change ∑ i,liftQ u (Y i)*v i=0
  have r : liftQ u (∑ i,Y i*(v i).rep)=0 := by
    apply mk_eq_zero.mpr
    filter_upwards [e] with t h'
    rw [Finset.sum_apply]
    exact h'.2.2
  simpa only [map_sum,map_mul,liftQ,mk_rep] using r

#print axioms descend
end
end SigmaLabels
