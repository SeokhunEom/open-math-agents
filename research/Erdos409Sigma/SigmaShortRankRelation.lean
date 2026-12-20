import SigmaShortRankPair

/-! Read a nontrivial linear relation from coefficients visible with the label and recover such coefficients. -/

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
variable [Fintype I] {y : ℕ → I → ℚ}

abbrev vector (u : Ultrafilter ℕ) (y : ℕ → I → ℚ) :=
  fun t => liftQ u (fun i => y i t)

def Annuls (y : ℕ → I → ℚ) (i : ℕ) (f : I → ℚ) :=
  f≠0 ∧ ∑ t,f t*y i t=0

lemma dep_iff :
    ¬LinearIndependent (pool l c) (vector u y) ↔
      ∃ f : ℕ → I → ℚ, Small u N c f ∧ ∀ᶠ i in u,Annuls y i (f i) := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff] at h
    push Not at h
    obtain ⟨b,e,j,m⟩ := h
    let p := fun t => (b t : U u).rep
    have k (t : I) : liftQ u (p t)=(b t : U u) := mk_rep _
    have s : ∀ᶠ i in u,p j i≠0 :=
      mk_ne_zero.mp ((k j).symm ▸ (Subtype.coe_ne_coe.mpr m))
    refine ⟨fun i t => p t i,tuple (fun t => (b t).property),?_⟩
    have w : liftQ u (∑ t,p t*(fun i => y i t))=0 := by
      rw [map_sum]
      simp_rw [map_mul,k]
      exact e
    filter_upwards [s,mk_eq_zero.mp w] with i n d
    exact ⟨fun g => n (congrFun g j),by simpa only [Finset.sum_apply,Pi.mul_apply] using d⟩
  rintro ⟨f,m,h⟩ li
  let p := fun t i => f i t
  let b : I → pool l c := fun t => ⟨liftQ u (p t),read_mk.mpr (m.map fun v => v t)⟩
  have r : ∑ t,b t • vector u y t=0 := by
    change ∑ t,liftQ u (p t)*liftQ u (fun i => y i t)=0
    simp_rw [←map_mul]
    rw [←map_sum]
    apply mk_eq_zero.mpr
    filter_upwards [h] with i hi
    rw [Finset.sum_apply]
    exact hi.2
  have z (t : I) : ∀ᶠ i in u,p t i=0 := by
    apply mk_eq_zero.mp
    exact congrArg (fun a : pool l c => (a : U u)) (Fintype.linearIndependent_iff.mp li b r t)
  exact (h.and (eventually_all.mpr z)).exists.elim (fun i w => w.1.1 (funext w.2))

#print axioms dep_iff
end
end SigmaShortRank
