import SigmaDriverApply

/-! An element in a finite transcendence degree field read from one sufficiently short label is already listed. -/

namespace SigmaTiny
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
open SigmaLookup (Short)
open SigmaShortRank (Robust Spans pool)
open SigmaPackBox (Fit width Low)
open SigmaIndex (Safe Ratio)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u} {S : Set (U u)} {k m : ℕ}
variable {a q B L : ℕ → ℕ} {I : Type} [Fintype I] {Z : I → U u}

lemma two (F : Subfield (U u)) (x : U u) :
    LinearIndependent F ![(1:U u),x] ↔ x ∉ F := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro a h
    let t : F := ⟨x,h⟩
    have p := a ![-t,1] (by
      rw [Fin.sum_univ_two]
      change ((-t:F):U u)*1+((1:F):U u)*x=0
      simp [t]) 1
    exact one_ne_zero (show (1:F)=0 from p)
  intro h c t i
  rw [Fin.sum_univ_two] at t
  change (c 0:U u)*1+(c 1:U u)*x=0 at t
  rw [mul_one] at t
  have v : c 1=0 := by
    by_contra e
    apply h
    have w : (c 1:U u)≠0 := fun eq => e (Subtype.ext eq)
    have r : x= -(c 0:U u)/(c 1:U u) :=
      (eq_div_iff w).mpr (by linear_combination t)
    rw [r]
    exact div_mem (neg_mem (c 0).property) (c 1).property
  have b : c 0=0 := Subtype.ext (by simpa [v] using t)
  fin_cases i
  · exact b
  exact v

lemma read {J : Type} {c : ℕ → J} (h : Robust l S k) (e : (1:U u)∈S) (i : x∈S)
    (s : Short k u N c) (r : x∈pool l c) : x∈Tables l := by
  by_contra j
  have m : ∀ t,(![(1:U u),x] : Fin 2 → U u) t ∈ S := by
    intro t
    fin_cases t
    · exact e
    exact i
  exact (two _ _).mp (h.preserve m s ((two _ _).mpr j)) r

#print axioms two
#print axioms read
end
end SigmaTiny
