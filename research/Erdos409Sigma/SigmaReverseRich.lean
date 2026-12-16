import SigmaBothPlacesEquations

/-! Count independent families after multiplication by all monomials in a pair. -/

namespace SigmaReverse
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}
variable {R S : ℕ → ℕ → Prop}
open SigmaTables (Partial)
open SigmaSharp (Walk belongs)
open SigmaGenericPair (pair)
variable {P Q : Partial l} {A T : ℕ → ℕ → ℕ}
set_option exponentiation.threshold 1100
open SigmaCertificates (base height_bound)
open SigmaPlaneDet (columns Room room)
variable {L : Fin 18 → ℕ → ℕ}
open SigmaProjection (Slopes tuple)
open SigmaSurfaceDegree (array layers Index)
variable {k₀ : Fin 18} {j₀ : Bool}
open SigmaFrame (firstTwo three)
open SigmaCofactor (shift forward)
open SigmaLabels (Known scalars le_tables)
variable {F : Subfield (U u)} {j : ℕ}
open SigmaStateRules (onForm defined_over count cost many asState add_errors entries_eq margin)
open SigmaPlace (Window window liftFamily)
open SigmaSurfaceDegree (Tile)
open SigmaSurfaceRank (propagation restrict_pair)
variable {G H : IntermediateField F (U u)} {v : I → U u}

lemma extend [Fintype I]
    (h : LinearIndependent F v) (d : ∀ i,v i∈G) (n : X∉G) :
    LinearIndependent F (liftFamily X v) := by
  rw [Fintype.linearIndependent_iff]
  intro c t
  let s := fun k => ∑ j,c (k,j) • v j
  have m (k) : s k∈G := G.sum_mem fun j _ =>
    G.smul_mem (d j)
  have e : X*s true + s false=0 := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at t
    simp only [s,Finset.mul_sum,Algebra.smul_def]
    simpa only [liftFamily,↓reduceIte,Bool.false_eq_true,one_mul,Algebra.smul_def,
      mul_left_comm X] using t
  have r : s true=0 := by
    by_contra g
    apply n
    rw [(eq_div_iff g).mpr (eq_neg_of_add_eq_zero_left e)]
    exact div_mem (neg_mem (m false)) (m true)
  rw [r,mul_zero,zero_add] at e
  rintro ⟨b,j⟩
  cases b
  · exact Fintype.linearIndependent_iff.mp h (fun i => c (false,i)) e j
  exact Fintype.linearIndependent_iff.mp h (fun i => c (true,i)) r j

def layer (u : Ultrafilter ℕ) (a q : ℕ → ℕ) (L : I → ℕ → ℕ) (t : I × Tile m) :=
  variableAt u (L t.1) * SigmaProjection.mon (pair u a q) t.2

def Rich (_l : Tendsto N u atTop) (G : IntermediateField F (U u)) (a q : ℕ → ℕ) (k : ℕ) :=
  variableAt u a ∈ G ∧ variableAt u q ∈ G ∧
    ∃ (I : Type) (_f : Fintype I) (L : I → ℕ → ℕ) (d : ℕ),k ≤ Fintype.card I ∧
      (∀ i,variableAt u (L i) ∈ G) ∧ (∀ᶠ t in u,∀ i,L i t ≤ base (N t)^d) ∧
      ∀ m : ℕ,LinearIndependent F (layer (m:=m) u a q L)

#print axioms extend
end
end SigmaReverse
