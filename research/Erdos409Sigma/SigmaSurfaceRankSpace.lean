import SigmaSurfaceRankGenerators

/-! Specialize a spanning matrix with coefficients determined by the label. -/

namespace SigmaSurfaceRank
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

abbrev Flat (I : Type) := Submodule ℚ (I → ℚ)

def space (B : I → Fin 19 → ℚ) : Flat I :=
  Submodule.span ℚ (Set.range fun j => fun i => B i j)

lemma dimension (B : I → Fin 19 → ℚ) : finrank ℚ (space B) ≤ 19 := by
  exact (finrank_range_le_card (R:=ℚ) (fun j => fun i => B i j)).trans_eq (Fintype.card_fin _)

lemma in_space {B : I → Fin 19 → ℚ} {g : Fin 19 → I} {v : I → ℚ}
    (e : ∀ i,∑ j,B i j * v (g j) = v i) : v ∈ space B := by
  apply (Submodule.mem_span_range_iff_exists_fun ℚ).mpr
  refine ⟨v ∘ g,?_⟩
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  simpa only [mul_comm] using e i

def readback (B : I → Fin 19 → scalars l c) (n : ℕ) (i : I) (j : Fin 19) :=
  (B i j).val.rep n

lemma readback_eval (B : I → Fin 19 → scalars l c) (g : Fin 19 → I)
    (v : ℕ → I → ℕ) (i : I) :
    liftQ u (fun n => ∑ j,readback B n i j * (v n (g j):ℚ))=
      ∑ j,B i j • variableAt u (fun n => v n (g j)) := by
  let f := fun j => fun n => readback B n i j * (v n (g j):ℚ)
  rw [show (fun i => ∑ t,f t i)=(∑ t,f t) from funext fun i => (Finset.sum_apply i univ f).symm,
    map_sum]
  apply sum_congr rfl
  intro t _
  change liftQ u ((B i t).val.rep * (fun n => (v n (g t):ℚ)))=_
  rw [map_mul]
  simp only [liftQ,mk_rep]
  rfl

#print axioms dimension
#print axioms in_space
#print axioms readback_eval
end
end SigmaSurfaceRank
