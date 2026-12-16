import SigmaReverseCap

/-! From one triple and the predicted output base recover the following triple. -/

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

abbrev field (F : Subfield (U u)) (A T : ℕ → ℕ → ℕ) (j : ℕ) :=
  three F (atIndex A j) (atIndex T j) (atIndex T (j+1))

lemma input (F : Subfield (U u)) (A T : ℕ → ℕ → ℕ) (j : ℕ) :
    variableAt u (atIndex T j) ∈ field F A T j :=
  subset_adjoin _ _ (by simp)

lemma output (F : Subfield (U u)) (A T : ℕ → ℕ → ℕ) (j : ℕ) :
    variableAt u (atIndex T (j+1)) ∈ field F A T j :=
  (SigmaFrame.three_mem _ _ _ _).2

lemma follows (s : ∀ᶠ i in u,Chain (N i) 4 (A i) (T i))
    (p : variableAt u (atIndex T 2)∈field F A T 0) :
    field F A T 1 ≤ field F A T 0 := by
  have y := s.mono fun i h => SigmaTables.step (show Chain (N i) 2 (A i) (T i) from
    ⟨fun j _ => h.1 j (by omega),fun j _ => h.2 j (by omega)⟩)
  have a : variableAt u (atIndex A 0)∈field F A T 0 := subset_adjoin _ _ (by simp)
  have h := input F A T 0
  have r := output F A T 0
  apply adjoin_le_iff.mpr
  intro w e
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
  rcases e with rfl|rfl|rfl
  · rw [(eq_div_iff (pow_ne_zero 2 (SigmaPlace.prime_nz (y.mono fun _ e => e.dst.qp)))).mpr
      (eq_sub_of_add_eq (SigmaBracketBound.step y))]
    exact div_mem (sub_mem (mul_mem (add_mem a (one_mem _))
      (add_mem (add_mem (pow_mem h _) h) (one_mem _))) (one_mem _)) (pow_mem r _)
  · exact r
  exact p

#print axioms input
#print axioms output
#print axioms follows
end
end SigmaReverse
