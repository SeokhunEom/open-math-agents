import SigmaSurfaceRankAdvance

/-! All the overlapping windows give the very same two-dimensional field up to algebraic closure. -/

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

lemma propagation (l : Tendsto N u atTop) (h : F≤constants l)
    (cl : ∀ x : U u,IsAlgebraic F x → x∈F)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (d : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (v : IsAlgebraic (firstTwo F (atIndex A 0) (atIndex T 0)) (variableAt u (atIndex T 1))) :
    ∀ j ≤ m,(firstTwo F (atIndex A j) (atIndex T j)).acl =
      (firstTwo F (atIndex A 0) (atIndex T 0)).acl ∧
    IsAlgebraic (firstTwo F (atIndex A j) (atIndex T j)) (variableAt u (atIndex T (j+1))) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨rfl,v⟩
  | succ j ih =>
    intro p
    have a : ∀ᶠ i in u,Chain (N i) 4 (shift A j i) (shift T j i) :=
      s.mono fun _ t => ⟨fun i _ => t.1 (j+i) (by omega),fun i _ => t.2 (j+i) (by omega)⟩
    obtain ⟨b,c⟩ := ih (by omega)
    obtain ⟨e,r⟩ := advance l h cl a (forward s d j (by omega)) (fun i _ => n (j+i) (by omega)) c
    exact ⟨e.trans b,r⟩

lemma entry_mem {a q : ℕ → ℕ} (F : Subfield (U u))
    (v : (firstTwo F x y).acl = (firstTwo F a q).acl) :
    variableAt u x ∈ (firstTwo F a q).acl ∧ variableAt u y ∈ (firstTwo F a q).acl := by
  rw [←v]
  exact ⟨le_acl _ (subset_adjoin _ _ (by simp)),le_acl _ (subset_adjoin _ _ (by simp))⟩

#print axioms propagation
#print axioms entry_mem
end
end SigmaSurfaceRank
