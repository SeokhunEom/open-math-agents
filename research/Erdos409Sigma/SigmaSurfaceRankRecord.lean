import SigmaSurfaceRankSpecialize

/-! Lift all pairs, with an extra constant coordinate, to two algebraic closures simultaneously. -/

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

abbrev Key (m : ℕ) := Option (Fin (m+1) × Bool)

def record (m : ℕ) (a q : ℕ → ℕ) : Key m → ℕ
  | none => 1
  | some (i,true) => a i.val
  | some (i,false) => q i.val

lemma embedded (l : Tendsto N u atTop) (h : F≤constants l)
    (cl : ∀ x : U u,IsAlgebraic F x → x∈F)
    (s : ∀ᶠ i in u,Chain (N i) (m+3) (A i) (T i)) (d : Broad u N (start T A 0))
    (n : ∀ j ≤ m+2,narrow u N A T j)
    (v : IsAlgebraic (firstTwo F (atIndex A 0) (atIndex T 0)) (variableAt u (atIndex T 1)))
    (i : Key m) : variableAt u (fun t => record m (A t) (T t) i) ∈
      (firstTwo F (atIndex A 0) (atIndex T 0)).acl := by
  rcases i with _|⟨j,p⟩
  · have e : variableAt u (fun _ => 1) = 1 := by simp [variableAt,liftQ];rfl
    exact e.symm ▸ one_mem _
  have e := entry_mem F (propagation l h cl s d n v j.val (by omega)).1
  cases p
  · exact e.2
  exact e.1

lemma short (l : Tendsto N u atTop) (n : ∀ j ≤ m+2,narrow u N A T j)
    (i : Key m) : near u N (fun t => record m (A t) (T t) i) := by
  rcases i with _|⟨j,p⟩
  · filter_upwards [l.eventually (eventually_ge_atTop 1)] with t k
    simpa [record] using one_le_pow₀ k (n:=10)
  cases p
  · exact (n j.val (by omega)).2
  exact (n j.val (by omega)).1

#print axioms embedded
#print axioms short
end
end SigmaSurfaceRank
