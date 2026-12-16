import SigmaSurfaceRankBoost

/-! The two base coordinates and eighteen observations including one cannot be linearly independent. -/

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

lemma boost_mem (x₀ : variableAt u x∈belongs l a q)
    (v : ∀ j,variableAt u (L j)∈belongs l a q) (f : Slopes k₀ → ℕ) (b : Bool) :
    variableAt u (boost x L f b)∈belongs l a q := by
  rw [boost_value]
  exact add_mem x₀ (sum_mem fun i _ => mul_mem (v _) (IntermediateField.natCast_mem _ _))

theorem nineteen (g : Room l a q) (s : AlgebraicIndependent (constants l) (pair u a q))
    (v : ∀ j,variableAt u (L j)∈belongs l a q) (h : ∀ j,near u N (L j))
    (e : variableAt u (L k₀)=1) :
    ¬LinearIndependent (constants l) (tuple (fun j => variableAt u (L j)) (pair u a q)) := by
  intro t
  have c : SigmaProjection.Closed (constants l) (U u) :=
    fun _ => SigmaTables.from_alg
  obtain ⟨n,r⟩ := SigmaProjection.projection s c t v e (1050+1)
  have x := boost_mem (x:=a) (SigmaSharp.source_mem l a q true) v n true
  have y := boost_mem (x:=q) (SigmaSharp.source_mem l a q false) v n false
  have w : ∀ᶠ i in u,∀ j,L j i ≤ base (N i)^1050 :=
    eventually_all.mpr fun j => height_bound l (h j)
  apply layers g x y v (boost_bound l g.1 h n true) (boost_bound l g.2.1 h n false) w
  convert! r using 1
  funext j
  simp only [array,boost_value,SigmaProjection.mon]
  rfl

#print axioms boost_mem
#print axioms nineteen
end
end SigmaSurfaceRank
