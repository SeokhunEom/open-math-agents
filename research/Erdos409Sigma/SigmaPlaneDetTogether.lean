import SigmaPlaneDetPacket

/-! Choose one prime for an arbitrary finite family of integral observations. -/

namespace SigmaPlaneDet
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
open Matrix
open SigmaCertificates (Constraint survive)
open SigmaCertificates (Good Chart key Survives args floorP base integral height_bound)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ℕ → ι → ℕ} {v : ℕ → K}

omit [DecidableEq ι] in
lemma many (l : Tendsto N u atTop) (T : ι → ℕ → ℕ → Prop)
    (f : ∀ j,Constraint u N (T j)) : Constraint u N (fun i p => ∀ j,T j i p) := by
  have v (S : Finset ι) : Constraint u N (fun i p => ∀ j∈S,T j i p) := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1,?_⟩
      filter_upwards [l.eventually (eventually_ge_atTop 1)] with i h
      exact ⟨1,by decide,by simpa only [pow_one] using h,by simp⟩
    | @insert j s _ ih =>
      obtain ⟨k,m⟩ := (f j).and ih
      refine ⟨k,?_⟩
      filter_upwards [m] with i h
      obtain ⟨b,r,e,g⟩ := h
      refine ⟨b,r,e,?_⟩
      intro p n t w
      rcases mem_insert.mp w with rfl|w
      · exact (g p n).1
      exact (g p n).2 _ w
  simpa only [mem_univ,forall_const] using v univ

abbrev Charts (u : Ultrafilter ℕ) (N a q : ℕ → ℕ) (W : ℕ → ι → ℕ) :=
  ∀ j,Chart u N a q (fun i => W i j)

def Ready (F : Charts u N a q W) (i p : ℕ) :=
  ∀ j,Good ((F j).P i) p (a i) (q i) (W i j)

omit [DecidableEq ι] in
lemma all_ready (l : Tendsto N u atTop) (F : Charts u N a q W) :
    Constraint u N (Ready F) :=
  many l (fun j i p => Good ((F j).P i) p (a i) (q i) (W i j)) (fun j => (F j).constraint)

#print axioms many
#print axioms all_ready
end
end SigmaPlaneDet
