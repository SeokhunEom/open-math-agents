import SigmaPlaneDetTogether

/-! Choose the packet with common polynomial equations and residues. -/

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

abbrev Label (ι : Type) := (ℕ × SigmaCertificates.Key) × (ι → Family 2) × (ι → ℕ)

def label (F : Charts u N a q W) (p : ℕ → ℕ) (i : ℕ) : Label ι :=
  ((N i,key p a q i),(fun j => (F j).P i),(fun j => W i j%p i))

omit [DecidableEq ι] in
lemma short (F : Charts u N a q W) (h : ∀ᶠ i in u,(p i).Prime ∧ Ready F i (p i)) :
    Small u N (key p a q) (label F p) := by
  have a₁ := table u N (key p a q) (fun n j => (n,j))
  have a₂ : Small u N (key p a q) (fun i j => (F j).P i) :=
    SigmaLookup.tuple (fun j => SigmaCertificates.forget (F j).few _)
  have a₃ : Small u N (key p a q) (fun i j => W i j%p i) :=
    SigmaLookup.tuple (fun j => (F j).known (h.mono fun _ k => k.1)
      (h.mono fun _ k => k.2 j))
  exact a₁.pair (a₂.pair a₃)

abbrev ints (W : ℕ → ι → ℕ) := fun i j => (W i j:ℤ)

abbrev columns (u : Ultrafilter ℕ) (W : ℕ → ι → ℕ) :=
  fun j => variableAt u (fun i => W i j)

lemma packed (F : Charts u N a q W) (g : Survives l a q p)
    (b : ∀ j,columns u W j∈belongs l a q)
    (v : LinearIndependent (constants l) (columns u W))
    (h : ∀ᶠ i in u,(p i).Prime ∧ Ready F i (p i))
    {T : ℕ → Prop} (e : ∀ᶠ i in u,T i) :
    ∃ f : ι → ℕ,(∀ j,T (f j)) ∧ (∀ j k,label F p (f j)=label F p (f k)) ∧
      (Matrix.of fun i j => ints W (f i) j).det≠0 := by
  have u₁ : LinearIndependent (lookup l (key p a q)) (columns u W) :=
    SigmaTables.transport (z:=pair u a q) g (fun i => mem_acl.mp (b i)) v
  have w : columnZ u (ints W)=columns u W := by
    funext i
    exact SigmaCertificates.input (fun j => W j i)
  rw [←w] at u₁
  exact packet u₁ (short F h) e

#print axioms short
#print axioms packed
end
end SigmaPlaneDet
