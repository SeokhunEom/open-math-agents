import SigmaBranchCollection

/-! Twenty cubic monomials can be tested using the two layers and the five terminal entries. -/

namespace SigmaBranch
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace

abbrev Form := MvPolynomial (Fin 3) ℚ
abbrev X₀ : Form := X 0
abbrev X₁ : Form := X 1
abbrev X₂ : Form := X 2

def initial (j : Normal 3) : Form := (X₀+1)^left j * X₁^right j

def tail : Fin 5 → Form :=
  ![(X₀+1)*Φ X₁-1,X₂^2*X₀,X₂^2*X₁,X₂^3,X₂^2]

def generators : Label 3 → Form :=
  Sum.elim initial (Sum.elim (fun j => X₂*initial j) tail)

abbrev space := Submodule.span ℚ (Set.range generators)

lemma gen (i : Label 3) : generators i ∈ space := Submodule.subset_span (Set.mem_range_self i)

lemma front (i j : ℕ) (u : i≤3) (v : j≤3) (h : i=0 ∨ j≤1) :
    (X₀+1)^i * X₁^j ∈ space := by
  let t : Normal 3 := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
  exact gen (.inl t)

lemma next (i j : ℕ) (u : i≤3) (v : j≤3) (h : i=0 ∨ j≤1) :
    X₂*((X₀+1)^i * X₁^j) ∈ space := by
  let t : Normal 3 := ⟨(⟨i,by omega⟩,⟨j,by omega⟩),h⟩
  exact gen (.inr (.inl t))

lemma last (i : Fin 5) : tail i ∈ space := gen (.inr (.inr i))

lemma exceptional : (X₀+1)*X₁^2∈space := by
  have h : (X₀+1)*Φ X₁-1∈space := last 0
  have p : 1∈space := by simpa using front 0 0 (by decide) (by decide) (by decide)
  have q : X₀+1∈space := by simpa using front 1 0 (by decide) (by decide) (by decide)
  have r : (X₀+1)*X₁∈space := by simpa using front 1 1 (by decide) (by decide) (by decide)
  convert sub_mem (sub_mem (add_mem h p) q) r using 1
  rw [Φ]
  ring

#print axioms front
#print axioms next
#print axioms last
#print axioms exceptional
end
end SigmaBranch
