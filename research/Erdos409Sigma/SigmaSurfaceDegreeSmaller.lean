import SigmaSurfaceDegreeRealize

/-! A reducible nonconstant equation is a product of two strictly smaller equations. -/

namespace SigmaSurfaceDegree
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
variable {a q r x y p : ℕ → ℕ}  {d k m n : ℕ} {X Y : U u}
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

variable {F : Subfield (U u)}
open SigmaLabels (Known scalars le_tables)
open SigmaFrame (firstTwo)
open SigmaTilt (Power weight)
variable {Z : Finset Power}
open MvPolynomial
open SigmaBranch (Form inputAt)
variable {f g : ℕ → Form}

lemma positive_degree {p : Form} (h : p≠0) (v : ¬IsUnit p) : 0<p.totalDegree := by
  by_contra! g
  have e := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero g)
  have c : p.coeff 0 ≠ 0 := fun s => h (e.trans ((congrArg MvPolynomial.C s).trans (map_zero _)))
  exact v (e.symm ▸ (isUnit_iff_ne_zero.mpr c).map MvPolynomial.C)

lemma factors (p : Form) (h : p≠0) (v : ¬IsUnit p) (e : ¬Irreducible p) :
    ∃ a b : Form,p=a*b ∧ a≠0 ∧ b≠0 ∧
    a.totalDegree<p.totalDegree ∧ b.totalDegree<p.totalDegree := by
  have g : ¬∀ a b,p=a*b → IsUnit a ∨ IsUnit b := fun f => e ⟨v,fun a b => f a b⟩
  push Not at g
  obtain ⟨a,b,t,x,y⟩ := g
  have s := mul_ne_zero_iff.mp (t ▸ h : a*b ≠ 0)
  refine ⟨a,b,t,s.1,s.2,?_⟩
  rw [t,MvPolynomial.totalDegree_mul_of_isDomain s.1 s.2]
  exact ⟨Nat.lt_add_of_pos_right (positive_degree s.2 y),
    Nat.lt_add_of_pos_left (positive_degree s.1 x)⟩

#print axioms positive_degree
#print axioms factors
end
end SigmaSurfaceDegree
