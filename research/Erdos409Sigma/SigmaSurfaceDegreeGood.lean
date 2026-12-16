import SigmaSurfaceDegreeSimple

/-! The chosen surface is nonsingular at the point and the cubic exclusion supplies a lower bound. -/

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

lemma nonsingular {p : Form} {a q r : ℕ} (v : vanishes p a q r)
    (s : smooth p (inputAt a q r)) :
    ∃ j,MvPolynomial.eval (inputAt a q r) (MvPolynomial.pderiv j p) ≠ 0 := by
  by_contra! h
  have e := SigmaResidueTest.constant p (fun j => Classical.byContradiction fun t => s j t (h j))
  have b := v.2.2
  conv_lhs at b => rw [e,MvPolynomial.eval_C]
  exact v.2.1 (e.trans ((congrArg MvPolynomial.C b).trans (map_zero _)))

def good (p : Form) (a q r : ℕ) :=
  Irreducible p ∧ 4 ≤ p.totalDegree ∧ p.totalDegree ≤ 17 ∧
  MvPolynomial.eval (inputAt a q r) p=0 ∧ smooth p (inputAt a q r) ∧
  ∃ j,MvPolynomial.eval (inputAt a q r) (MvPolynomial.pderiv j p) ≠ 0

theorem improve (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (T i)) (b : Broad u N (start T A 0))
    (n : ∀ j≤2,narrow u N A T j) (k : Small u N plain c)
    (h : IsAlgebraic (firstTwo (scalars l c) (atIndex A 0) (atIndex T 0))
      (variableAt u (atIndex T 1))) :
    ∃ f : ℕ → Form,Known u N c f ∧ ∀ᶠ i in u,good (f i) (A i 0) (T i 0) (T i 1) := by
  obtain ⟨Z,w,j⟩ := relations l s b n k h
  obtain ⟨_,t,p⟩ := realize w j
  obtain ⟨f,a,m⟩ := minimize t p
  have y := SigmaBranch.avoid l (SigmaRecover.district s n l) b (SigmaLabels.small_label k a)
  refine ⟨f,a,?_⟩
  filter_upwards [m.1,m.irreducible,m.smooth,Ultrafilter.eventually_not.mpr y] with i z v g e
  refine ⟨v,?_,z.1,z.2.2,g,nonsingular z g⟩
  by_contra! d
  exact e ⟨by omega,z.2⟩

#print axioms nonsingular
#print axioms improve
end
end SigmaSurfaceDegree
