import SigmaSurfaceDegreeMinimal

/-! Minimal equations are irreducible and every nonzero partial derivative is nonzero at the sample. -/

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

lemma Minimal.irreducible (m : Minimal u a q r f) :
    ∀ᶠ i in u,Irreducible (f i) := by
  choose! A B e b d t v using factors
  have x := Ultrafilter.eventually_not.mpr (m.2 A)
  have y := Ultrafilter.eventually_not.mpr (m.2 B)
  filter_upwards [x,y,m.1] with i u v₀ h
  by_contra w
  have n : ¬IsUnit (f i) :=
    fun j => (j.map (MvPolynomial.eval (inputAt (a i) (q i) (r i)))).ne_zero h.2.2
  have k := h.2.1
  have j := h.2.2
  rw [e _ k n w,map_mul,mul_eq_zero] at j
  exact j.elim (fun z => u ⟨t _ k n w,b _ k n w,z⟩)
    (fun z => v₀ ⟨v _ k n w,d _ k n w,z⟩)

def smooth (p : Form) (x : Fin 3 → ℚ) :=
  ∀ j,MvPolynomial.pderiv j p≠0 → MvPolynomial.eval x (MvPolynomial.pderiv j p) ≠ 0

lemma Minimal.smooth (m : Minimal u a q r f) :
    ∀ᶠ i in u,smooth (f i) (inputAt (a i) (q i) (r i)) := by
  unfold SigmaSurfaceDegree.smooth
  rw [eventually_all]
  intro j
  filter_upwards [Ultrafilter.eventually_not.mpr (m.2 (MvPolynomial.pderiv j))] with i h n e
  exact h ⟨SigmaResidueTest.degree _ _ n,n,e⟩

#print axioms Minimal.irreducible
#print axioms Minimal.smooth
end
end SigmaSurfaceDegree
