import SigmaSurfaceDegreeSmaller

/-! Minimize total degree with the same information about the sample. -/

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

def drops (p y : Form) (x : Fin 3 → ℚ) :=
  y.totalDegree < p.totalDegree ∧ y≠0 ∧ MvPolynomial.eval x y=0

def Minimal (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) (f : ℕ → Form) :=
  (∀ᶠ i in u,vanishes (f i) (a i) (q i) (r i)) ∧ ∀ B : Form → Form,
    ¬∀ᶠ i in u,drops (f i) (B (f i)) (inputAt (a i) (q i) (r i))

lemma minimize (b : Known u N c f) (s : ∀ᶠ i in u,vanishes (f i) (a i) (q i) (r i)) :
    ∃ g : ℕ → Form,Known u N c g ∧ Minimal u a q r g := by
  let H := fun k : ℕ => ∃ g : ℕ → Form,Known u N c g ∧ ∀ᶠ i in u,
    (g i).totalDegree ≤ k ∧ vanishes (g i) (a i) (q i) (r i)
  have e : H 17 := ⟨f,b,s.mono fun _ v => ⟨v.1,v⟩⟩
  have t : ∃ k,H k := ⟨17,e⟩
  obtain ⟨g,w,h⟩ := Nat.find_spec t
  refine ⟨g,w,h.mono fun _ v => v.2,?_⟩
  intro B m
  obtain ⟨i,j,k⟩ := (m.and h).exists
  have y := j.1.trans_le k.1
  apply Nat.find_min t (show Nat.find t-1<Nat.find t by omega)
  refine ⟨_,w.map B,?_⟩
  filter_upwards [h,m] with i v l
  exact ⟨Nat.le_pred_of_lt (l.1.trans_le v.1),l.1.le.trans v.2.1,l.2⟩

#print axioms minimize
end
end SigmaSurfaceDegree
