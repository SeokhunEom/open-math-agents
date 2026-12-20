import SigmaConvert3Change

/-! A nonzero bounded-degree equation lifts over the field of all table constants. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}

abbrev Form := MvPolynomial Idx ℚ

def input (a q r z : ℕ) : Idx → ℕ
  | none => a*q^2
  | some j => ![q,r,z] j

def onForm (d : ℕ) (p : Form) (a q r z : ℕ) :=
  p∈restrictDegree Idx ℚ d ∧ p≠0 ∧ aeval (SigmaPaint.point (input a q r z)) p=0

lemma entries_eq (a q : ℕ → ℕ) : SigmaSaving.entries 3 q a = input (a 0) (q 0) (q 1) (q 2) := by
  funext i
  rcases i with _|j
  · rfl
  fin_cases j <;> rfl

variable {p : ℕ → Form}

def slot (l : Tendsto N u atTop) (p : ℕ → Form) (t : Idx →₀ ℕ) : Tables l :=
  ⟨liftQ u (fun i => (p (N i)).coeff t),on_label l plain (fun n _ => (p n).coeff t)⟩

def lift (l : Tendsto N u atTop) (p : ℕ → Form) (d : ℕ) : State (Tables l) :=
  ∑ t∈exps (Idx) d,monomial t (slot l p t)

lemma coefficient (l : Tendsto N u atTop) (p : ℕ → Form)
    {t : Idx →₀ ℕ} (h : t∈exps (Idx) d) : (lift l p d).coeff t=slot l p t := by
  change coeffAddMonoidHom t (lift l p d)=_
  rw [lift,map_sum,sum_eq_single_of_mem t h]
  · simp
  intro s _ a
  simp [a]

lemma nonzero (l : Tendsto N u atTop)
    (a : ∀ᶠ i in u,p (N i)∈restrictDegree Idx ℚ d ∧ p (N i)≠0) : lift l p d≠0 := by
  intro e
  have z : ∀ᶠ i in u,∀ t∈exps (Idx) d,(p (N i)).coeff t=0 := by
    rw [eventually_all_finset]
    intro t h
    have g := coefficient l p h
    have w : slot l p t=0 := by simpa [e] using g.symm
    exact mk_eq_zero.mp (congrArg Subtype.val w)
  obtain ⟨i,b,c⟩ := (a.and z).exists
  obtain ⟨t,h,g⟩ := witness b.1 b.2
  exact g (c t h)

#print axioms entries_eq
#print axioms coefficient
#print axioms nonzero
end
end SigmaTrack3
