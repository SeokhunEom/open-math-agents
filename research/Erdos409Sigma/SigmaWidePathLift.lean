import SigmaCorrespondenceCoding

/-! Form a polynomial over the full table field from level-dependent coefficients. -/

namespace SigmaWidePath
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
open SigmaCorrespondence (Triple Path)
open SigmaBranch (Form inputAt)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form} {f : ℕ → Rule}

abbrev Tables (l : Tendsto N u atTop) := (lookup l plain).toSubfield

lemma bound {p : Form} (s : p.totalDegree ≤ d) : p∈restrictDegree (Fin 3) ℚ d :=
  restrictTotalDegree_le_restrictDegree _ _ _ ((mem_restrictTotalDegree _ _ _).mpr s)

def slot (l : Tendsto N u atTop) (p : ℕ → Form) (t : Fin 3 →₀ ℕ) : Tables l :=
  ⟨liftQ u (fun i => (p (N i)).coeff t),on_label l plain (fun n _ => (p n).coeff t)⟩

def lift (l : Tendsto N u atTop) (p : ℕ → Form) (d : ℕ) : Triple (Tables l) :=
  ∑ t∈exps (Fin 3) d,monomial t (slot l p t)

lemma coefficient (l : Tendsto N u atTop) (p : ℕ → Form)
    {t : Fin 3 →₀ ℕ} (h : t∈exps (Fin 3) d) : (lift l p d).coeff t=slot l p t := by
  change coeffAddMonoidHom t (lift l p d)=_
  rw [lift,map_sum,sum_eq_single_of_mem t h]
  · simp
  intro s _ a
  simp [a]

lemma nonzero (l : Tendsto N u atTop)
    (a : ∀ᶠ i in u,(p (N i)).totalDegree ≤ d ∧ p (N i)≠0) : lift l p d≠0 := by
  intro e
  have z : ∀ᶠ i in u,∀ t∈exps (Fin 3) d,(p (N i)).coeff t=0 := by
    rw [eventually_all_finset]
    intro t h
    have g := coefficient l p h
    have w : slot l p t=0 := by simpa [e] using g.symm
    exact mk_eq_zero.mp (congrArg Subtype.val w)
  obtain ⟨i,b,c⟩ := (a.and z).exists
  obtain ⟨t,h,g⟩ := witness (bound b.1) b.2
  exact g (c t h)

#print axioms bound
#print axioms coefficient
#print axioms nonzero
end
end SigmaWidePath
