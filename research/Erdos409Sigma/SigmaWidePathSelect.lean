import SigmaCorrespondenceCoding

/-! A bounded list of level-specific witnesses has a fixed index along the ultrafilter. -/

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

lemma list [Inhabited I] (s : Finset I) (h : s.card ≤ n) :
    ∃ w : Fin n → I,∀ x∈s,∃ j,w j=x := by
  let v := s.equivFin
  let w (j : Fin n) := if b : j.val < s.card then (v.symm ⟨j.val,b⟩).val else default
  refine ⟨w,?_⟩
  intro x e
  let y : s := ⟨x,e⟩
  refine ⟨⟨(v y).val,(v y).isLt.trans_le h⟩,?_⟩
  simp [w,(v y).isLt,y]

lemma select [Inhabited I] (R : ℕ → Finset ℕ → Finset I → Prop) (h : ∀ᶠ n in atTop,∃ E : Finset ℕ,∃ V : Finset I,
    E.card^(k+1) ≤ n^k ∧ V.card ≤ m ∧ R n E V) :
    ∃ (E : ℕ → Finset ℕ) (w : Fin m → ℕ → I), (∀ᶠ n in atTop,(E n).card^(k+1) ≤ n^k) ∧
      ∀ᶠ n in atTop,∃ V,R n (E n) V ∧ ∀ x∈V,∃ j,w j n=x := by
  have e (n : ℕ) : ∃ E : Finset ℕ,∃ w : Fin m → I,(∃ D : Finset ℕ,∃ V : Finset I,
      D.card^(k+1) ≤ n^k ∧ V.card ≤ m ∧ R n D V) →
      E.card^(k+1) ≤ n^k ∧ ∃ V,R n E V ∧ ∀ x∈V,∃ j,w j=x := by
    by_cases a : ∃ D : Finset ℕ,∃ V : Finset I,D.card^(k+1) ≤ n^k ∧ V.card ≤ m ∧ R n D V
    · obtain ⟨E,V,c,b,s⟩ := a
      obtain ⟨w,t⟩ := list V b
      exact ⟨E,w,fun _ => ⟨c,V,s,t⟩⟩
    exact ⟨∅,default,fun x => (a x).elim⟩
  choose E w g using e
  exact ⟨E,fun j n => w n j,h.mono fun n a => (g n a).1,h.mono fun n a => (g n a).2⟩

#print axioms list
#print axioms select
end
end SigmaWidePath
