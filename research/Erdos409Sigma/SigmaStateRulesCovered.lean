import SigmaStateRulesPredicted

/-! Pass from a state equation at each scale to boundedly many covering rules. -/

namespace SigmaStateRules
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
variable {I J K H : Type} {V W : ℕ → Finset J}
variable {X : ℕ → I → Prop} {Y : I → K} {P : ℕ → I → J → Prop} {g : ℕ → I}

open SigmaMenus (Covers menus)
def occurs (d N : ℕ) (p : Form) (t : Row) := ∃ a q,Chain N 4 a q ∧
  (∀ j≤3,a j^9 ≤ N^10 ∧ q j^9 ≤ N^10) ∧ onForm d p (a 0) (q 0) (q 1) ∧
  ((q 0,a 0),q 1,q 2) = t

lemma coverage (d : ℕ) (B : ℕ → Form) :
    Covers (fun n => occurs d n (B n)) Prod.fst matchesRow := by
  apply menus
  intro u N g l d₀ t
  choose! A Q s b j e using fun i (p : occurs d (N i) (B (N i)) (g i)) => p
  have w : Broad u N (start Q A 0) := by
    intro h E p
    filter_upwards [d₀ h E p,t] with i r v
    exact fun y => r (by rw [Function.comp_apply,←e i v];exact y)
  have n : ∀ j≤3,narrow u N A Q j := by
    intro j hj
    exact ⟨t.mono fun i v => ⟨((s i v).1 j (by omega)).1.pos,(b i v j hj).1⟩,
      t.mono fun i v => ⟨((s i v).1 j (by omega)).2.1.pos,(b i v j hj).2⟩⟩
  have k : Small u N plain plain := table u N plain (fun _ _ => ())
  have y : SigmaLabels.Known u N plain (B ∘ N) := ⟨fun n _ => B n,.of_forall fun _ => rfl⟩
  obtain ⟨m,f,c,r⟩ := predicted l (t.mono fun i v => s i v) w n k y
    (d:=d) (t.mono fun i v => j i v)
  refine ⟨m,f,c,?_⟩
  filter_upwards [r,t] with i a v
  rw [←e i v]
  exact a

#print axioms coverage
end
end SigmaStateRules
