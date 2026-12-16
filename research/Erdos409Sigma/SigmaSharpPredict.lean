import SigmaSharpOperations

/-! The third square prime can be recovered from the initial pair and the second square prime. -/

namespace SigmaSharp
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
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {k m n d j : ℕ}
open SigmaTables (Broad plain constants atIndex)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {x y : U u}

lemma readable (h : x ∈ triple l a q r) : Available u N a q r x := by
  induction h using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact proj 0
    · exact proj 1
    exact proj 2
  | algebraMap y =>
    have b := scalar (a:=a) (q:=q) (r:=r) y.val.rep
      (mem_lookup.mp (SigmaTables.mem_constants.mp y.property).2)
    unfold liftQ at b
    rw [mk_rep] at b
    exact b
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | inv _ _ a => exact a.inv

def Predicts (F : Rule) (a q r z : ℕ) :=
  Gives F (args a q r) z

theorem predict (l : Tendsto N u atTop)
    (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i)) (d : Broad u N (start R A 0))
    (n : ∀ j≤2,narrow u N A R j) :
    ∃ (m : ℕ) (f : ℕ → Rule),Small u N plain f ∧
      ∀ᶠ i in u,Fits m (f i) ∧ Predicts (f i) (A i 0) (R i 0) (R i 1) (R i 2) := by
  obtain ⟨m,f,p,b,e,h⟩ := readable (rational l s d n)
  refine ⟨m,f,b,?_⟩
  filter_upwards [h,mk_eq_mk.mp e] with i u v
  rw [v] at u
  exact u

#print axioms readable
#print axioms predict
end
end SigmaSharp
