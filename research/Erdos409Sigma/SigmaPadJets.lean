import SigmaPadMap

/-! Lift a residue-field jet system and preserve every listed dependence. -/

namespace SigmaPad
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
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes
open SigmaProbes (lift sample form combine compose tables equation tensor)
open SigmaCoarse SigmaPeak
open SigmaShift (line row)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {x y z : U u} {a b c : ℕ → ℚ} {j k : ℕ → ℕ}
variable {I : Type} [Fintype I] {Z : I → U u}
variable {V : ℕ → (I → ℚ) → Prop} {m n : ℕ} {Y : I → A p l}
variable {E D H : ℕ → I → ℚ} {J : ℕ → I → A p l} {F : SigmaJets.System (K p l)}

def Jets (Y : I → A p l) (F : SigmaJets.System (K p l)) (J : ℕ → I → A p l) :=
  J 0=Y ∧ ∀ n i,res p l (J n i)=F.eval n (line Y i)

omit [Fintype I] in
lemma jets (Y : I → A p l) (F : SigmaJets.System (K p l)) : ∃ J,Jets Y F J := by
  choose g t using (fun x : L p l => IsLocalRing.residue_surjective x)
  let J n i := if n=0 then Y i else g (F.eval n (line Y i))
  refine ⟨J,by simp [J],?_⟩
  intro n i
  by_cases h : n=0
  · rw [h,F.start]; rfl
  simp only [J,ite_eq_right h,t]

theorem jets_rel (J : ℕ → I → A p l) (v : Jets Y F J)
    (b : I → A p l) (t : ∀ i,(b i).val∈Tables l)
    (h : form (row b) (row Y)=0) (n : ℕ) :
    res p l (form b (J n))=0 := by
  have a : form b Y=0 := Subtype.ext ((SigmaShift.lift_form b).trans h)
  have k : F.eval n 0=0 := by
    have e := F.add n 0 0
    simp only [zero_add,left_eq_add] at e
    simpa using e
  have e := congrArg (F.eval n) (congrArg (res p l) a)
  simp only [form,map_sum,map_mul,map_zero,k,SigmaJets.System.sum] at e
  have d (i) : F.eval n (res p l (b i)*res p l (Y i))=
      res p l (b i)*F.eval n (line Y i) :=
    F.scale n ⟨_,inside (x:=b i) (t i)⟩ _
  simpa only [form,map_sum,map_mul,v.2,d] using e

#print axioms jets
#print axioms jets_rel
end
end SigmaPad
