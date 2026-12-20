import SigmaPadJets

/-! Use the product rule to transport cubic relations to jets. -/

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

omit [Fintype I] in
theorem Jets.third (h : Jets Y F J) : Jets (tensor Y Y Y) F (cube J) := by
  constructor
  · ext i
    simp [cube,conv,h.1,SigmaProbes.tensor]
  intro n i
  change res p l (cube J n i)=F.eval n (res p l ((Y i.1)*(Y i.2.1)*(Y i.2.2)))
  simp only [cube,conv,map_sum,map_mul,h.2]
  rw [F.prod]
  exact sum_congr rfl fun _ _ => by rw [F.prod]

omit [Fintype I] in
lemma val_tri (Y : I → A p l) :
    row (tensor Y Y Y)=tensor (row Y) (row Y) (row Y) := rfl

lemma form_sample (X Y : I → A p l) :
    liftQ u (fun i => form (sample (row X) i) (sample (row Y) i))=(form X Y).val := by
  rw [←form_lift,lift_sample,lift_sample]
  exact (SigmaShift.lift_form X).symm

#print axioms Jets.third
#print axioms val_tri
#print axioms form_sample
end
end SigmaPad
