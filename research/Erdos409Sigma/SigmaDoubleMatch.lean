import SigmaDoubleAxes

/-! A common label makes all parameter derivatives zero and preserves the two original partial derivatives. -/

namespace SigmaDouble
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
variable {A I F E : Type} [Field F] [CharZero F] [Field E] [CharZero E]
variable {s : A → F} {d : Columns A I → Derivation ℚ F F} {a q : I → F}
variable {T : Set E} {P Q : Derivation ℚ E E} {X Y Z R : E}
variable {i j : I} {k : Fin 2} {φ : E →+* F}

def Match (s : A → F) (a q : F) (φ : E →+* F) (T : Set E) (P Q : Derivation ℚ E E) :=
  ∀ t∈T,(φ t∈Hull s ∧ P t=0 ∧ Q t=0) ∨ (φ t=a ∧ P t=1 ∧ Q t=0) ∨
    (φ t=q ∧ P t=0 ∧ Q t=1)

variable (m : Match s (a j) (q j) φ T P Q)
include m
lemma Match.mem (h : X∈closureOf T) : φ X ∈ Hull (vars s a q) := by
  apply contains φ h
  intro t e
  rcases m _ e with ⟨g,_⟩|⟨g,_⟩|⟨g,_⟩
  · exact inside s a q g
  · rw [g]
    exact initial_a _ _ _ _
  rw [g]
  exact initial_q _ _ _ _

variable (c : Coordinates (vars s a q) d)
include c

lemma Match.off (n : i≠j) (k) (h : X∈closureOf T) : along d i k (φ X)=0 := by
  apply fixed φ _ h
  intro t e
  rcases m _ e with ⟨g,_⟩|⟨g,_⟩|⟨g,_⟩
  · exact along_fixed c _ _ g
  · simp [g,along_a c,n]
  simp [g,along_q c,n]

lemma Match.axes (h : X∈closureOf T) :
    along d j 0 (φ X)=φ (P X) ∧ along d j 1 (φ X)=φ (Q X) := by
  constructor
  · apply commute φ _ _ h
    intro t ht
    rcases m _ ht with ⟨g,u,_⟩|⟨g,u,_⟩|⟨g,u,_⟩
    · rw [along_fixed c _ _ g,u,map_zero]
    · simp [g,along_a c,u]
    simp [g,along_q c,u]
  apply commute φ _ _ h
  intro t ht
  rcases m _ ht with ⟨g,_,u⟩|⟨g,_,u⟩|⟨g,_,u⟩
  · rw [along_fixed c _ _ g,u,map_zero]
  · simp [g,along_a c,u]
  simp [g,along_q c,u]

#print axioms Match.mem
#print axioms Match.off
#print axioms Match.axes
end
end SigmaDouble
