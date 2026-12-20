import SigmaPadPrecision

/-! Use one subpower bound for any fixed finite collection of samples. -/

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

lemma envelope (l : Tendsto N u atTop) (p : ℕ) [Fact p.Prime]
    (E : ℕ → I → ℚ) (h : ∀ i,lift u E i∈A p l) :
    ∃ j,Light p u N j ∧ ∀ᶠ i in u,Box p (E i) ((p:ℚ)^j i) := by
  choose t s v using fun i => (mkA (p:=p) l (fun r => E r i)).mp (h i)
  have f (B : Finset I) : Light p u N (∑ a∈B,t a) := by
    induction B using Finset.induction_on with
    | empty => rw [sum_empty]; exact Light.zero p l
    | @insert i B a ih => rw [sum_insert a]; exact (s i).add ih
  refine ⟨_,f univ,?_⟩
  filter_upwards [eventually_all.mpr v] with i g
  intro a
  rw [Finset.sum_apply]
  exact (g a).trans (pow_le_pow_right₀ (SigmaCoarse.one_le p)
    (single_le_sum (f:=fun a => t a i) (fun _ _ => Nat.zero_le _) (mem_univ a)))

omit [Fintype I] in
lemma larger {f : I → ℚ} (h : Box p f ((p:ℚ)^n)) {t : ℕ} (e : n≤ t) :
    Box p f ((p:ℚ)^t) :=
  fun i => (h i).trans (pow_le_pow_right₀ (SigmaCoarse.one_le p) e)

#print axioms envelope
#print axioms larger
end
end SigmaPad
