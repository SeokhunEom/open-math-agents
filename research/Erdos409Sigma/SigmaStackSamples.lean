import SigmaTrack3Recurrence
import SigmaBorderIndependent

/-! A single ultrafilter retains eventual facts from arbitrarily late rows of samples. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}

def Stack (u v : Ultrafilter ℕ) :=
  ∀ P : ℕ → Prop,(∀ᶠ j in atTop,∀ᶠ i in u,P (Nat.pair j i)) → ∀ᶠ n in v,P n

lemma exists_stack (u : Ultrafilter ℕ) : ∃ v,Stack u v := by
  let W := (atTop : Filter ℕ).bind fun j => Filter.map (Nat.pair j) (u : Filter ℕ)
  have h : W.NeBot := by
    rw [neBot_iff]
    intro e
    have m : ∀ᶠ _ in W,False := by rw [e];simp
    have a := eventually_bind.mp m
    obtain ⟨j,b⟩ := a.exists
    exact (eventually_map.mp b).exists.choose_spec
  obtain ⟨v,g⟩ := exists_ultrafilter_le W
  refine ⟨v,?_⟩
  intro P m
  exact (show ∀ᶠ n in W,P n from eventually_bind.mpr (m.mono fun _ h =>
    eventually_map.mpr h)).filter_mono g

def gather {I : Type} (f : ℕ → ℕ → I) (n : ℕ) := f n.unpair.1 n.unpair.2

@[simp] lemma gather_pair {I : Type} (f : ℕ → ℕ → I) (j i : ℕ) :
    gather f (Nat.pair j i)=f j i := by simp [gather]

abbrev size (N : ℕ → ℕ) := gather (fun _ => N)

variable (p : Stack u v)
include p

lemma Stack.top (l : Tendsto N u atTop) : Tendsto (size N) v atTop := by
  apply tendsto_atTop.2
  intro m
  apply p
  exact .of_forall fun _ => by simpa only [size,gather_pair] using l.eventually (eventually_ge_atTop m)

lemma Stack.large {P : ℕ → ℕ → Prop} (h : ∀ j,∀ᶠ i in u,P j i) :
    ∀ᶠ n in v,P (Nat.unpair n).1 (Nat.unpair n).2 := by
  apply p
  exact .of_forall fun j => by simpa only [Nat.unpair_pair] using h j

#print axioms exists_stack
#print axioms gather_pair
#print axioms Stack.top
#print axioms Stack.large
end
end SigmaStack
