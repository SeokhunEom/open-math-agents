import SigmaStackSamples

/-! Lift varying elements and their eventual properties to the single ultrafilter. -/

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
variable (p : Stack u v)
include p

def mix (v : Ultrafilter ℕ) (f : ℕ → U u) : U v :=
  liftQ v (gather fun j => (f j).rep)

lemma Stack.mix_mk (r : ℕ → ℕ → ℚ) :
    mix v (fun j => liftQ u (r j))=liftQ v (gather r) := by
  apply mk_eq_mk.mpr
  exact p.large fun j => eventually_rep_mk u (r j)

lemma Stack.test (P : ℕ → ℚ → Prop) (f : ℕ → U u)
    (h : ∀ᶠ j in atTop,∀ᶠ i in u,P (Nat.pair j i) ((f j).rep i)) :
    ∀ᶠ n in v,P n ((mix v f).rep n) := by
  have q : ∀ᶠ n in v,P n (gather (fun j => (f j).rep) n) := by
    apply p
    simpa only [gather_pair] using h
  filter_upwards [q,eventually_rep_mk v (gather fun j => (f j).rep)] with i h e
  change P i ((liftQ v (gather fun j => (f j).rep)).rep i)
  rwa [e]

lemma Stack.different (h : ∀ j,f j ≠ g j) : mix v f ≠ mix v g := by
  intro e
  have d (j) : ∀ᶠ i in u,(f j).rep i≠(g j).rep i :=
    Ultrafilter.eventually_not.mpr (fun v => h j
      ((mk_rep _).symm.trans ((mk_eq_mk.mpr v).trans (mk_rep _))))
  have w := mk_eq_mk.mp e
  obtain ⟨i,k,b⟩ := (w.and (p.large d)).exists
  exact b k

#print axioms Stack.mix_mk
#print axioms Stack.test
#print axioms Stack.different
end
end SigmaStack
