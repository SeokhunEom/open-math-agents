import SigmaThickMargins
import SigmaThickTrack

/-! Read any fixed number of consecutive steps on representatives of a two-sided word. -/

namespace SigmaThick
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaPlace (region Window)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)

lemma Track.run (k : ℕ) :
    ∀ᶠ i in u,Chain (N i) k (suffix t.A v i) (suffix t.Q v i) := by
  have h : ∀ᶠ i in u,∀ j∈range (k+1),SmallChain d e (N i)
      (suffix t.A (v+j) i) (suffix t.Q (v+j) i) := by
    rw [eventually_all_finset]
    exact fun j _ => t.chain _
  filter_upwards [h] with i g
  constructor
  · intro j s
    simpa only [suffix,Nat.cast_zero,add_zero] using
      (g j (mem_range.mpr (by omega))).1.1 0 (by decide)
  intro j s
  simpa only [suffix,Nat.cast_zero,add_zero,Nat.cast_add,Nat.cast_one,add_assoc,zero_add] using
    (g j (mem_range.mpr (by omega))).1.2 0 (by decide)

lemma Track.single :
    ∀ᶠ i in u,(t.A v i).Prime ∧ (t.Q v i).Prime ∧
      N i < t.A v i ∧ N i < t.Q v i ∧
      t.A v i*(t.Q v i)^2 ≤ N i^5 ∧ scope d e (N i) (t.A v i) (t.Q v i) := by
  filter_upwards [t.chain v] with i c
  obtain ⟨y,z,_,_,_,a,b,g⟩ := c.1.1 0 (by decide)
  simpa only [suffix,Nat.cast_zero,add_zero] using
    And.intro y (And.intro z (And.intro a (And.intro b (And.intro g (c.2 0 (by decide))))))

#print axioms Track.run
#print axioms Track.single
end
end SigmaThick
