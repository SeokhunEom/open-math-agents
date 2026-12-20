import SigmaFourthCapCost
import SigmaTallFlipAvoid

/-! Broad prime pairs below the quadratic ceiling are independent in both orientations. -/

namespace SigmaFourthCap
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
open SigmaCapacity (Window fee level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

def budget (e : ℕ) := (16*(e+24))*2

lemma independent (l : Tendsto N u atTop) (k : d < e)
    (s : ∀ᶠ i in u,SmallChain d e (N i) (A i) (T i))
    (b : Broad u N (start T A 0)) :
    Generic l (budget e) (pair u (atIndex A 0) (atIndex T 0)) := by
  by_cases t : ∀ᶠ i in u,(T i 0)^3 ≤ (N i)^5
  · apply SigmaCofactor.flipped
    apply SigmaCofactor.generic l
    apply SigmaTall.avoid (by omega : 24 ≤ e+24) b
    filter_upwards [s,t,l.eventually (eventually_gt_atTop 0)] with i c f p
    exact ⟨f,taller p k (c.2 0 (by decide)).1,SigmaSlab.two (i:=0) c.1 (by decide)⟩
  apply SigmaCofactor.generic l
  have x : Broad u N (fun i => (A i 0,T i 0)) := b.map Prod.swap (.of_forall fun _ => rfl)
  apply SigmaTallFlip.avoid l (by omega : 24 ≤ e+24) x
  filter_upwards [s,Ultrafilter.eventually_not.mpr t,l.eventually (eventually_gt_atTop 0)]
    with i c f p
  have g := (c.1.1 0 (by decide)).2.2.2.2.2.2.2
  have r : A i 0 ≤ T i 0 := by
    by_contra! y
    apply f
    exact (by rw [pow_succ'];exact Nat.mul_le_mul_right _ y.le :
      T i 0^3 ≤ A i 0*T i 0^2).trans g
  have z : A i 0^3 ≤ (N i)^5 := by
    rw [pow_succ']
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r 2)).trans g
  exact ⟨z,taller p k (c.2 0 (by decide)).2,SigmaSlab.two (i:=0) c.1 (by decide)⟩

#print axioms independent
end
end SigmaFourthCap
