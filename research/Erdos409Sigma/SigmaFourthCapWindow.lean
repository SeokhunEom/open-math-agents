import SigmaFourthCapMargins
import SigmaFourthCapIndependent

/-! A differential window with positive slack from two consecutive first-prime bounds. -/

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

lemma window (l : Tendsto N u atTop) (k : d < e)
    (s : ∀ᶠ i in u,SmallChain d e (N i) (A i) (T i))
    (v : Broad u N (start T A 0)) :
    ∃ P Q : Partial l,Window (atIndex A 0) (atIndex T 0) (atIndex T 1) (atIndex A 1) P Q := by
  have h : Generic l (budget e) (pair u (atIndex A 0) (atIndex T 0)) := independent l k s v
  have g := SigmaTables.original h
  have b := SigmaSharp.pair_broad v
  have t := s.mono fun _ p => p.two
  have y := t.mono fun _ p => SigmaTables.step p
  have f : ∀ᶠ i in u,SigmaSaving.Margin 2 e (N i) (T i) (A i) := by
    filter_upwards [s,l.eventually (eventually_ge_atTop 256)] with i p r using p.margin k r
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist g
  refine ⟨P,Q,y,b,?_,ax,?_,mem_acl.mpr
    (SigmaTables.next_base (by omega : 0<e) f (SigmaTables.broad_record t b) h)⟩
  · exact h plain (by
      refine ⟨fun _ => {()},?_,by simp [plain]⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      simpa using hn)
  refine ⟨1-gap d e,?_,?_⟩
  · have c : 0 ≤ SigmaCapacity.fee e := by unfold SigmaCapacity.fee;positivity
    linarith only [room k,c]
  filter_upwards [s] with i a
  change log (A i 0)+log (T i 0)-log (T i 1) ≤ (2-(1-gap d e))*log (N i)
  linarith only [a.logarithm k]

#print axioms window
end
end SigmaFourthCap
