import SigmaCrossLists
import SigmaCrossWindows

/-! A broad input pair avoids moving plane equations even with highly unbalanced prime sizes. -/

namespace SigmaCross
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
open SigmaCapacity (Window level)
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

lemma SmallChain.enlarge {N : ℕ} (s : SmallChain d e N a q) :
    SmallChain (24*d) (24*e) N a q := by
  refine ⟨s.1,fun j h => ?_⟩
  have f := Nat.pow_le_pow_left (s.2 j h) 24
  unfold scope at f ⊢
  rw [←pow_mul,←pow_mul,mul_comm e 24,
    show 2*(e+d)*24=2*(24*e+24*d) by omega] at f
  exact f

lemma away (l : Tendsto N u atTop) (v : 24≤e) (w : d<e)
    (s : ∀ᶠ i in u,SmallChain d e (N i) (A i) (T i))
    (x : SigmaTables.Broad u N (start T A 0)) :
    SigmaCofactor.Away u N (atIndex T 0) (atIndex A 0) (384*e) := by
  intro n D k g
  obtain ⟨B,t⟩ := eventually_atTop.1 ((lists v w n).and k)
  choose! J E W j a b r using fun m (hm : B ≤ m) => (t m hm).1 (D m) (t m hm).2 (g m)
  have h : ∀ᶠ m in atTop,(J m).card^48 ≤ m^47 := eventually_atTop.2 ⟨B,j⟩
  have y : ∀ᶠ m in atTop,(E m).card^(32*e-1+1) ≤ m^(32*e-1) := by
    rw [show 32*e-1+1=32*e by omega]
    exact eventually_atTop.2 ⟨B,a⟩
  have z : ∀ᶠ m in atTop,(W m).card^(32*e-1+1) ≤ m^(32*e-1) := by
    rw [show 32*e-1+1=32*e by omega]
    exact eventually_atTop.2 ⟨B,b⟩
  have f : ∀ᶠ i in u,∀ j : Fin 2,start T A j i∉W (N i) :=
    eventually_all.mpr fun j => SigmaCofactor.forward (s.mono fun _ p => p.three) x
      j (by omega) _ _ z
  filter_upwards [s,l.eventually (eventually_ge_atTop B),x 47 _ h,x _ _ y,f]
    with i c u₀ p q a₀
  intro o
  rcases r (N i) u₀ (A i) (T i) c.three (fun j t => c.edge j (by omega)) o with m|m|⟨j,b,t⟩
  · exact p m
  · exact q m
  exact a₀ ⟨j,by omega⟩ t

def budget (e : ℕ) := 384*(24*e)*2

lemma independent (l : Tendsto N u atTop) (k : d<e)
    (s : ∀ᶠ i in u,SmallChain d e (N i) (A i) (T i))
    (b : SigmaTables.Broad u N (start T A 0)) :
    Generic l (budget e) (pair u (atIndex A 0) (atIndex T 0)) :=
  SigmaCofactor.flipped (SigmaCofactor.generic l (away l (by omega : 24≤24*e)
    (by omega : 24*d<24*e) (s.mono fun _ p => p.enlarge) b))

#print axioms SmallChain.enlarge
#print axioms away
#print axioms independent
end
end SigmaCross
