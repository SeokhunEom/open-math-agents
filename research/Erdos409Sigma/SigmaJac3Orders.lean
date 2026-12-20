import SigmaJac3Input

/-! All three bases have logarithmic exponent one in a full-dimensional sample. -/

namespace SigmaJac3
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
open SigmaTables (Broad plain coords constants Partial)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
open SigmaDouble (Band fiber_packet relabel)
open ArithmeticJacobian SigmaSum
open SigmaSaving (rat)
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaVolume3 (field cube Good Dual Works Rule plot dets)
open SigmaThreeMin (Step)
open SigmaLocal3 (Valid Mode input stage slope price gross score)
open SigmaCorrespondence (phi)
open SigmaBorder (High Scale Order)
open SigmaPlace (prime_nz)
open SigmaExcess (den_eq)
variable {a q r b z c t : ℕ → ℕ} {D : Fin 3 → Partial l} {X : Fin 3 → U u}
variable {x y w Y : U u} {k K : ℕ} {ε α β γ : ℝ}


variable (h : Context a q r b r c z D)
include h


lemma Context.bounds (p : 0<ε) :
    ∀ᶠ i in u,rate q i≤(1+ε)*rate N i ∧ rate r i≤(1+ε)*rate N i ∧
      rate z i≤(1+ε)*rate N i := by
  have m : 0<ε/2 := by positivity
  filter_upwards [h.opportunity m,h.balance _ m,h.floors] with i t s f
  rw [ite_eq_left rfl] at t
  constructor
  · linarith only [s,t,f.2.1,f.2.2]
  constructor <;> linarith only [s,t,f.1,f.2.1,f.2.2]

lemma Context.order (f : ℕ → ℕ) (m : ∀ᶠ i in u,N i≤f i)
    (e : ∀ i,f i=q i ∨ f i=r i ∨ f i=z i) :
    Order u N 1 (variableAt u f) := by
  refine ⟨SigmaBorder.high_nat m (l.eventually (eventually_gt_atTop 0)),?_⟩
  intro β p
  filter_upwards [h.bounds (sub_pos.mpr p),eventually_rep_mk u (fun i => (f i:ℚ))] with i s b'
  change (variableAt u f).rep i=(f i:ℚ) at b'
  rw [b',Rat.cast_natCast]
  rw [add_sub_cancel] at s
  rcases e i with w|w|w
  · rw [w];exact s.1
  · rw [w];exact s.2.1
  rw [w];exact s.2.2

#print axioms Context.bounds
#print axioms Context.order
end
end SigmaJac3
