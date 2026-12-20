import SigmaJac3Context

/-! The raw contribution is bounded below at quartic height. -/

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


def before (a q t r z : ℕ → ℕ) (i : ℕ) :=
  gross (a i) (q i) (t i) (r i) (z i)

variable (h : Context a q t b r c z D)
include h


lemma Context.opportunity (p : 0<ε) :
    ∀ᶠ i in u,
      (rate q i-rate N i)+(rate r i-rate N i) +
        (if t=r then rate z i-rate N i else rate r i-rate N i)
      ≤ before a q t r z i + rate N i + ε*rate N i := by
  filter_upwards [h.cap _ p,h.step,h.later] with i v m j
  have R := m.dst.qp.pos
  have Z := j.dst.qp.pos
  unfold before gross SigmaLocal3.norm
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  split
  next e => rw [e];unfold rate at *;linarith only [v]
  next e => rw [h.cases.resolve_left e];unfold rate at *;linarith only [v]

lemma Context.floors :
    ∀ᶠ i in u,rate N i ≤ rate q i ∧ rate N i ≤ rate r i ∧ rate N i ≤ rate z i := by
  filter_upwards [h.step,h.later] with i m p
  exact ⟨log_le_nat m.src.scale m.src.lq.le,log_le_nat m.src.scale m.dst.lq.le,
    log_le_nat m.src.scale p.dst.lq.le⟩

lemma Context.debit (p : 0<ε) :
    ∀ᶠ i in u,0≤before a q t r z i + rate N i + ε*rate N i := by
  filter_upwards [h.opportunity p,h.floors] with i e s
  apply le_trans _ e
  split <;> linarith only [s.1,s.2.1,s.2.2]

#print axioms Context.opportunity
#print axioms Context.floors
#print axioms Context.debit
end
end SigmaJac3
