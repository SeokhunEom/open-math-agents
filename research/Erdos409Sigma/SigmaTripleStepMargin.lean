import SigmaJac3Independence
import SigmaJac3Motion
import SigmaJac3Scale

/-! Recover a strict margin for three transitions at quartic height. -/

namespace SigmaTripleStep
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
open SigmaTables (atIndex record)
open SigmaSieve (Chain)
open SigmaCofactor (shift start forward)
open SigmaJac3 (triple Context bracket ok ahead)
variable {A R : ℕ → ℕ → ℕ} {m j : ℕ}


def Cap (u : Ultrafilter ℕ) (N a q : ℕ → ℕ) :=
  Tiny u (rate N) (fun i => rate a i+2*rate q i-4*rate N i)

def Free (l : Tendsto N u atTop) (a q r : ℕ → ℕ) :=
  AlgebraicIndependent (constants l) (coords u (triple a q r))

lemma Cap.square (m : Cap u N a q) (l : Tendsto N u atTop)
    (pa : ∀ᶠ i in u,0<a i) (pq : ∀ᶠ i in u,0<q i) :
    ∀ᶠ i in u,(a i*q i^2)^2≤N i^9 := by
  filter_upwards [pa,pq,m (1/2) (by norm_num),l.eventually (eventually_gt_atTop 0)]
    with i v w e p
  have t : (((a i*q i^2)^2:ℕ):ℝ) ≤ ((N i^9:ℕ):ℝ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    push_cast
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow]
    unfold rate at e
    norm_num
    linarith
  exact_mod_cast t

lemma margin (l : Tendsto N u atTop) (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (h : Cap u N (atIndex A 0) (atIndex R 0)) :
    ∀ᶠ i in u,SigmaSaving.Margin 3 2 (N i) (R i) (A i) := by
  have t := h.square l (s.mono fun _ i => (i.1 0 (by decide)).1.pos)
    (s.mono fun _ i => (i.1 0 (by decide)).2.1.pos)
  filter_upwards [s,t,l.eventually (eventually_ge_atTop 256)] with i e p b
  apply SigmaSaving.range_margin (SigmaSaving.chain_run (by decide) b e)
  exact (Nat.mul_le_mul_right _ p).trans_eq (pow_succ (N i) 9).symm

#print axioms Cap.square
#print axioms margin
end
end SigmaTripleStep
