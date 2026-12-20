import SigmaJac3Slice

/-! Express the fourth base as a nonzero normalized derivative of the third. -/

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


variable {M T : ℕ → ℕ}
variable (h : Context a q r b r c z D)
include h


theorem Context.motion (co : Function.Commute (D 0) (D 1))
    (mz : variableAt u z∈field l (triple a q r))
    (nxt : ∀ᶠ i in u,Step (N i) (z i) (c i) (M i) (T i))
    (m : ∀ᶠ i in u,M i%3=2) (mn : variableAt u M∈field l (triple a q r)) :
    ∃ s∈Base l,s≠0 ∧ phi (variableAt u q)*ahead D b (variableAt u z)=
      s*variableAt u z*variableAt u M := by
  have n := prime_nz (nxt.mono fun _ i => i.dst.qp)
  have i := div_mem (advance nxt (h.oc mz).1 mz) (pow_mem mn 2)
  rw [quad,mul_div_cancel_right₀ _ (pow_ne_zero _ n)] at i
  apply (h.slice co mz).ratio nxt mn i h.mb m h.sc
  rw [h.align]
  exact (h.scale h.ob ⟨mz,nat_mem l _⟩ ot h.sb h.za.2 h.ra.2 (by norm_num)).up (by norm_num)

#print axioms Context.motion
end
end SigmaJac3
