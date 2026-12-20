import SigmaJac3Bands
import SigmaJac3Account

/-! All regular ternary Jacobians are regular at the quartic boundary. -/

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


variable (h : Context a q t b r c z D)
include h


theorem Context.basic (m : ∀ j,X j∈field l (triple a q t)) (d : ∀ j,X j∈regular l)
    (e : Y=jac r z D X) (n : Y≠0) :
    Y∈regular l ∧ Tiny u (rate N) (fun i => testAt a q t r z X Y i+rate N i) := by
  have z₀ (ε : ℝ) (p : 0<ε) : ∀ᶠ i in u,den (Y.rep i) ≤ 18*(ε*rate N i) ∧
      testAt a q t r z X Y i+rate N i ≤ 8*(ε*rate N i) := by
    filter_upwards [h.bands m e n p,h.debit p,tiny_cost d p] with i v f k
    obtain ⟨M,T,cop,u₀,v₀,a₁,a₂⟩ := v
    have r₁ := account k f u₀ a₁
    have r₂ := account k f v₀ a₂
    exact ⟨by linarith only [SigmaDouble.coprime cop (Y.rep i),r₁.1,r₂.1],r₁.2⟩
  constructor
  · apply mem_regular.mpr
    intro ε p
    filter_upwards [z₀ (ε/18) (by positivity)] with i t
    rw [←den_eq]
    linarith only [t.1]
  intro ε p
  filter_upwards [z₀ (ε/8) (by positivity)] with i t
  linarith only [t.2]

lemma Context.reg (m : ∀ j,X j∈field l (triple a q t)) (d : ∀ j,X j∈regular l) :
    jac r z D X∈regular l := by
  by_cases k : jac r z D X=0
  · rw [k];exact zero_mem _
  exact (h.basic m d rfl k).1

#print axioms Context.basic
#print axioms Context.reg
end
end SigmaJac3
