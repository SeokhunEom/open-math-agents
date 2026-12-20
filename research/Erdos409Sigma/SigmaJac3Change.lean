import SigmaJac3Dual
import SigmaJac3Slopes

/-! Derivatives on both successive images of the first input. -/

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


lemma Context.db : D 0 (variableAt u b) = phi (variableAt u q)/variableAt u r^2 := by
  have w := SigmaThird.chain_rule (D 0) h.step (by simp [h.dq])
  rw [h.da,ite_eq_left rfl,one_mul,h.fixed,mul_zero,add_zero] at w
  rw [eq_div_iff (pow_ne_zero _ h.nr),w]
  ring

lemma Context.dlast : D 0 (quad u c z) =
    phi (variableAt u q)*phi (variableAt u r)/variableAt u r^2 := by
  have w := SigmaThird.chain_rule (D 0) h.later h.fixed
  rw [h.db] at w
  rw [quad,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  rw [←div_mul_eq_mul_div,w]
  norm_num
  ring

lemma Context.det (e : Y=jac r z D X) (m : Mode) :
    cube D (plot u (table a q t b c z X) m)=dets u (data q r z Y) m := by
  rw [lift_stage]
  cases m with
  | base => rw [firsts,h.first,h.da,ite_eq_left rfl,lift_base]
  | middle => rw [firsts,h.first,h.db,lift_middle]
  | last => rw [firsts,h.first,h.dlast,lift_last]
  | probe => rw [firsts,lift_probe,e,jac,mul_div_cancel_left₀ _ h.nv]

#print axioms Context.db
#print axioms Context.dlast
#print axioms Context.det
end
end SigmaJac3
