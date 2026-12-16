import SigmaSharpLossless

/-! The ratio of consecutive normalized area forms lies in the constant field. -/

namespace SigmaSharp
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
open SigmaDouble
open SigmaTables (Broad plain coords input)
open SigmaLookup (Small)
open SigmaPaint (Sparse)
variable {u v : Ultrafilter ℕ} {N a q : ℕ → ℕ} {l : Tendsto N u atTop}
variable {J : Type} {c : ℕ → J} {k K d : ℕ}
open SigmaUltralog (Z)
open SigmaTables (constants Partial Surface)
open SigmaGenericPair (pair)
open SigmaThreeMin (Step)
variable {b r : ℕ → ℕ} {T : Set (U u)} {X Y : U u} {A I : Type} {s : ℕ → A → ℕ}
variable {f : ℕ → ℕ} {t : ℕ → Sample} {P Q : Partial l}
variable {W : U u} {ε : ℝ}
open SigmaOrbit (boundedHeight)
open SigmaTables (atIndex)
variable {B : ℕ → ℝ}
open ArithmeticJacobian SigmaSum
open SigmaExcess (den_eq split_height)
open SigmaJacobianPlane (coord eval_coord)
open SigmaTables (axes jac)
variable {s₁ z c : ℕ → ℕ}
variable {m n : ℕ → ℕ}

lemma Walk.constant_factor (e : Walk a q r b z c P Q) :
    factor P Q r b z ∈ constants l := by
  by_cases p : area P Q r b r=0
  · rw [factor,p,zero_div]
    exact zero_mem _
  apply e.small e.factor_mem
  filter_upwards [e.toPatch.estimates e.b_mem e.next p,e.room',e.no_loss,
    e.represent,e.step',(rate_top l).eventually (eventually_gt_atTop 0),
    mk_ne_zero.mp (show liftQ u (area P Q r b r).rep≠0 by rwa [mk_rep])] with i s t d g v w n
  have h := divide_num g.1 d v.dst.qp.pos n
  change log ((factor P Q r b z).rep i).num.natAbs =
    log ((area P Q r b r).rep i).num.natAbs-rate z i at h
  rw [height_log,d]
  rcases le_total ((factor P Q r b z).rep i).num.natAbs ((area P Q r b r).rep i).den with a|a
  · rw [max_eq_right a]
    exact s.1
  rw [max_eq_left a]
  linarith only [s.2,t,h,w]

#print axioms Walk.constant_factor
end
end SigmaSharp
