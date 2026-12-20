import SigmaFourthTranscendental

/-! Two large squared factors after a quartic state imply algebraic dependence of the inputs. -/

namespace SigmaFourth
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
open ArithmeticJacobian SigmaSum
open SigmaTables (constants plain input Surface Broad Partial axes jac ringAt)
open SigmaOrbit (piece boundedHeight)
open SigmaGenericPair (pair)
open SigmaJacobianPlane (plane plane_act)
open SigmaBracketBound (fieldAt)
variable {u : Ultrafilter ℕ} {N a q b r : ℕ → ℕ} {l : Tendsto N u atTop}
variable {P Q : Partial l} {A : Set (U u)} {X Y : U u} {H : ℕ → ℝ}

theorem size
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (r i) (b i))
    (d : Broad u N (input a q)) (g : AlgebraicIndependent (constants l) (pair u a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mq : boundedHeight l (rate N) (variableAt u q)) :
    boundedHeight l (rate N) (variableAt u r) := by
  obtain ⟨P,Q,ax,_⟩ := SigmaTables.axes_exist g
  have i := SigmaTables.arbitrary g (by
    intro b
    cases b
    · exact small_height mq
    exact small_height ma)
  have t (j : Bool) : IsAlgebraic (Surface l (pair u a q)) (pair u a q j) :=
    isAlgebraic_algebraMap (⟨_,subset_adjoin _ _ ⟨j,rfl⟩⟩ : Surface l (pair u a q))
  have e := cutoff h d i ma mq ax (.of_forall fun _ => Real.log_natCast_nonneg _)
    (t true) (t false) ma mq
  rwa [ax.norm] at e

theorem split {v w : ℕ → ℕ}
    (h : ∀ᶠ i in u,Step (N i) (q i) (a i) (v i*w i) (b i))
    (c : ∀ᶠ i in u,N i< v i ∧ N i< w i)
    (d : Broad u N (input a q))
    (ma : boundedHeight l (rate N) (variableAt u a))
    (mq : boundedHeight l (rate N) (variableAt u q)) :
    ¬AlgebraicIndependent (constants l) (pair u a q) := by
  intro g
  have s := size (r:=fun i => v i*w i) h d g ma mq
  have z := SigmaTables.room (h.mono fun _ e => e.pos) s
  obtain ⟨i,u,⟨f,k⟩,p⟩ := (z.and (c.and (l.eventually (eventually_gt_atTop 1)))).exists
  have e : N i^2 < v i*w i := by rw [sq];exact Nat.mul_lt_mul_of_lt_of_lt f k
  exact (show N i^3 < (v i*w i)^2 from calc
    _ < N i^4 := Nat.pow_lt_pow_right p (by decide)
    _ = (N i^2)^2 := by ring
    _ < _ := Nat.pow_lt_pow_left e (by decide)).not_ge u

#print axioms size
#print axioms split
end
end SigmaFourth
