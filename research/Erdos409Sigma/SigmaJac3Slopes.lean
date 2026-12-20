import SigmaJac3Lift

/-! Read off the lifted ordinary determinants. -/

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


lemma lift_base : dets u (data q r z Y) .base=1 :=
  map_one (liftQ u)

lemma lift_middle : dets u (data q r z Y) .middle =
    phi (variableAt u q)/variableAt u r^2 := by
  have e : variableAt u (SigmaThreeMin.phi ∘ q)=phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  rw [←e,variableAt,variableAt,←map_pow,liftQ,←mk_div]
  rfl

lemma lift_last : dets u (data q r z Y) .last =
    phi (variableAt u q)*phi (variableAt u r)/variableAt u r^2 := by
  have e : variableAt u (SigmaThreeMin.phi ∘ q)=phi (variableAt u q) :=
    SigmaTwoPartials.phi_lift ..
  have f : variableAt u (SigmaThreeMin.phi ∘ r)=phi (variableAt u r) :=
    SigmaTwoPartials.phi_lift ..
  rw [←e,←f,variableAt,variableAt,variableAt,←map_pow,←map_mul,liftQ,←mk_div]
  rfl

lemma lift_probe : dets u (data q r z Y) .probe=Y/vol u r z := by
  conv_rhs => rw [←mk_rep Y,←nvol,variableAt,liftQ,←mk_div]
  rfl

#print axioms lift_base
#print axioms lift_middle
#print axioms lift_last
#print axioms lift_probe
end
end SigmaJac3
