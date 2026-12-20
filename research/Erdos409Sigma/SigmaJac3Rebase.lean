import SigmaJac3Cofactors

/-! Change one coordinate in a commuting pair of partial derivatives. -/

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


abbrev first (P : Partial l) (y : U u) : Partial l := (P y)⁻¹ • P
abbrev second (P Q : Partial l) (y : U u) : Partial l := Q - Q y • first P y

lemma first_at (P : Partial l) (y x : U u) : first P y x=(P y)⁻¹*P x := by
  rw [first,Derivation.smul_apply,smul_eq_mul]

lemma second_at (P Q : Partial l) (y x : U u) : second P Q y x=Q x-Q y*first P y x := by
  rw [second,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]

set_option maxHeartbeats 500000 in
lemma commute {P Q : Partial l} (co : Function.Commute P Q) (n : P y≠0) :
    Function.Commute (first P y) (second P Q y) := by
  intro x
  simp only [first_at,second_at,map_sub,Derivation.leibniz,Derivation.leibniz_inv,
    smul_eq_mul,co x,co y]
  field_simp
  ring

lemma change {P Q : Partial l} (n : P y≠0) (x w : U u) :
    P y*(first P y x*second P Q y w-second P Q y x*first P y w) =
      P x*Q w-Q x*P w := by
  simp only [first_at,second_at]
  field_simp
  ring

#print axioms first_at
#print axioms second_at
#print axioms commute
#print axioms change
end
end SigmaJac3
