import SigmaTripleStepMotion

/-! Differentiate in the last variable while fixing the third base and the first base. -/

namespace SigmaResidue3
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
open Polynomial
open SigmaTables (ringAt)
open SigmaPlace (place no_inverse fall_mem fall_table table_mem clear_table oust table_eval)
variable {P : Partial l}


def slide (D : Fin 3 → Partial l) (r z : ℕ → ℕ) : Partial l :=
  SigmaJac3.vol u r z • (D 0 (variableAt u z) • D 2 - D 2 (variableAt u z) • D 0)

lemma freeze (D : Fin 3 → Partial l) (r z : ℕ → ℕ) :
    slide D r z (variableAt u z)=0 := by
  simp only [slide,Derivation.smul_apply,Derivation.sub_apply,smul_eq_mul]
  ring

lemma tangent (h : Context a q r b r c z D) (x : U u) :
    slide D r z x=bracket r z D (variableAt u z) (variableAt u q) x := by
  simp [slide,Derivation.smul_apply,Derivation.sub_apply,smul_eq_mul,bracket,
    SigmaJac3.jac,cube,Matrix.det_fin_three,h.dq]
  left
  ring

structure Test {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
    (a q r z : ℕ → ℕ) (P : Partial l) : Prop where
  prime : ∀ᶠ i in u,(z i).Prime
  fresh : ¬Small u N plain z
  next : variableAt u z∈field l (triple a q r)
  same : P (variableAt u z)=0
  good : ∀ x∈field l (triple a q r),x∈regular l → P x∈place u z
  test : P (variableAt u r)/variableAt u z∉place u z

#print axioms freeze
#print axioms tangent
end
end SigmaResidue3
