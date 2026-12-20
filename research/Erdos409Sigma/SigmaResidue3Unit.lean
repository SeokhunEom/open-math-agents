import SigmaResidue3Tangent

/-! The tangent sends the middle base to a local unit. -/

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


lemma create (h : Context a q r b r c z D) (m : variableAt u z∈field l (triple a q r)) :
    Test a q r z (slide D r z) := by
  have p := h.later.mono fun _ i => i.dst.qp
  have k := h.later.mono fun _ i => i.dst.lq.le
  refine ⟨p,?_,m,freeze ..,?_,by rw [tangent h];exact h.residual m⟩
  · intro g
    have v : variableAt u z∈constants l := SigmaTables.read_base h.later l g
    have d (j) : D j (variableAt u z)=0 := (D j).map_algebraMap ⟨_,v⟩
    apply h.residual m
    rw [←tangent h,slide,d,d,zero_smul,zero_smul,sub_zero,smul_zero,Derivation.zero_apply,zero_div]
    exact zero_mem _
  intro x i j
  rw [tangent h]
  exact SigmaBorder.enter l p k (h.admits ⟨m,nat_mem l _⟩ SigmaJac3.oq ⟨i,j⟩)

variable (f : Test a q r z P)
include f


lemma Test.ring (h : x∈ringAt l) : x∈place u z := table_mem f.prime f.fresh h

lemma Test.constant_inv (h : x∈constants l) : x⁻¹∈place u z :=
  f.ring (SigmaTables.fixed (inv_mem h))

lemma Test.unit : P (variableAt u r)≠0 ∧ (P (variableAt u r))⁻¹∈place u z := by
  have g := f.test
  refine ⟨by intro e;rw [e,zero_div] at g;exact g (zero_mem _),?_⟩
  by_contra h
  exact g (fall_mem f.prime h (f.good _ (SigmaJac3.initial l a q r).2.2 (nat_mem l _)))

#print axioms create
#print axioms Test.ring
#print axioms Test.constant_inv
#print axioms Test.unit
end
end SigmaResidue3
