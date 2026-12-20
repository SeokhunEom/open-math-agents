import SigmaResidue3Stable

/-! The middle prime is transcendental modulo the third prime over all table constants. -/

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


variable (f : Test a q r z P)
include f

theorem Test.avoid (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u r) p/variableAt u z ∉ place u z := by
  intro s
  by_cases h : p.natDegree=0
  · rw [eq_C_of_natDegree_eq_zero h] at n s
    rw [aeval_C] at s
    have j : p.coeff 0≠0 := fun z => n (by rw [z,map_zero])
    have g : (p.coeff 0 : U u)≠0 := Subtype.coe_ne_coe.mpr j
    apply no_inverse f.prime
    change (p.coeff 0 : U u)/variableAt u z∈place u z at s
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ g] using
      mul_mem (f.constant_inv (p.coeff 0).property) s
  exact Test.avoid (derivative p) (derivative_ne_zero.mpr h) (f.derive p s)
termination_by p.natDegree
decreasing_by exact natDegree_derivative_lt h

omit f in
theorem avoid (s : ∀ᶠ i in u,Chain (N i) 3 (A i) (R i))
    (d : Broad u N (start R A 0)) (h : SigmaTripleStep.Limited u N A R 0)
    (g : SigmaTripleStep.Independent l A R 0)
    (p : Polynomial (constants l)) (n : p≠0) :
    aeval (variableAt u (atIndex R 1)) p/variableAt u (atIndex R 2) ∉
      place u (atIndex R 2) := by
  have v : ∀ᶠ i in u,Chain (N i) 2 (A i) (R i) :=
    s.mono fun _ t => ⟨fun j _ => t.1 j (by omega),fun j _ => t.2 j (by omega)⟩
  obtain ⟨D,k,_⟩ := SigmaTripleStep.context v d h g
  exact (create k (SigmaTripleStep.last s d h g)).avoid p n

#print axioms Test.avoid
#print axioms avoid
end
end SigmaResidue3
