import SigmaBranchGenerators

/-! Undo the shift in the first coordinate for every monomial of total degree at most three. -/

namespace SigmaBranch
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
open SigmaSharp
open SigmaTables (Broad plain constants axes Partial Surface input atIndex listed allowed ringAt jac)
open SigmaThreeMin (Step)
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N a q b r z c m : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y w t : U u} {P Q D : Partial l} {i k n d : ℕ}
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}
open MvPolynomial SigmaPlace

lemma shifted (i j k : ℕ) (h : i+j+k≤3) :
    (X₀+1)^i * X₁^j * X₂^k ∈ space := by
  by_cases v : k=0
  · rw [v,pow_zero,mul_one]
    by_cases t : i=0 ∨ j≤1
    · exact front i j (by omega) (by omega) t
    rw [show i=1 by omega,show j=2 by omega,pow_one]
    exact exceptional
  by_cases w : k=1
  · rw [w,pow_one,mul_comm]
    exact SigmaBranch.next i j (by omega) (by omega) (by omega)
  have a : X₂^2 ∈ space := last 4
  have b : X₂^2*X₀∈space := last 1
  have c : X₂^2*X₁∈space := last 2
  have d : X₂^3∈space := last 3
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · rcases (show i=0 ∧ j=0 ∨ i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simpa using a
    · simpa [mul_comm] using c
    convert add_mem b a using 1
    ring
  rw [show i=0 by omega,show j=0 by omega]
  simpa using d

lemma ordinary (i j k : ℕ) (h : i+j+k≤3) :
    X₀^i*X₁^j*X₂^k∈space := by
  have a := shifted 0 j k (by omega)
  have v := shifted i j k h
  have p : i≤3 := by omega
  interval_cases i
  · simpa using a
  · convert sub_mem v a using 1
    ring
  · have t := shifted 1 j k (by omega)
    convert add_mem (sub_mem v (add_mem t t)) a using 1
    ring
  have t := shifted 1 j k (by omega)
  have s := shifted 2 j k (by omega)
  convert sub_mem (add_mem (sub_mem v (add_mem (add_mem s s) s))
    (add_mem (add_mem t t) t)) a using 1
  ring

#print axioms shifted
#print axioms ordinary
end
end SigmaBranch
