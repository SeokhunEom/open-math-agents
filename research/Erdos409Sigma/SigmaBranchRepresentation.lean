import SigmaBranchMonomials

/-! Every cubic has a representation by one fixed collection of test polynomials. -/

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

lemma cubic_mem {p : Form} (h : p.totalDegree≤3) : p∈space := by
  rw [p.as_sum]
  apply sum_mem
  intro s t
  have k := (le_totalDegree t).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at k
  have e : s 0+s 1+s 2≤3 := by simpa [Fin.sum_univ_succ,add_assoc] using k
  rw [monomial_eq,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simpa [Fin.prod_univ_succ,Algebra.smul_def,X₀,X₁,X₂,mul_assoc] using!
    space.smul_mem (p.coeff s) (ordinary _ _ _ e)

def vector (p : Form) : Label 3 → ℚ :=
  if e : p∈space then ((Submodule.mem_span_range_iff_exists_fun ℚ).mp e).choose else 0

lemma represent {p : Form} (h : p.totalDegree≤3) :
    ∑ j,vector p j • generators j=p := by
  unfold vector
  rw [dite_eq_left (cubic_mem h)]
  exact ((Submodule.mem_span_range_iff_exists_fun ℚ).mp (cubic_mem h)).choose_spec

lemma nonzero {p : Form} (h : p.totalDegree≤3) (v : p≠0) : vector p≠0 := by
  intro e
  apply v
  have t := represent h
  rw [e] at t
  simpa using t.symm

#print axioms cubic_mem
#print axioms represent
#print axioms nonzero
end
end SigmaBranch
