import SigmaBranchAffine

/-! Linear independence of the four primes together with one. -/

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
open SigmaPlace
open Polynomial
variable {P₁ Q₁ : Partial l} {v g h : U u}
variable {K : Type} [Field K] {I : Type} [Fintype I]

def points (a q r b : K) : Fin 5 → K := ![b,a,q,r,1]

lemma points_mem (u : Ultrafilter ℕ) (a q r b : ℕ → ℕ) (j : Fin 5) :
    points (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u b) j∈place u r := by
  fin_cases j
  · exact nat_place u r b
  · exact nat_place u r a
  · exact nat_place u r q
  · exact nat_place u r r
  exact one_mem _

lemma point_free (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (s : ∀ᶠ i in u,(r i).Coprime (b i)) :
    LinearIndependent (constants l)
      (points (variableAt u a) (variableAt u q) (variableAt u r) (variableAt u b)) := by
  rw [Fintype.linearIndependent_iff]
  intro t h i
  have m := affine f e s (t 0) (t 1) (t 2) (t 3) (t 4) (by
    simpa [Fin.sum_univ_succ,Algebra.smul_def,points,add_assoc] using! h)
  fin_cases i
  · exact m.1
  · exact m.2.1
  · exact m.2.2.1
  · exact m.2.2.2.1
  exact m.2.2.2.2

#print axioms points_mem
#print axioms point_free
end
end SigmaBranch
