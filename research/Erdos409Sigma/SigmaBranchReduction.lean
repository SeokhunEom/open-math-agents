import SigmaBranchDegrees

/-! An integral calculus for congruences along a varying prime. -/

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

lemma zeroAt.zero : zeroAt u r 0 := ⟨0,zero_mem _,(mul_zero _).symm⟩

lemma zeroAt.total {y : I → U u} (s : ∀ i,zeroAt u r (y i)) :
    zeroAt u r (∑ i,y i) := by
  choose f m e using fun i => s i
  refine ⟨∑ i,f i,sum_mem (fun i _ => m i),?_⟩
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => e i

lemma zeroAt.pow (h : zeroAt u r (x-1)) (v : x∈place u r) (j : ℕ) :
    zeroAt u r (x^j-1) := by
  induction j with
  | zero => rw [pow_zero,sub_self];exact zeroAt.zero
  | succ j p =>
    convert (p.mul v).add h using 1
    ring

lemma at_one (f : Window a q r b P Q) :
    zeroAt u r ((variableAt u a+1)*Φ (variableAt u q)-1) := by
  refine ⟨_,mul_mem (nat_place u r b) (nat_place u r r),?_⟩
  rw [Φ,←SigmaBracketBound.step f.step]
  ring

def term (A q : K) (j : Normal n) := A^left j * q^right j

lemma term_mem (u : Ultrafilter ℕ) (a q r : ℕ → ℕ) (j : Normal n) :
    term (variableAt u a+1) (variableAt u q) j∈place u r :=
  mul_mem (pow_mem (add_mem (nat_place u r a) (one_mem _)) _) (pow_mem (nat_place u r q) _)

lemma norm_mem (u : Ultrafilter ℕ) (q r : ℕ → ℕ) :
    Φ (variableAt u q)∈place u r :=
  add_mem (add_mem (pow_mem (nat_place u r q) _) (nat_place u r q)) (one_mem _)

#print axioms zeroAt.total
#print axioms zeroAt.pow
#print axioms at_one
#print axioms term_mem
#print axioms norm_mem
end
end SigmaBranch
