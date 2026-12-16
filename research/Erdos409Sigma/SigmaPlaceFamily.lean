import SigmaPlaceDouble

/-! The monomials in the first pair remain independent alongside their multiples by the next base. -/

namespace SigmaPlace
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
open SigmaTables (exps coords)
open MvPolynomial
variable {I : Type} [Fintype I]

abbrev Powers (d : ℕ) := ↥(exps Bool d)
abbrev Index (d : ℕ) := Bool × Powers d

def mon {K : Type} [Field K] (x : Bool → K) (j : Powers d) :=
  j.val.prod (fun i n => x i ^ n)

def row {K : Type} [Field K] (x : Bool → K) (y : K) (d : ℕ) : Index d → K :=
  liftFamily y (mon x)

lemma member {x : Bool → U u} (j : Powers d) :
    mon x j ∈ Surface l x := by
  unfold mon Finsupp.prod
  exact (Surface l x).prod_mem fun i _ => pow_mem (subset_adjoin _ _ (Set.mem_range_self i)) _

lemma full_row (l : Tendsto N u atTop) (s : ∀ᶠ i in u,region (N i) (A i) (R i))
    (v : Broad u N (start R A 0)) (d : ℕ) :
    LinearIndependent (lookup l plain) (row (pair u (atIndex A 0) (atIndex R 0))
      (variableAt u (atIndex R 1)) d) := by
  let x := pair u (atIndex A 0) (atIndex R 0)
  obtain ⟨P,Q,f⟩ := window l s v
  have h : AlgebraicIndependent (constants l) x := SigmaTables.original (independent l s v)
  have t : LinearIndependent (constants l) (mon (d:=d) x) :=
    (IntermediateField.ai_iff_li_monomials.mp h).comp _ Subtype.val_injective
  have m (i : Index d) : row x (variableAt u (atIndex R 1)) d i ∈ (Surface l x).acl := by
    apply mul_mem
    · split
      · exact f.next
      exact one_mem _
    exact (Surface l x).le_acl (member i.2)
  exact SigmaTables.transport f.free (fun i => mem_acl.mp (m i))
    (extend_free t member (f.ramified (distinct s)))

#print axioms member
#print axioms full_row
end
end SigmaPlace
