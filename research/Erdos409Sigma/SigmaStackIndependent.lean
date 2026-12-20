import SigmaStackRelative

/-! The stacked coordinates are independent if each row retains independence on short labels. -/

namespace SigmaStack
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
open SigmaLinear hiding rational
variable {u v : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (constants plain)
open SigmaWidePath (Tables)
open SigmaGenericPair (pair)
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaThreeMin (Step)
open SigmaBorder (High Scale Order)
open SigmaShortRank (pool)
variable {I J : Type} {d k m n : ℕ} {f g h : ℕ → U u} {r : ℕ → ℕ → ℚ}
variable {a q b c z w : ℕ → ℕ → ℕ}
variable {x y t : U u} {W : Submodule (constants l) (U u)}
variable (p : Stack u v)
include p

lemma Stack.generic (l : Tendsto N u atTop) {z : ℕ → I → U u}
    (h : ∀ j,SigmaLookup.Generic l k (z j)) :
    AlgebraicIndependent (Tables (p.top l)) (fun i => p.hom (fun j => z j i)) := by
  rw [IntermediateField.ai_iff_li_monomials,linearIndependent_iff_finset_linearIndependent]
  intro s
  let y := fun j (t : ↥s) => t.val.prod fun i n => z j i ^ n
  have w := p.li (k:=k) (z:=y) l (fun j c g =>
    linearIndependent_iff_finset_linearIndependent.mp
      (IntermediateField.ai_iff_li_monomials.mp (h j c g)) s)
  convert! w using 1
  funext t
  change (t.val.prod fun i n => p.hom (fun j => z j i)^n)=p.hom (fun j => y j t)
  have e : (fun j => y j t)=t.val.prod (fun i n => (fun j => z j i)^n) := by
    funext j
    simp only [y,Finsupp.prod,Finset.prod_apply,Pi.pow_apply]
  rw [e]
  simp only [Finsupp.prod,map_prod,map_pow]

#print axioms Stack.generic
end
end SigmaStack
