import SigmaBranchModulo
import SigmaPlaceResidues

/-! Apply the discriminant congruence in the ring integral at the last square prime. -/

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

lemma reduce_test {a q b r c v t w g : U u}
    (ha : a∈place u z) (hq : q∈place u z) (hb : b∈place u z) (hr : r∈place u z)
    (hc : c∈place u z) (hv : v∈place u z) (ht : t∈place u z) (hw : w∈place u z)
    (hg : g∈place u z)
    (p : ∀ᶠ i in u,(z i).Prime)
    (s : b*r^2+1=(a+1)*Φ q) (k : c*variableAt u z^2+1=(b+1)*Φ r)
    (x : b=v*(a+1)+t*q+w) (y : t*Φ q-v*(a+1)*(2*q+1)=variableAt u z*g) :
    test r v t w/variableAt u z∈place u z := by
  let Z := (⟨variableAt u z,nat_place u z z⟩ : place u z)
  have m : Z ∣ test (⟨r,hr⟩ : place u z) ⟨v,hv⟩ ⟨t,ht⟩ ⟨w,hw⟩ := by
    apply forced_dvd (a:=(⟨a,ha⟩ : place u z)) (q:=⟨q,hq⟩) (b:=⟨b,hb⟩)
    · exact Subtype.ext s
    · refine ⟨(⟨c,hc⟩ : place u z)*Z,Subtype.ext ?_⟩
      change (b+1)*Φ r-1=variableAt u z*(c*variableAt u z)
      linear_combination -k
    · exact Subtype.ext x
    exact ⟨⟨g,hg⟩,Subtype.ext y⟩
  obtain ⟨j,e⟩ := m
  have d : test r v t w=variableAt u z*j.val := congrArg Subtype.val e
  rw [d,mul_div_cancel_left₀ _ (prime_nz p)]
  exact j.property

#print axioms reduce_test
end
end SigmaBranch
