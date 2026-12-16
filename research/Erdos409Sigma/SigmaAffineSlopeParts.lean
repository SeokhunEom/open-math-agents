import SigmaAffineHomogeneous

/-! Nonvanishing of the two polynomials giving the specialized logarithmic slope. -/

namespace SigmaAffine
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
open SigmaBranch (flow flow_a flow_q zeroAt clear_third contains)
open SigmaRecover
variable {α β γ : U u}

def topPart {R : Type} [CommRing R] (x : R) :=
  x^3*(2*x^3+4*x^2+6*x+3)

def lowPart {R : Type} [CommRing R] (x : R) :=
  (x^3*(x+1)-phi x)*phi x

lemma high_ne (e : Window b r z c P₁ Q₁) : topPart (variableAt u r)≠0 := by
  have h := free e
  let g := topPart (X : Polynomial (constants l))
  have v : g≠0 := by
    intro t
    have y := congrArg (eval (-1:constants l)) t
    norm_num [g,topPart] at y
  intro k
  apply h
  refine ⟨g,v,?_⟩
  simpa [g,topPart,map_ofNat] using k

lemma low_ne (e : Window b r z c P₁ Q₁) : lowPart (variableAt u r)≠0 := by
  have h := free e
  let g := lowPart (X : Polynomial (constants l))
  have v : g≠0 := by
    intro t
    have y := congrArg (eval (0:constants l)) t
    norm_num [g,lowPart,phi] at y
  intro k
  apply h
  refine ⟨g,v,?_⟩
  simpa [g,lowPart,phi] using k

#print axioms high_ne
#print axioms low_ne
end
end SigmaAffine
