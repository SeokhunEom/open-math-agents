import SigmaLocalValues

/-! One transition excludes simultaneous polynomial representations of the two outputs with a regular complementary factor. -/

namespace SigmaLocal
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
open SigmaGradeRing
open SigmaRemainder (atRoot)
open Polynomial
open SigmaGenericPair (pair)
variable {u : Ultrafilter ℕ} {N p : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y z : U u}
variable {t : regular l} {P Q H : (regular l)[X]}
variable {r b : ℕ → ℕ} {o : Bool}

def factor {S : Type} [CommRing S] (o : Bool) (x : S) := if o then x^2+x+1 else x+1

lemma price_of (h : ∀ᶠ i in u,N i≤ p i) (e : (t:U u)=variableAt u p)
    (j : P*Q+1=factor o X*H) (w : Grade l (variableAt u p) 1) (d : Grade l (P.eval t).val 1) :
    Line l (variableAt u p) (P.eval t).val := by
  cases o
  · exact linear_value h e j d
  exact quadratic_value h e j w d

theorem block (h : ∀ᶠ i in u,N i≤ p i) (e : (t:U u)=variableAt u p)
    (w : Grade l (variableAt u p) 1) (d : Grade l (variableAt u r) 1)
    (g : Grade l (variableAt u b) 1) (i : AlgebraicIndependent (Base l) (pair u r b))
    (m : (P.eval t).val=variableAt u r) (n : (Q.eval t).val=variableAt u b)
    (j : Q*P^2+1=factor o X*H) : False := by
  have k : P*(Q*P)+1=factor o X*H := by rw [←j];ring
  have y := price_of h e k w (by rwa [m])
  have z := price_of h e j w (by rwa [n])
  rw [m] at y
  rw [n] at z
  exact y.exclude z i

#print axioms price_of
#print axioms block
end
end SigmaLocal
