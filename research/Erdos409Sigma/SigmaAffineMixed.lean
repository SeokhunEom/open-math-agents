import SigmaAffineFirst

/-! The specialized invariant is a rational function of the middle base. -/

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

def fractionA {R : Type} [CommRing R] (n k i : ℕ) (x y : R) :=
  phi y^i*(topPart x*x^n)^k

def fractionB {R : Type} [CommRing R] (k d : ℕ) (x y : R) :=
  lowPart x^k*phi y^d

lemma mixed (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (g : Link l r z (variableAt u q) y) (n k i d : ℕ) :
    Link l r z (phi (variableAt u q)^i/(rateW a r P n^k*phi (variableAt u q)^d))
      (fractionA n k i (variableAt u r) y/fractionB k d (variableAt u r) y) := by
  have p := (linkW f e).div ((linkR e).pow n) e (pow_ne_zero n (prime_nz f.prime))
  have m := (g.phi.pow i).div ((p.pow k).mul (g.phi.pow d)) e (mul_ne_zero
    (pow_ne_zero _ (div_ne_zero (div_ne_zero (low_ne e) (high_ne e))
      (pow_ne_zero _ (prime_nz f.prime)))) (pow_ne_zero _ (no_phi y)))
  unfold rateW fractionA fractionB
  convert m using 1
  simp only [div_pow,mul_pow]
  field_simp [high_ne e,low_ne e,prime_nz f.prime,no_phi y]

#print axioms mixed
end
end SigmaAffine
