import SigmaAffineVelocity

/-! The special form of the third base would give a first integral of explicit type. -/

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

def rateW (a r : ℕ → ℕ) (P : Partial l) (n : ℕ) :=
  weight a r P/variableAt u r^n

lemma rate_mem (f : Window a q r b P Q) (n : ℕ) : rateW a r P n∈belongs l a q :=
  div_mem (weight_mem f) (pow_mem f.next _)

lemma rate_ne (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁) (n : ℕ) :
    rateW a r P n ≠ 0 :=
  div_ne_zero ((linkW f e).unit e (div_ne_zero (low_ne e) (high_ne e))).1
    (pow_ne_zero _ (prime_nz f.prime))

lemma first_integral (j : Walk a q r b z c P Q) (f : Window a q r b P Q)
    (e : Window b r z c P₁ Q₁) (m : Function.Commute P Q)
    (h₁ : α∈constants l) (h₂ : β∈constants l) (h₃ : γ∈constants l)
    (p : variableAt u z=α*variableAt u q+γ+β*variableAt u r^n) :
    ∃ k i d : ℕ, k ≠ 0 ∧
      flow a q P Q (phi (variableAt u q)^i/(rateW a r P n^k*phi (variableAt u q)^d))=0 := by
  let s := factor P Q r b z
  let t := -((n:U u)*s)
  have u₀ : s∈constants l := j.constant_factor
  have v : t∈constants l := neg_mem (mul_mem (natCast_mem _ _) u₀)
  apply homogeneous f (rate_mem f n) (rate_ne f e n) (mul_mem v h₁) (mul_mem v h₃)
  rw [mul_assoc,←mul_add]
  have h : flow a q P Q (variableAt u r)=variableAt u r*
      (s*(α*variableAt u q+γ+β*variableAt u r^n)) := by
    rw [←p,mul_comm s,←mul_assoc]
    exact j.expression
  apply velocity (scaleA a P) _ (commute f m) (prime_nz f.prime) h
  · exact (scaleA a P).map_algebraMap ⟨_,u₀⟩
  · have y : scaleA a P (variableAt u q)=0 := by
      simp only [scaleA,Derivation.smul_apply,show P (variableAt u q)=0 from f.basis.2.1,
        smul_zero]
    simp only [map_add,Derivation.leibniz,y,
      show scaleA a P α=0 from (scaleA a P).map_algebraMap ⟨_,h₁⟩,
      show scaleA a P γ=0 from (scaleA a P).map_algebraMap ⟨_,h₃⟩,smul_zero,zero_add]
  exact (scaleA a P).map_algebraMap ⟨_,h₂⟩

#print axioms rate_mem
#print axioms rate_ne
#print axioms first_integral
end
end SigmaAffine
