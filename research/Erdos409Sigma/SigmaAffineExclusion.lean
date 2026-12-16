import SigmaAffineSeparation

/-! No affine expression in the first base and one power of the middle base. -/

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

lemma obstruction (f : Window a q r b P Q) (e : Window b r z c P₁ Q₁)
    (p : Polynomial (constants l)) (g : Link l r z (variableAt u q) (aeval (variableAt u r) p))
    (h : k≠0)
    (fix : flow a q P Q (phi (variableAt u q)^i/(rateW a r P n^k*phi (variableAt u q)^d))=0) :
    False := by
  have j : phi (variableAt u q)∈belongs l a q :=
    add_mem (add_mem (pow_mem (source_mem l a q false) _)
      (source_mem l a q false)) (one_mem _)
  apply different p n i d h
  apply barrier f e (div_mem (pow_mem j i) (mul_mem (pow_mem (rate_mem f n) k) (pow_mem j d)))
    fix (mixed f e g n k i d)
  have s : fractionB k d (variableAt u r) (aeval (variableAt u r) p)≠0 :=
    mul_ne_zero (pow_ne_zero _ (low_ne e)) (pow_ne_zero _ (no_phi _))
  have t : aeval (variableAt u r) (fractionA n k i X p)=
      fractionA n k i (variableAt u r) (aeval (variableAt u r) p) := by
    simp [fractionA,phi,topPart,map_ofNat]
  have v : aeval (variableAt u r) (fractionB k d X p)=
      fractionB k d (variableAt u r) (aeval (variableAt u r) p) := by
    simp [fractionB,phi,lowPart]
  rw [t,v,div_mul_cancel₀ _ s]

theorem exclude (j : Walk a q r b z c P Q) (f : Window a q r b P Q)
    (e : Window b r z c P₁ Q₁) (m : Function.Commute P Q)
    (h₁ : α∈constants l) (h₂ : β∈constants l) (h₃ : γ∈constants l) (n : ℕ) :
    variableAt u z≠α*variableAt u q+γ+β*variableAt u r^n := by
  intro p
  by_cases v : α=0
  · rw [v,zero_mul,zero_add] at p
    exact not_lone e h₂ h₃ p
  obtain ⟨w,g⟩ := linkQ e h₁ h₂ h₃ v p
  obtain ⟨k,i,d,h,a⟩ := first_integral j f e m h₁ h₂ h₃ p
  exact obstruction f e w g h a

#print axioms obstruction
#print axioms exclude
end
end SigmaAffine
