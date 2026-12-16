import SigmaAffinePlanes

/-! Consequences for short lists of lines in two consecutive signed base differences. -/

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
open SigmaCofactor (start forward)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ}

def translate (p : ℚ × ℚ × ℚ) : Fin 4 → ℚ :=
  ![-p.1,p.2.2,p.1-p.2.1,p.2.1]

lemma convert_line {p : ℚ × ℚ × ℚ} {x y z : ℕ} (v : p≠0)
    (w : p.1*((y:ℚ)-x)+p.2.1*((z:ℚ)-y)+p.2.2=0) :
    meets 1 (translate p) x y z := by
  constructor
  · intro h
    apply v
    have a := congrFun h 0
    have b := congrFun h 1
    have c := congrFun h 3
    simp [translate] at a b c
    exact Prod.ext a (Prod.ext c b)
  simp [Fin.sum_univ_succ,row4,translate]
  linear_combination w

theorem gaps :
    ∃ k : ℕ,0<k ∧ ∀ᶠ n : ℕ in atTop,∀ V : Finset (ℚ × ℚ × ℚ),V.card^k ≤ n →
      ∃ E : Finset (ℕ × ℕ),E.card^(k+1) ≤ n^k ∧
        ∀ a q,Chain n 3 a q → (∀ j≤2,a j^9 ≤ n^10 ∧ q j^9 ≤ n^10) →
          (∃ p∈V,p≠0 ∧ p.1*((q 1:ℚ)-q 0)+p.2.1*((q 2:ℚ)-q 1)+p.2.2=0) →
          (q 0,a 0)∈E := by
  obtain ⟨k,p,s⟩ := planes 1 one_ne_zero
  refine ⟨k,p,?_⟩
  filter_upwards [s] with n t
  intro V h
  obtain ⟨E,v,g⟩ := t (V.image translate) ((Nat.pow_le_pow_left card_image_le k).trans h)
  refine ⟨E,v,?_⟩
  rintro a q b c ⟨i,j,u,w⟩
  exact g _ _ b c ⟨_,mem_image_of_mem _ j,convert_line u w⟩

#print axioms convert_line
#print axioms gaps
end
end SigmaAffine
