import SigmaRelativeAreaAlternative
import SigmaFractionalNormalize

/-! The reverse change of area bounds the complementary numerator up to table factors. -/

namespace SigmaRelativeArea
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
open SigmaTables (Broad constants plain atIndex)
open SigmaSharp (Rule Fits Predicts Row matchesRow narrow)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
open SigmaTables (listed ringAt allowed)
variable {a q b r z c p N₁ : ℕ → ℕ} {x y t w : U u} {m d : ℕ}
open SigmaPlace (Window place mem_place prime_nz clear_mk)
open SigmaSharp (belongs)
open SigmaTables (Partial)
open Polynomial
variable {P Q : Partial l} {s : U u} {F : IntermediateField (constants l) (U u)}
open SigmaPlace (tangent fall_table no_inverse fall_mem)
open SigmaTables (bounded)
open SigmaTables (jac)
open SigmaSharp (source_mem zero_partials coordinates den_le_height log_abs num_nonneg price)
open SigmaGenericPair (pair)
open SigmaLocalization (fractions)
open ArithmeticJacobian SigmaSum
open SigmaExcess (split_height den_eq)
variable {δ η : ℝ} {P₁ Q₁ : Partial l}
open SigmaSharp (factor area derivatives output components cancel divide_num)
open SigmaThreeMin (Step)
variable {M T : ℕ → ℕ}
variable {G : IntermediateField (constants l) (U u)}
open SigmaBand (margin)
variable {X Y D H : U u}
open SigmaJoint (rel scalar)
open SigmaCorrespondence (phi)
open SigmaTableFactor (signed constant)
variable {Y₀ : ℕ → ℕ}
open SigmaCombine (ok)
open SigmaBand (den_small)
variable {L : IntermediateField (constants l) (U u)}
variable (f g h : Patch L η)
variable {f} (e : Other f x y t)
include e

lemma Other.second (p : 0 ≤ η) (k : η < δ) (d : w∈constants l)
    (a : y=w*variableAt u M) :
    ∃ c ∈ constants l,∃ T : ℕ → ℕ,
      variableAt u M*f.ratio g=c*(variableAt u T/
        variableAt u (fun i => ((variableAt u M*f.ratio g).rep i).den)) ∧
      ∀ᶠ i in u,0 < T i ∧ log (T i) ≤ δ*rate N i := by
  obtain ⟨D,b,h,i,j⟩ := g.budget f f p k e.xL e.yL e.xT e.yT
  have u₀ := SigmaTables.includes (SigmaJoint.clear l j)
  have v := mul_mem (e.divisor g u₀ h i) (scalar d)
  have n : y≠0 := fun z => e.var (z.symm ▸ zero_mem _)
  have z : variableAt u M≠0 := right_ne_zero_of_mul (a ▸ n : w*variableAt u M≠0)
  have r : variableAt u D*g.ratio f/y*w*(variableAt u M*f.ratio g)=variableAt u D := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff n,a]
    linear_combination (variableAt u D*w*variableAt u M)*(g.inverse f)
  obtain ⟨c,s,T,t,m⟩ := SigmaFractional.normalize v r
  have q : variableAt u T≠0 := by
    intro j
    rw [j,zero_div,mul_zero] at m
    exact mul_ne_zero z (f.nonzero g) m
  refine ⟨_,s,T,m,?_⟩
  filter_upwards [b,t,mk_ne_zero.mp q] with i a₀ c₀ v₀
  have t₀ : 0 < T i := Nat.pos_of_ne_zero fun h => v₀ (by simp [h])
  exact ⟨t₀,(log_le_nat t₀ (Nat.le_of_dvd a₀.1 c₀)).trans a₀.2⟩

#print axioms Other.second
end
end SigmaRelativeArea
