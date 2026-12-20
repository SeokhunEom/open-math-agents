import SigmaAlternateSplit

/-! Normalize any divisor of the common denominator to a small integer up to a constant. -/

namespace SigmaAlternate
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

def SmallInt (u : Ultrafilter ℕ) (N : ℕ → ℕ) (δ : ℝ) (x : U u) :=
  ∃ M : ℕ → ℕ,x=variableAt u M ∧ ∀ᶠ i in u,0 < M i ∧ log (M i) ≤ δ*rate N i

lemma normalize (h : y∈ringAt l) (n : y≠0) (g : variableAt u Y₀/y∈ringAt l)
    (k : ∀ᶠ i in u,0 < Y₀ i ∧ log (Y₀ i) ≤ δ*rate N i) :
    ∃ c ∈ constants l,∃ v : U u,SmallInt u N δ v ∧ y=c*v := by
  obtain ⟨M,T,b,p,e⟩ := split g h (div_mul_cancel₀ _ n)
  let m := variableAt u M
  let d := variableAt u (fun i => (y.rep i).den)
  have w := signed u y
  dsimp only at w
  rw [←e,mul_comm (variableAt u T),mul_div_assoc] at w
  have t (c : U u) (a : c∈constants l) (s : y=c*m) :
      ∃ c ∈ constants l,∃ v : U u,SmallInt u N δ v ∧ y=c*v := by
    have r : m≠0 := right_ne_zero_of_mul (s ▸ n : c*m≠0)
    refine ⟨_,a,m,⟨M,rfl,?_⟩,s⟩
    filter_upwards [k,p,mk_ne_zero.mp r] with i v j l₁
    have z : 0 < M i := Nat.pos_of_ne_zero fun u₁ => l₁ (by simp [u₁])
    exact ⟨z,(log_le_nat z (Nat.le_of_dvd v.1 j)).trans v.2⟩
  have v : variableAt u T/d ∈ constants l := div_mem (constant l b) (constant l h)
  rcases w with w|w
  · exact t _ v (by rw [mul_comm];exact w)
  exact t _ (neg_mem v) (by rw [neg_mul,mul_comm];exact w)

#print axioms normalize
end
end SigmaAlternate
