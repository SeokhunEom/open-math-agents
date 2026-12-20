import SigmaBorderSextic
import SigmaBorderMultiple

/-! Negligible-height constants are admissible at every large prime and killed by the derivative. -/

namespace SigmaBorder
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
open SigmaPlace (place mem_place prime_nz clear_mk)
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
open SigmaPackBox (Low Fit width controlled)
open SigmaJoint (rel scalar)
open SigmaCombine (Budget both debt)
open SigmaCorrespondence (phi)
variable {B K : ℕ → ℕ} {k : ℕ} {ε : ℝ}
open SigmaCombine (triple ok)
open SigmaOrbit (boundedHeight)
variable {α β γ : ℝ} {f g h : U u}
open SigmaPlace (invertible nat_place oust)
variable {A₀ A₁ A₂ A₃ : U u}

lemma in_chart (a q : ℕ → ℕ) (h : x∈Base l) : x∈belongs l a q :=
  (belongs l a q).algebraMap_mem (⟨x,SigmaTables.initial l h⟩ : constants l)

lemma invert (l : Tendsto N u atTop) (p : ∀ᶠ i in u,(r i).Prime)
    (h : ∀ᶠ i in u,N i≤r i) (e : x∈Base l) (n : x≠0) : invertible u r x :=
  ⟨n,enter l p h (base_reg e),enter l p h (base_reg (inv_mem e))⟩

lemma diff_cubic (D : Partial l) (i : A₃∈Base l) (j : A₂∈Base l) (g : A₁∈Base l)
    (h : A₀∈Base l) (x : U u) :
    D (cubic A₃ A₂ A₁ A₀ x)=slope A₃ A₂ A₁ x*D x := by
  have d : ∀ y∈Base l,D y=0 := fun y v => D.map_algebraMap ⟨_,SigmaTables.initial l v⟩
  simp only [cubic,pow_succ,pow_zero,Derivation.map_one_eq_zero,map_add,Derivation.leibniz,smul_eq_mul,
    d _ i,d _ j,d _ g,d _ h]
  unfold slope
  ring

lemma disc_base (i : A₃∈Base l) (j : A₂∈Base l) (h : A₁∈Base l)
    (g : A₀∈Base l) : disc A₃ A₂ A₁ A₀∈Base l := by
  unfold disc
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem | apply pow_mem |
    solve | simp

#print axioms in_chart
#print axioms invert
#print axioms diff_cubic
#print axioms disc_base
end
end SigmaBorder
