import SigmaBorderResidual
import SigmaBorderProduct

/-! Regular factors of a positive near-minimal multiple principalize it up to negligible units. -/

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

lemma subpower (e : x∈regular l) (s : Scale u N 0 x) : x∈Base l := by
  apply mem_little.mpr
  have t := (budget_height l le_rfl e s).2
  simpa only [level,zero_mul,sub_zero] using t

lemma base_reg (v : x∈Base l) : x∈regular l :=
  (regular l).algebraMap_mem (⟨x,v⟩ : Base l)

lemma absorb (g : Budget u N 1 B) (p : ∀ᶠ i in u,0<B i) (h : High u N 1 y)
    (e : variableAt u B/y∈regular l) : variableAt u B/y∈Base l := by
  have n : variableAt u B≠0 :=
    mk_ne_zero.mpr (p.mono fun _ k => Nat.cast_ne_zero.mpr k.ne')
  have k := h.nz l zero_lt_one
  apply subpower e
  have j : Scale u N 1 (variableAt u B/y*y) := by
    rw [div_mul_cancel₀ _ k]
    exact size_nat g
  exact (j.cancel h (div_ne_zero n k) k).up (by norm_num)

lemma absorb_clear (g : Budget u N 1 B) (p : ∀ᶠ i in u,0<B i) (h : High u N 1 y)
    (e : variableAt u B/y∈regular l) (d : ∀ᶠ i in u,debt f i∣B i) : y*f∈regular l := by
  have n : variableAt u B≠0 :=
    mk_ne_zero.mpr (p.mono fun _ k => Nat.cast_ne_zero.mpr k.ne')
  have w : (variableAt u B/y)⁻¹*(variableAt u B*f)=y*f := by
    rw [inv_div]
    field_simp
  rw [←w]
  exact mul_mem (base_reg (inv_mem (absorb g p h e))) (SigmaJoint.clear l d)

#print axioms subpower
#print axioms base_reg
#print axioms absorb
#print axioms absorb_clear
end
end SigmaBorder
