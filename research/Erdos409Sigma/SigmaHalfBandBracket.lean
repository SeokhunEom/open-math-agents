import SigmaFractionalDependent

/-! An integer of exponent below one half pairs with every prime of exponent at most three halves. -/

namespace SigmaHalfBand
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
open SigmaBand (dependent local_unit regular_Q precise)
open SigmaAlternate (SmallInt)
variable {β : ℝ}

def cap (u : Ultrafilter ℕ) (N p : ℕ → ℕ) :=
  ∀ᶠ i in u,0 < p i ∧ rate p i ≤ 3*rate N i/2

lemma bracket (f : Window a q r b P Q) (m : margin u N η a q r) (k : η < δ)
    (i : x∈belongs l a q) (d : 2*δ<1) (h : SmallInt u N δ x)
    (j : variableAt u p∈belongs l a q) (c : cap u N p)
    (g : w=jac P Q (variableAt u r) (variableAt u p) x) (n : w≠0) :
    ∀ᶠ i in u,height (w.rep i)<rate N i := by
  obtain ⟨M,rfl,s⟩ := h
  subst w
  have g₀ : η < η+(1-2*δ)/4 := by linarith only [d]
  have v := precise f g₀ m j i n
  filter_upwards [v,s,c,(rate_top l).eventually (eventually_gt_atTop 0)] with t b z c₀ a
  rw [height_log]
  have z₀ : rate M t ≤ δ*rate N t := z.2
  have r₀ := mul_pos (sub_pos.mpr d) a
  have v₀ := mul_pos (sub_pos.mpr k) a
  rcases le_total ((area P Q r p M).rep t).num.natAbs ((area P Q r p M).rep t).den with e|e
  · rw [max_eq_right e]
    linarith only [b.1,r₀,v₀,a]
  rw [max_eq_left e]
  linarith only [b.2,c₀.2,z₀,r₀,a]

#print axioms bracket
end
end SigmaHalfBand
