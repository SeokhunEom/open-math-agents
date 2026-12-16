import SigmaBandOutgoing

/-! The incoming tangent maps a nonconstant short function to a unit. -/

namespace SigmaBand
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

lemma incoming (f : Window a q r b P Q) (m : slack u N a q r) (cr : cap u N r)
    (g : Window b r z c P₁ Q₁) (o : slack u N b r z) (cb : cap u N b)
    (i : x∈belongs l a q) (j : x∈belongs l b r) (d : 4*δ<1) (h : narrowAt u N δ x)
    (e : x∉constants l) :
    tangent r P Q x≠0 ∧ (tangent r P Q x)⁻¹∈place u r := by
  have k : variableAt u r∉constants l := by
    intro b
    exact no_inverse f.prime (f.constant_inv b)
  have t : tangent r P Q x=jac P Q (variableAt u r) (variableAt u r) x := by
    rw [tangent,SigmaJacobianPlane.eval_coord];rfl
  have n : tangent r P Q x≠0 := by
    intro a
    exact e (outgoing g o cb j d h (dependent f f.next i k (t.symm.trans a)))
  exact ⟨n,(local_unit f (bracket f m i d h f.next cr t n)).2⟩

theorem integral (f : Window a q r b P Q) (m : slack u N a q r) (cr : cap u N r)
    (g : Window b r z c P₁ Q₁) (o : slack u N b r z) (cb : cap u N b)
    (v : variableAt u r∈bounded l) (s : x∈fractions l a q)
    (i : x∈belongs l a q) (j : x∈belongs l b r) (d : 4*δ<1) (h : narrowAt u N δ x)
    (e : x∉constants l) (k : IsAlgebraic (adjoin (constants l) {x}) y) :
    y∈place u r := by
  obtain ⟨u₀,b₀⟩ := incoming f m cr g o cb i j d h e
  have t : ∀ᶠ i in u,height (x.rep i)<rate N i := by
    filter_upwards [quarter l d h,(rate_top l).eventually (eventually_gt_atTop 0)] with a h p
    linarith only [h,p]
  exact SigmaLocalization.integral f v s (local_unit f t).1 u₀ b₀ k

#print axioms incoming
#print axioms integral
end
end SigmaBand
