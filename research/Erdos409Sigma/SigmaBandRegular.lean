import SigmaBandCurve

/-! Mixed brackets of a short function and a small integer coordinate have height below the scale. -/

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

def cap (u : Ultrafilter ℕ) (N a : ℕ → ℕ) :=
  ∀ᶠ i in u,0<a i ∧ rate a i ≤ 5*rate N i/4

def slack (u : Ultrafilter ℕ) (N a q r : ℕ → ℕ) :=
  ∀ᶠ i in u,rate a i+rate q i-rate r i ≤ 5*rate N i/4

lemma bracket (f : Window a q r b P Q) (m : slack u N a q r)
    (i : x∈belongs l a q) (d : 4*δ<1) (h : narrowAt u N δ x)
    (j : variableAt u p∈belongs l a q) (c : cap u N p)
    (g : w=jac P Q (variableAt u r) (variableAt u p) x) (n : w≠0) :
    ∀ᶠ i in u,height (w.rep i)<rate N i := by
  have k := SigmaSharp.basic f.step f.many f.free f.basis (mem_acl.mp j) (mem_acl.mp i)
    (by simpa only [variableAt,one_mul] using SigmaSharp.negligible (nat_mem l p) 1 (by norm_num))
    (cheap l d h) g n (1/8) (by norm_num)
  filter_upwards [k,quarter l d h,c,m,(rate_top l).eventually (eventually_gt_atTop 0),
    eventually_rep_mk u (fun i => (p i:ℚ))] with t e w₀ b₀ s₀ v a₀
  change (variableAt u p).rep t=(p t:ℚ) at a₀
  rw [a₀] at e
  exact mixed v (by rw [log_nat b₀.1.ne'];exact b₀.2) (den_nat _) w₀ s₀ e

#print axioms bracket
end
end SigmaBand
