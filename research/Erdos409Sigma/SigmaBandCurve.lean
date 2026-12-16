import SigmaBandDependent
import SigmaBandPrice

/-! Any two functions of height below one quarter have zero Jacobian. -/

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

def narrowAt (u : Ultrafilter ℕ) (N : ℕ → ℕ) (δ : ℝ) (x : U u) :=
  ∀ᶠ i in u,height (x.rep i) ≤ δ*rate N i

lemma quarter (l : Tendsto N u atTop) (d : 4*δ<1) (h : narrowAt u N δ x) :
    ∀ᶠ i in u,height (x.rep i) ≤ rate N i/4 := by
  filter_upwards [h,(rate_top l).eventually (eventually_gt_atTop 0)] with i g p
  linarith only [g,mul_pos (sub_pos.mpr d) p]

lemma cheap (l : Tendsto N u atTop) (d : 4*δ<1) (h : narrowAt u N δ x) :
    ∀ᶠ i in u,den (x.rep i) ≤ rate N i := by
  filter_upwards [quarter l d h,(rate_top l).eventually (eventually_gt_atTop 0)] with i g p
  exact (den_le_height _).trans (by linarith only [g,p])

theorem curve (f : Window a q r b P Q) (g : x∈belongs l a q) (h : y∈belongs l a q)
    (e : x∉constants l) (d : 4*δ<1) (i : narrowAt u N δ x) (j : narrowAt u N δ y) :
    IsAlgebraic (adjoin (constants l) {x}) y := by
  apply dependent f g h e
  by_contra n
  have k := SigmaSharp.basic f.step f.many f.free f.basis (mem_acl.mp g) (mem_acl.mp h)
    (cheap l d i) (cheap l d j) rfl n ((1-4*δ)/2) (by linarith only [d])
  let w := jac P Q (variableAt u r) x y
  obtain ⟨t,v,s,b₁,p,r₁⟩ := (k.and (i.and (j.and (((rate_top l).eventually
    (eventually_gt_atTop 0)).and (mk_ne_zero.mp
      (show liftQ u w.rep≠0 by rw [mk_rep];exact n)))))).exists
  exact vanish p d s b₁ v r₁

#print axioms quarter
#print axioms cheap
#print axioms curve
end
end SigmaBand
