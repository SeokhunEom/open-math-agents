import SigmaLocalizationIntegral

/-! Two strict height bounds for use with the arithmetic Jacobian inequality. -/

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

lemma vanish {a q r : ℕ} {x y z : ℚ} {C : ℝ} (p : 0<C)
    (d : 4*δ < 1) (h : height x ≤ δ*C) (g : height y ≤ δ*C)
    (u : price a q r x y z+C ≤ (1-4*δ)/2*C) (n : z≠0) : False := by
  unfold SigmaSharp.price at u
  have w := le_max_right (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  have v := mul_pos (sub_pos.mpr d) p
  linarith only [v,h,g,u,w,den_le_height x,den_le_height y,log_abs x,log_abs y,num_nonneg n]

lemma mixed {a q r : ℕ} {x y z : ℚ} {C : ℝ} (p : 0<C)
    (h : height x ≤ 5*C/4) (t : den x ≤ 0) (g : height y ≤ C/4)
    (l : log a+log q-log r ≤ 5*C/4)
    (u : price a q r x y z+C ≤ 1/8*C) : height z < C := by
  unfold SigmaSharp.price at u
  have m := le_max_left (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  have w := le_max_right (log r-log a-log q) (log (z:ℝ)-log (x:ℝ)-log (y:ℝ))
  rw [split_height,size,add_max]
  refine max_lt ?_ ?_
  · linarith only [g,t,l,u,m,den_le_height y,p]
  linarith only [g,h,t,u,w,den_le_height y,log_abs y,log_abs x,p]

#print axioms vanish
#print axioms mixed
end
end SigmaBand
