import SigmaBorderSlope
import SigmaBorderAnchor

/-! An excess in real size would save the same fixed power on the denominator of every shift. -/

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

lemma save (l : Tendsto N u atTop) (p : 0≤α)
    (c : α<β) (g : Signed u N (α+1) x) (k : Exceeds u N β x) :
    Budget u N (max 0 (α+1-β)) (debt x) := by
  have n : x≠0 := by
    intro e
    subst x
    obtain ⟨i,a,j,m⟩ := (k.and (((rate_top l).eventually (eventually_gt_atTop 0)).and
      (mk_eq_zero.mp (show liftQ u (0:U u).rep=0 by rw [mk_rep])))).exists
    rw [m,Rat.cast_zero,Real.log_zero] at a
    exact (mul_pos (p.trans_lt c) j).not_gt a
  intro δ t
  have h : α+1<δ+β := by linarith only [(le_max_right 0 (α+1-β)).trans_lt t]
  filter_upwards [g _ h,k,signed_rep x n] with i w j s
  rw [s] at w
  linarith only [w,j]

theorem anchor (l : Tendsto N u atTop) (p : 0≤α)
    (s : Full u N y) (g : Signed u N (α+1) y)
    (v : ∀ j : ℕ, Signed u N (α+1) (x+(j:U u)*y)) :
    Scale u N α x := by
  by_contra a
  obtain ⟨γ,h,z⟩ := large_of_not a
  obtain ⟨β,r,t⟩ := exists_between h
  apply s (max 0 (α+1-β)) (max_lt zero_lt_one (by linarith))
  apply join_right (x:=x) l (le_max_left ..)
  exact fun j => save l p r (v j) (z.shift l p (s.control g) r t j)

#print axioms save
#print axioms anchor
end
end SigmaBorder
