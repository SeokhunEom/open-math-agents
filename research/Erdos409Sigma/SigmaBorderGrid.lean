import SigmaBorderSavings

/-! Recover an absolute value bound from numerator bounds on an entire bilinear grid. -/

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

theorem square (l : Tendsto N u atTop) (p : 0≤α)
    (s : Full u N y) (g : Signed u N (α+1) y)
    (m : ∀ j : ℕ, Signed u N (α+1) (f+(j:U u)*y))
    (n : ∀ j : ℕ, Signed u N (α+1) (h+(j:U u)*y))
    (v : ∀ j k : ℕ,Signed u N (α+1)
      (x+(j:U u)*f+(k:U u)*(h+(j:U u)*y))) :
    Scale u N α x := by
  have a := anchor l p s g m
  have b := anchor l p s g n
  by_contra i
  obtain ⟨δ,t,z⟩ := large_of_not i
  obtain ⟨γ,c,r⟩ := exists_between t
  obtain ⟨β,q,e⟩ := exists_between c
  have low := le_max_left 0 (α+1-β)
  apply s (max 0 (α+1-β)) (max_lt zero_lt_one (by linarith))
  apply join_right (x:=h) l low
  intro j
  apply join_right (x:=x+(j:U u)*f) l low
  intro k
  apply save l p q (v j k)
  exact (z.shift l p a c r j).shift l p (b.plus l p (s.control g) j) q e k

#print axioms square
end
end SigmaBorder
