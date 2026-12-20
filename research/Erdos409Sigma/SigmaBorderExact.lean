import SigmaBorderDominance

/-! Exact growth exponents for sums of different orders and multiplicative cancellation. -/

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

def Order (u : Ultrafilter ℕ) (N : ℕ → ℕ) (α : ℝ) (x : U u) :=
  High u N α x ∧ Scale u N α x

lemma Order.mul (i : Order u N α x) (j : Order u N β y) (p : x≠0) (q : y≠0)
    (e : α+β=γ) : Order u N γ (x*y) := by
  subst γ
  exact ⟨i.1.times j.1 p q,i.2.times j.2 p q⟩

lemma Order.add (l : Tendsto N u atTop) (i : Order u N α x) (s : Scale u N β y)
    (p : 0≤β) (e : β<α) : Order u N α (x+y) :=
  ⟨i.1.dom l s p e,i.2.add l (p.trans e.le) (s.up e.le)⟩

lemma Order.remove (l : Tendsto N u atTop) (i : Order u N α (x*y)) (j : Order u N β y)
    (p : 0<α) (e : α-β=γ) : Order u N γ x := by
  subst γ
  have g := i.1.nz l p
  exact ⟨i.1.cancel l j.2 (left_ne_zero_of_mul g) (right_ne_zero_of_mul g),
    i.2.cancel j.1 (left_ne_zero_of_mul g) (right_ne_zero_of_mul g)⟩

lemma order_base (h : x∈Base l) (n : x≠0) : Order u N 0 x :=
  ⟨high_of_regular (base_reg h) n,scale_base h⟩

lemma Order.phi (l : Tendsto N u atTop) (i : Order u N 1 x) :
    Order u N 2 (phi x) := by
  have n := i.1.nz l zero_lt_one
  have t : Order u N 2 (x*x) := i.mul i n n (by norm_num)
  rw [←sq] at t
  exact (t.add l i.2 zero_le_one (by norm_num)).add l
    (scale_base (l:=l) (one_mem _)) le_rfl (by norm_num)

#print axioms Order.mul
#print axioms Order.add
#print axioms Order.remove
#print axioms order_base
#print axioms Order.phi
end
end SigmaBorder
