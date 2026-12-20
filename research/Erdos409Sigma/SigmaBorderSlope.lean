import SigmaBorderScale
import SigmaBorderLinear

/-! A strict excess in absolute value survives every fixed shift of lower order. -/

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

def Exceeds (u : Ultrafilter ℕ) (N : ℕ → ℕ) (α : ℝ) (x : U u) :=
  ∀ᶠ i in u,α*rate N i < log (x.rep i:ℝ)

lemma large_of_not (v : ¬ Scale u N α x) : ∃ β : ℝ, α<β ∧ Exceeds u N β x := by
  unfold Scale at v
  push Not at v
  exact v

lemma Scale.plus (l : Tendsto N u atTop) (p : 0≤α)
    (i : Scale u N α x) (k : Scale u N α y) (j : ℕ) :
    Scale u N α (x+(j:U u)*y) := by
  intro β g
  obtain ⟨γ,a,b⟩ := exists_between g
  have v := Tiny.const (rate_top l) (log (j+1:ℝ)) (β-γ) (sub_pos.mpr b)
  filter_upwards [v,i _ a,k _ a,SigmaCombine.lin x y j] with t w m n z
  rw [z]
  have h := combine j (mul_nonneg (p.trans a.le) (show 0≤rate N t from Real.log_natCast_nonneg _)) m n
  linarith only [w,h]

lemma Exceeds.shift (l : Tendsto N u atTop) (p : 0≤α)
    (i : Exceeds u N γ x) (k : Scale u N α y) (e : α<β) (a : β<γ) (j : ℕ) :
    Exceeds u N β (x+(j:U u)*y) := by
  have v := Tiny.const (rate_top l) (log (j+1:ℝ)) (γ-β) (sub_pos.mpr a)
  filter_upwards [v,i,k _ e,SigmaCombine.lin x y j] with t w m n z
  rw [z]
  by_contra! h
  have g := recover j (mul_nonneg (p.trans e.le) (show 0≤rate N t from Real.log_natCast_nonneg _)) h n
  linarith only [m,w,g]

#print axioms large_of_not
#print axioms Scale.plus
#print axioms Exceeds.shift
end
end SigmaBorder
