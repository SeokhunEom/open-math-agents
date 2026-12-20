import SigmaBorderNumerator

/-! Recover a real size bound for every probe as soon as one bounded pair uses the full denominator. -/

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

lemma Window.size (v : Window a q r b P Q) (p : 0≤α) (k : 0≤β) (j : 0≤γ)
    (e : α+β≤γ+2)
    (s : ok l a q x) (t : ok l a q y) (s' : ok l a q f) (t' : ok l a q g)
    (i : Scale u N α x) (m : Scale u N β y) (i' : Scale u N α f) (m' : Scale u N β g)
    (d : Full u N (jac P Q (variableAt u r) f g)) :
    Scale u N γ (jac P Q (variableAt u r) x y) := by
  have r₁ : 0≤γ+1 := by linarith
  have r₂ : α+β≤γ+1+1 := by linarith
  apply square (f:=jac P Q (variableAt u r) f y)
    (h:=jac P Q (variableAt u r) x g) l j d (v.signed s' t' i' m' r₁ r₂)
  · intro j
    rw [←SigmaCombine.right]
    exact v.signed s' (t.slope t' j) i' (m.plus l k m' _) r₁ r₂
  · intro j
    rw [←SigmaCombine.left]
    exact v.signed (s.slope s' j) t' (i.plus l p i' _) m' r₁ r₂
  intro j k'
  rw [←SigmaCombine.left,←SigmaCombine.left,←SigmaCombine.right]
  exact v.signed (s.slope s' j) (t.slope t' k') (i.plus l p i' _) (m.plus l k m' _) r₁ r₂

#print axioms Window.size
end
end SigmaBorder
