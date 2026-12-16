import SigmaPivotsCopies

/-! Identify the two coordinates of each selected row with its first base and first cofactor. -/

namespace SigmaPivots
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
open SigmaUltralog (N Z N_add N_mul)
variable {A I : Type} {u : Ultrafilter ℕ} {s : ℕ → A → ℕ}
variable {q a : ℕ → I → ℕ → ℕ}

def point (q a : ℕ → ℕ) : Bool → ℕ
  | false => q 0
  | true => a 0

def index : (A ⊕ I) ⊕ I → (I × Bool) ⊕ A :=
  Sum.elim (Sum.elim Sum.inr (fun i => .inl (i,false))) (fun i => .inl (i,true))

lemma independent (v : AlgebraicIndependent ℚ (Z u (fun n =>
    Sum.elim (fun p : I × Bool => point (q n p.1) (a n p.1) p.2) (s n)))) :
    AlgebraicIndependent ℚ (allVars u s (col q 0) (col a 0)) := by
  let inv : (I × Bool) ⊕ A → (A ⊕ I) ⊕ I :=
    Sum.elim (fun p => if p.2 then .inr p.1 else .inl (.inr p.1)) (fun j => .inl (.inl j))
  have t : Function.LeftInverse inv index := by rintro ((i|i)|i) <;> rfl
  convert! v.comp index t.injective using 1
  funext j
  rcases j with (i|i)|i <;> rfl

lemma shared_sub (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (q : ℕ → I → ℕ → ℕ) :
    Hull (Z u s) ≤ shared u s q := by
  apply hull_le
  intro j
  exact axis (Z u (anchor s (col q 0))) (.inl j)

lemma initial_in (u : Ultrafilter ℕ) (s : ℕ → A → ℕ) (q : ℕ → I → ℕ → ℕ) (i : I) :
    Z u (col q 0) i ∈ shared u s q := axis (Z u (anchor s (col q 0))) (.inr i)

#print axioms independent
#print axioms shared_sub
#print axioms initial_in
end
end SigmaPivots
