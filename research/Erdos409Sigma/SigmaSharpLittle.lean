import SigmaSharpPredict

/-! An ideal of menus of size little-o of the kth root of the level. -/

namespace SigmaSharp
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
variable {u : Ultrafilter ℕ} {N a q r z : ℕ → ℕ} {l : Tendsto N u atTop}
variable {k m n d j : ℕ}
open SigmaTables (Broad plain constants atIndex)
open SigmaCofactor (start RareList rare_empty)
open SigmaSieve (Chain)
variable {A R : ℕ → ℕ → ℕ} {x y : U u}
variable {I J K : Type} {V W : ℕ → Finset J} {f : ℕ → J}

def Little (k : ℕ) (V : ℕ → Finset J) :=
  ∀ c : ℕ,∀ᶠ n in atTop,c*(V n).card^k ≤ n

lemma little_empty (k : ℕ) : Little k (fun _ => (∅ : Finset J)) := by
  intro c
  filter_upwards [eventually_ge_atTop c] with n h
  apply le_trans _ h
  simpa using Nat.mul_le_mul_left c
    (show (∅ : Finset J).card^k ≤ 1 from pow_le_one₀ (by omega) (by simp))

lemma Little.union (a : Little k V) (b : Little k W) : Little k (fun n => V n ∪ W n) := by
  intro c
  filter_upwards [a (c*2^k),b (c*2^k)] with n p q
  have h := card_union_le (V n) (W n)
  rcases le_total (V n).card (W n).card with t|t
  · have z : (V n ∪ W n).card ≤ 2*(W n).card := by omega
    rw [mul_assoc,←mul_pow] at q
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z k)).trans q
  have z : (V n ∪ W n).card ≤ 2*(V n).card := by omega
  rw [mul_assoc,←mul_pow] at p
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left z k)).trans p

lemma little_list (b : Small u N plain f) (k : ℕ) :
    ∃ V : ℕ → Finset J,Little k V ∧ ∀ᶠ i in u,f i∈V (N i) := by
  obtain ⟨A,a,h⟩ := b (k*2)
  refine ⟨fun n => A n (),?_,h⟩
  intro c
  filter_upwards [a,eventually_ge_atTop (c^2)] with n p q
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [mul_pow,←pow_mul,pow_two n]
  exact Nat.mul_le_mul q (p ())

#print axioms little_empty
#print axioms Little.union
#print axioms little_list
end
end SigmaSharp
