import SigmaCertificatesPowers

/-! A bounded collection of primes with two residues fits in the budget. -/

namespace SigmaCertificates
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
open SigmaTables (localField plain_le)
open SigmaLinear (Param Family value spec slope Simple)
open Polynomial
variable {a q r x y p : ℕ → ℕ} {f g : ℕ → Param 2} {d k m n : ℕ} {X Y : U u}
variable {I J K : Type} {c : ℕ → J}
open SigmaCell (Budget Framed Scale plus rem quot)
open SigmaLinear (residue reduce_pair Batch)
variable {b z d₀ : ℕ → ℕ}
open SigmaSharp (near)
variable {M : ℕ}

set_option exponentiation.threshold 1100

lemma switch (x k m : ℕ) : (x^m)^k=(x^k)^m := by
  rw [←pow_mul,←pow_mul,mul_comm m k]

def storeKeys (V : Finset ℕ) (b : ℕ) : Finset Key := V ×ˢ (range b ×ˢ range b)

lemma price (M K : ℕ) : ∀ᶠ n in atTop,∀ V : Finset ℕ,V.card≤K →
    ((storeKeys V (M*floorP n)).card*side n^23)^(942+1) ≤ n^942 := by
  filter_upwards [grows.eventually (eventually_ge_atTop (K*(M*M))),
    grows.eventually (eventually_ge_atTop 1)] with n w v
  intro V h
  have e : (storeKeys V (M*floorP n)).card*side n^23 ≤ base n^942 := by
    rw [storeKeys,card_product,card_product,card_range]
    calc
      _ ≤ K*(M*floorP n*(M*floorP n))*side n^23 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = K*(M*M)*(floorP n*floorP n*side n^23) := by ring
      _ ≤ base n*(floorP n*floorP n*side n^23) := Nat.mul_le_mul_right _ w
      _ = _ := by
        unfold floorP side
        rw [←pow_mul,←pow_add,←pow_add,←pow_succ']
  apply (Nat.pow_le_pow_left e _).trans
  rw [switch]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right v (by decide : 942+1 ≤ 944)).trans (lower n)) _

lemma budget {V : ℕ → Finset ℕ}
    (f : ∀ n,(V n).card ≤ k) (g : ∀ᶠ i in u,p i∈V (N i) ∧ (p i).Prime ∧ p i≤M*floorP (N i)) :
    Budget u N side (key p a q) := by
  refine ⟨fun n => storeKeys (V n) (M*floorP n),942,(price M k).mono fun n h => h _ (f n),?_⟩
  filter_upwards [g] with i h
  exact mem_product.mpr ⟨h.1,mem_product.mpr
    ⟨mem_range.mpr ((Nat.mod_lt _ h.2.1.pos).trans_le h.2.2),
      mem_range.mpr ((Nat.mod_lt _ h.2.1.pos).trans_le h.2.2)⟩⟩

#print axioms price
#print axioms budget
end
end SigmaCertificates
