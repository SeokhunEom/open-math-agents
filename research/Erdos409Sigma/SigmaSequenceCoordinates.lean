import SigmaSequenceLabel

/-! Once the primes in the generating sequence have been recovered, the other factors and both states follow. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded hiding cost
open SigmaVojta hiding ratio
open SigmaUltralog hiding source
open scoped Classical
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open SigmaLookup (rate rate_top)
open Real (log)
variable {u : Ultrafilter ℕ} {M : ℕ → ℕ} {l : Tendsto M u atTop}
variable {n k m j : ℕ} {ε δ C : ℝ}
open IntermediateField OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaTri (cl prior)
open SigmaContact (source output G)
open SigmaQuota (earlier fieldAt line Replaces Cells Family primes enters lower)
open SigmaParcel (Affordable Budget Fits price available)
variable {I A : Type} [LinearOrder I]
variable {S T W : Set (U u)} {x c : I → U u} {z : A → U u}
variable {Q R B Y P : I → ℕ → ℕ} {E F : IntermediateField ℚ (U u)}
variable {a b : U u} {q r : ℕ → ℕ} {v : ℝ}

def Contains (u : Ultrafilter ℕ) (B Q R : I → ℕ → ℕ)
    (E : IntermediateField ℚ (U u)) :=
  ∀ i,N u (B i)∈E ∧ N u (Q i)∈E ∧ N u (R i)∈E ∧
    source (N u (B i)) (N u (Q i)) (N u (R i))∈E ∧
    output (N u (B i)) (N u (Q i)) (N u (R i))∈E

lemma place (s : S⊆(E:Set (U u))) (q : ∀ i,x i∈E) (i : I) :
    desk S x i≤ E := by
  apply adjoin_le_iff.mpr
  apply Set.union_subset s
  rintro _ ⟨j,_,rfl⟩
  exact q j

theorem Ledger.inside (h : Ledger M S B Q R Y P) (e : S⊆(E:Set (U u)))
    (k : E.acl=E) (p : ∀ i,primes u Q i∈E) : Contains u B Q R E := by
  intro i
  have g := place e p i
  have y := (acl_mono g).trans k.le (h.known i)
  have x := (acl_mono (adjoinSet_le_iff.mpr
    ⟨g,Set.singleton_subset_iff.mpr (p i)⟩)).trans k.le (h.partner i)
  have q₀ := SigmaPlace.prime_nz ((h.entries i).mono fun _ r => r.pq)
  have r₀ := SigmaPlace.prime_nz ((h.entries i).mono fun _ r => r.pr)
  have a : N u (B i)∈E := by
    rw [←mul_div_cancel_right₀ (N u (B i)) (pow_ne_zero 2 (mul_ne_zero q₀ r₀))]
    exact div_mem y (pow_mem (mul_mem (p i) x) _)
  have g₀ (z : U u) (t : z∈E) : G z∈E := add_mem (add_mem (pow_mem t _) t) (one_mem _)
  exact ⟨a,p i,x,y,sub_mem (mul_mem (mul_mem (add_mem a (one_mem _))
    (g₀ _ (p i))) (g₀ _ x)) (one_mem _)⟩

#print axioms Contains
#print axioms place
#print axioms Ledger.inside
end
end SigmaSequence
