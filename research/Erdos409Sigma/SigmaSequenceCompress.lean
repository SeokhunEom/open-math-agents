import SigmaSequenceBudget

/-! The same replacements serve every accuracy. A single eventual bound applies to the whole code, and each fixed coordinate is decoded eventually. -/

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
variable {Q' R' : I → ℕ → ℕ}

variable {B Q R Y P : ℕ → ℕ → ℕ}

theorem Ledger.compress (h : Ledger M S B Q R Y P) (f : Fuel l S v) :
    ∃ c : ℕ → U u,(∀ i,prescribe u S Q R i (c i)) ∧ ∀ δ : ℝ,0<δ →
      ∃ k : ℕ,Fits M δ (fun i => c (i+k)) := by
  obtain ⟨C,p,a⟩ := SigmaQuota.total l
  have b := h.budget f p a
  exact SigmaParcel.uniform l b.finite (b.costs l)

lemma recover [WellFoundedLT I] (p : ∀ i,Replaces (desk S (primes u Q') i)
    (Q' i) (R' i) (c i)) (e : S⊆(E : Set (U u))) (k : E.acl=E)
    (h : ∀ i,c i∈E) (i : I) : primes u Q' i∈E := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have g : desk S (primes u Q') i≤ E := by
      apply adjoin_le_iff.mpr
      apply Set.union_subset e
      rintro _ ⟨j,w,rfl⟩
      exact ih j w
    have a : primes u Q' i∈line (desk S (primes u Q') i) (c i) := by
      rw [(p i).2.2.1]
      exact enters _ _
    exact ((acl_mono (adjoinSet_le_iff.mpr ⟨g,Set.singleton_subset_iff.mpr (h i)⟩)).trans k.le) a

#print axioms Ledger.compress
#print axioms recover
end
end SigmaSequence
