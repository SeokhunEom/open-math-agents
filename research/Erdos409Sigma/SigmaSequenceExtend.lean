import SigmaQuotaTotal
import SigmaParcelPrefixes

/-! Replacement by an equivalent generator remains valid on enlarging the ground field if the prime stays transcendental. -/

namespace SigmaSequence
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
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

lemma widen (h : E≤ F) (x : U u) : line E x≤ line F x :=
  acl_mono (adjoinSet_mono h (Set.Subset.refl _))

lemma change (h : E≤ F.acl) (m : a∈line E b) : a∈line F b := by
  have v := acl_mono (lower F b)
  rw [show (line F b).acl=line F b from acl_acl _] at v
  have s : E.adjoinSet {b}≤ line F b :=
    adjoinSet_le_iff.mpr ⟨h.trans v,Set.singleton_subset_iff.mpr (enters F b)⟩
  exact ((acl_mono s).trans (acl_acl _).le) m

lemma extend (h : E≤ F) (p : N u q∉F.acl) (g : Replaces E q r a) :
    Replaces F q r a := by
  obtain ⟨d,_,t,m,n,m₀,n₀,w,j⟩ := g
  have y : N u q∈line E a := t.symm ▸ enters E _
  have x : a∈line E (N u q) := t ▸ enters E _
  have b : a∉F.acl := by
    intro i
    have e := acl_mono (adjoinSet_le_iff.mpr
      ⟨h.trans (le_acl F),Set.singleton_subset_iff.mpr i⟩)
    exact p ((acl_acl F).le (e y))
  exact ⟨d,b,SigmaQuota.exchange (widen h _ x) b,m,n,m₀,n₀,w,acl_mono h j⟩

#print axioms widen
#print axioms change
#print axioms extend
end
end SigmaSequence
