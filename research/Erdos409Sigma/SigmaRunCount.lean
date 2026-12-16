import SigmaRunPattern

/-! A power saving for the number of transitions admitting two more affine images. There is no restriction on the length of the run or where the images occur. -/

namespace SigmaLong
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
open SigmaDense (level AtLevel)
open SigmaTurning (Run)
open SigmaShift (Free)
open SigmaFibres (ProperAt)
variable {u : Ultrafilter ℕ} {N H : ℕ → ℕ} {Q A : ℕ → ℕ → ℕ}
variable {T : ℕ → Finset ℕ} {d k m t j : ℕ}
open SigmaEnvelope (Cap)
variable {B : ℕ → ℕ}

def Tagged (B N H : ℕ) (Q A : ℕ → ℕ) (i : ℕ) :=
  i<H ∧ Pattern B N (Q i) (A i) (Q (i+1)) (A (i+1))

def Count (N B : ℕ) :=
  ∀ (H : ℕ) (Q A : ℕ → ℕ), Run N H Q A → ∀ S : Finset ℕ,
    (∀ i∈S,Tagged B N H Q A i) → S.card^(threshold+1)<N^threshold

set_option exponentiation.threshold 200641 in
lemma bounded (p : Cap B) (w : ∀ m,∀ i∈T m,Run m (H m) (Q m) (A m))
    (v : ∀ m,∀ i∈T m,Tagged (B m) m (H m) (Q m) (A m) i) :
    ∀ᶠ m in atTop,(T m).card^(threshold+1)< m^threshold := by
  by_contra z
  have y : ∃ᶠ m in atTop,m^threshold ≤ (1*(T m).card)^(threshold+1) := by
    simpa only [Filter.Frequently,not_le,one_mul] using z
  obtain ⟨u,s,l,g⟩ := at_positions y
  have j := position s g l w (j:=0) (fun m i a => (v m i a).1.le)
  have k := position s g l w (j:=1) (fun m i a => (v m i a).1)
  have e : ∀ᶠ i in u,i∈SigmaDense.support T := s
  apply exclude l p j k
  · filter_upwards [e] with i h
    exact (w _ _ h).step _ (v _ _ h).1
  · filter_upwards [e] with i h
    have a := (w _ _ h).row _ (v _ _ h).1
    exact ⟨a.lowQ,a.primeQ⟩
  filter_upwards [e] with i h
  exact (v _ _ h).2

set_option exponentiation.threshold 200641 in
theorem count (p : Cap B) : ∀ᶠ m in atTop,Count m (B m) := by
  have f (m) : ∃ (S : Finset ℕ) (H : ℕ) (Q A : ℕ → ℕ),
      (∀ i∈S,Run m H Q A) ∧ (∀ i∈S,Tagged (B m) m H Q A i) ∧
      (S.card^(threshold+1)< m^threshold → Count m (B m)) := by
    by_cases h : Count m (B m)
    · exact ⟨∅,0,0,0,by simp,by simp,fun _ => h⟩
    unfold Count at h
    push Not at h
    obtain ⟨H,Q,A,w,S,g,b⟩ := h
    exact ⟨S,H,Q,A,fun _ _ => w,g,fun f => (f.not_ge b).elim⟩
  choose T H Q A w v t using f
  exact (bounded p w v).mono fun m => t m

theorem uniform : ∃ d M : ℕ,0<d ∧
    ∀ N ≥ M,∀ B : ℕ,0<B → B^d≤N → Count N B := by
  apply SigmaStripCover.diagonal (P:=fun _ n b => Count n b) (fun _ _ _ _ _ _ h => h)
  exact fun _ p => ⟨1,count p⟩

#print axioms bounded
#print axioms count
#print axioms uniform
end
end SigmaLong
