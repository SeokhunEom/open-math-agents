import SigmaRewindInterior
import SigmaQuarticListAll

/-! Minimize the length required for a quartic hitting list to obtain a subpower bound. -/

namespace SigmaRemove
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
open SigmaWidePath (Tables suffix)
open SigmaRecurrence (atStep Follows companion block)
open SigmaTrack (read read_iff atZ Interior word word_suffix size tail failure)
open SigmaCorrespondence (Linear)
open SigmaTrack3 (Track)
open SigmaTripleStep (Cap)
open SigmaGenericPair (pair)
variable {d e m n j k : ℕ} {M p b q a r : ℕ → ℕ} {A Q : ℕ → ℕ → ℕ}
variable {c : Fin (d+1) → constants l} {v w : ℤ}
variable {x y : U u} {t : Track u N}
open SigmaRewind (Series Center Middle)
variable {s : Series u N}
open SigmaTurning (Frame total)
open SigmaRigidPaths (Matches)
variable {h : ℕ} {L : Finset (ℕ → Frame)} {T Y : ℕ → ℕ} {K : ℕ → ℕ}

def Targets (n k : ℕ) :=
  ∀ W : Finset (Polynomial ℚ),W.card^400≤n → (∀ P∈W,P.natDegree=4) →
    ∃ J : Finset (ℕ × ℕ),J.card^400≤n^399 ∧ SigmaQuarticList.Captures n k W J

def span (n : ℕ) := if h : ∃ k,Targets n k then Nat.find h else 0

lemma span_ok : ∀ᶠ n in atTop,Targets n (span n) := by
  filter_upwards [SigmaQuarticList.pairs 1 (by decide)] with n t
  have h : ∃ k,Targets n k := ⟨n,t n (by simp)⟩
  rw [span,dite_eq_left h]
  exact Nat.find_spec h

lemma span_bound (d : ℕ) : ∀ᶠ n in atTop,span n^d≤n := by
  by_cases z : d=0
  · subst d
    simpa only [pow_zero] using (eventually_ge_atTop (1:ℕ))
  filter_upwards [SigmaQuarticList.pairs (2*d) (by omega),eventually_ge_atTop (2^d)] with n t a
  let k := Nat.nthRoot d n
  have e : 2≤k := (Nat.le_nthRoot_iff z).mpr a
  have m : n≤k^(2*d) := by
    rw [pow_mul]
    have r : n < (k+1)^d := lt_of_not_ge fun b => Nat.not_succ_le_self k ((Nat.le_nthRoot_iff z).mpr b)
    exact r.le.trans (Nat.pow_le_pow_left (by nlinarith : k+1≤k^2) _)
  have h : ∃ j,Targets n j := ⟨k,t k m⟩
  rw [span,dite_eq_left h]
  exact (Nat.pow_le_pow_left (Nat.find_min' h (t k m)) d).trans (Nat.pow_nthRoot_le (.inl z))

def Enough (s : Series u N) := ∀ᶠ i in u,span (N i) ≤ s.M i

#print axioms span_ok
#print axioms span_bound
#print axioms Enough
end
end SigmaRemove
