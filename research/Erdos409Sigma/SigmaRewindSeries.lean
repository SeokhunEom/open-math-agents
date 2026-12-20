import SigmaRewindFailure
import SigmaRewindRecover

/-! A quartic chain of superlogarithmic but subpower length, avoiding power-saving lists at every position. -/

namespace SigmaRewind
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

structure Series (u : Ultrafilter ℕ) (N : ℕ → ℕ) where
  M : ℕ → ℕ
  A : ℕ → ℕ → ℕ
  Q : ℕ → ℕ → ℕ
  long : ∀ C : ℕ,∀ᶠ i in u,C*size (N i) ≤ M i
  short : ∀ d : ℕ,∀ᶠ i in u,(M i+1)^d ≤ N i
  good : ∀ᶠ i in u,Chain (N i) (8*M i+8) (A i) (Q i)
  bound : ∀ ε : ℝ,0<ε → ∀ᶠ i in u,∀ j ≤ 8*M i+8,
    log (A i j)+2*log (Q i j)-4*rate N i ≤ ε*rate N i
  wide : ∀ (k : ℕ) (V : ℕ → Finset ℕ),(∀ᶠ n in atTop,(V n).card^(k+1) ≤ n^k) →
    ∀ᶠ i in u,∀ j ≤ 8*M i+8,A i j*Q i j^2∉V (N i)

variable {s : Series u N}

def Center (s : Series u N) (p : ℕ → ℕ) (k : ℕ) :=
  ∀ᶠ i in u,s.M i ≤ p i ∧ p i ≤ k*s.M i

lemma Series.top (s : Series u N) : Tendsto s.M u atTop :=
  tendsto_atTop.mpr fun C => (s.long C).mono fun _ h =>
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h

lemma Center.up (h : Center s p j) (b : j≤k) : Center s p k :=
  h.mono fun _ w => ⟨w.1,w.2.trans (Nat.mul_le_mul_right _ b)⟩

lemma Center.room (h : Center s p 6) (v : ℤ) :
    ∀ᶠ i in u,0 ≤ (p i:ℤ)+v ∧ atZ p v i ≤ 7*s.M i := by
  filter_upwards [h,s.top.eventually (eventually_ge_atTop v.natAbs)] with i b g
  unfold atZ
  omega

#print axioms Series.top
#print axioms Center.up
#print axioms Center.room
end
end SigmaRewind
