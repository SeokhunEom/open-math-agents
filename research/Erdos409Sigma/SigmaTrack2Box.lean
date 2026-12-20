import SigmaStackDiagonal

/-! One box of rational coordinates suffices at all fixed offsets of the two-sided chain. -/

namespace SigmaTrack3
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
open SigmaTables (exps expansion witness)
open SigmaCoding3 (Quad)
open SigmaWidePath (Tables suffix indexed select)
open SigmaConvert3 (Idx State transform)
open SigmaGenericPair (pair)
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
open SigmaTripleStep (space chart Free Independent Cap Limited)
open SigmaJac3 (triple)
open SigmaTables (coords)
open SigmaThreeMin (Step)
variable {v w : ℤ}
open SigmaSharp (belongs)
open SigmaPackBox (Low Fit width controlled)
open SigmaTables (ringAt)
variable {t : Track u N} {W : Submodule (constants l) (U u)}
variable {x y s Y : U u} {i : ℤ}

variable (t : Track u N) (v : ℤ)

lemma Track.single :
    ∀ᶠ i in u,(t.A v i).Prime ∧ (t.Q v i).Prime ∧
      N i < t.A v i ∧ N i < t.Q v i ∧ t.A v i*(t.Q v i)^2 ≤ N i^5 ∧ t.Q v i%3=2 := by
  filter_upwards [t.chain v] with i c
  obtain ⟨y,z,_,_,f,a,b,g⟩ := c.1 0 (by decide)
  simpa only [suffix,Nat.cast_zero,add_zero] using
    And.intro y (And.intro z (And.intro a (And.intro b (And.intro g f))))

lemma Track.many : Broad u N (SigmaTables.input (t.A v) (t.Q v)) := by
  have h (A : ℤ → ℕ → ℕ) : atIndex (suffix A v) 0=A v := by
    funext i
    simp [atIndex,suffix]
  simpa only [h] using SigmaSharp.pair_broad (t.pairs v)

def Track.value (i : ℕ) := t.A v i*(t.Q v i)^2

lemma Track.across (l : Tendsto N u atTop) (w : ℤ) (e : v ≤ w) :
    ∀ᶠ i in u,t.value v i ≤ t.value w i ∧ t.value w i ≤ 2*t.value v i := by
  let m := (w-v).toNat
  have f : v+(m:ℤ)=w := by dsimp [m];omega
  filter_upwards [l.eventually (eventually_ge_atTop (10*m)),l.eventually (eventually_gt_atTop 0),
    t.run v m] with i a b c
  simpa only [suffix,Nat.cast_zero,add_zero,f,Track.value] using SigmaThick.near b c a

lemma Track.ratio (l : Tendsto N u atTop) (w : ℤ) :
    ∀ᶠ i in u,t.value v i ≤ 2*t.value w i := by
  rcases le_total v w with b|b
  · filter_upwards [t.across v l w b] with i k
    omega
  exact (t.across w l v b).mono fun _ h => h.2

def Track.box (t : Track u N) (i : ℕ) := (2*t.value 0 i)/((N i)^2)

lemma Track.bound_box (l : Tendsto N u atTop) : ∀ᶠ i in u,t.box i ≤ N i^5 := by
  filter_upwards [l.eventually (eventually_ge_atTop 2),t.single 0] with i k h
  have p : 0 < N i := by omega
  have v : t.value 0 i ≤ N i^5 := h.2.2.2.2.1
  apply Nat.le_of_mul_le_mul_right _ (pow_pos p 2)
  exact (Nat.div_mul_le_self _ _).trans ((Nat.mul_le_mul (by nlinarith only [k] : 2 ≤ (N i)^2) v).trans
    (by rw [mul_comm]))

#print axioms Track.single
#print axioms Track.many
#print axioms Track.across
#print axioms Track.ratio
#print axioms Track.bound_box
end
end SigmaTrack3
