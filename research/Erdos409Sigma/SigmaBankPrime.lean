import SigmaRemovePlane
import SigmaCertificatesAvoid

/-! Choose an auxiliary prime from a bounded list with a prescribed uniform cost and no bad slopes. -/

namespace SigmaBank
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
open SigmaLinear (Plane Family Batch Box GoodAt Works limit degreeSum rootIndex heightIndex index_pos allowance rational)
open SigmaCertificates (Constraint)
variable {I J : Type} {z : ℕ → I → ℕ} {c₀ : I → ℕ → Prop} {d₀ : ℕ}

def root (k n : ℕ) := Nat.nthRoot (rootIndex 2 k) n

lemma top (k : ℕ) : Tendsto (root k) atTop atTop :=
  tendsto_atTop.2 fun m =>
    (eventually_ge_atTop (m^rootIndex 2 k)).mono fun _ h =>
      (Nat.le_nthRoot_iff (index_pos 2 k).ne').mpr h

lemma prime (l : Tendsto N u atTop) (k : ℕ) {f : ℕ → ℕ → Prop} (x : Constraint u N f) :
    ∃ p : ℕ → ℕ,Small u N plain p ∧ ∃ C : ℕ,∀ᶠ i in u,
      (p i).Prime ∧ root k (N i)<p i ∧ p i≤C*root k (N i) ∧ f i (p i) := by
  obtain ⟨d,g⟩ := x
  let r := heightIndex 2 k d
  choose! V w using fun n (h : 0<root k n) => SigmaLinear.batch (r+1) h
  have m : ∀ᶠ i in u,∃ p∈V (N i),f i p := by
    filter_upwards [g,(top k |>.comp l).eventually (eventually_gt_atTop 1)] with i a b
    obtain ⟨n,t,y,j⟩ := a
    obtain ⟨p,s,e⟩ := SigmaLinear.avoid (w (N i) (by exact Nat.lt_trans one_pos b))
      b t (y.trans (SigmaLinear.scale 2 k d (N i) rfl b))
    exact ⟨p,s,j p e⟩
  choose! p a b using fun i (e : ∃ p∈V (N i),f i p) => e
  refine ⟨p,?_,2^(r+1),?_⟩
  · intro h
    refine ⟨fun n _ => V n,?_,m.mono a⟩
    filter_upwards [(top k).eventually (eventually_gt_atTop 0),eventually_ge_atTop ((r+1)^h)]
      with n e z _
    rwa [(w n e).1]
  filter_upwards [m,(top k |>.comp l).eventually (eventually_gt_atTop 0)] with i h q
  exact ⟨((w _ q).2 _ (a i h)).1,((w _ q).2 _ (a i h)).2.1,
    ((w _ q).2 _ (a i h)).2.2,b i h⟩

#print axioms top
#print axioms prime
end
end SigmaBank
