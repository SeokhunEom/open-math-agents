import SigmaRangeSlice

/-! An unshifted interior window supplies all local estimates up to half its middle length. -/

namespace SigmaRange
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
variable {y : U u} {t : Track u N}
open SigmaPackBox (Low Fit width controlled)
variable {B K : ℕ → ℕ} {I J : Type} {Z : I → U u}


open SigmaProbes
open SigmaCorrespondence (Step)
open SigmaRewind (Series Middle Center)
open SigmaForecast (point state Duo Vec readAt Law InBox Tested Source Rigid Program)
open SigmaSharp (belongs)
variable {s : Series u N} {G H : ℕ → ℕ}
open SigmaReach (Slow Stage Early roundUp dyadic listed_round bucket)
variable {R P : ℕ → ℕ} {X Y : Type}
open SigmaReach (afterAt observe row level startAt nextAt box bounds)
open SigmaRemove (Enough)

variable (z : Ready s p) (x : Room s b)
include z x

lemma Ready.step : ∀ᶠ i in u,SigmaThreeMin.Step (N i) (observe s.Q p b i)
    (observe s.A p b i) (observe s.Q p (b+1) i) (observe s.A p (b+1) i) := by
  simpa only [Series.track,zero_add,startAt,nextAt] using!
    (s.track (z.center x).center).step 0

lemma Ready.single :
    ∀ᶠ i in u,(observe s.A p b i).Prime ∧ (observe s.Q p b i).Prime ∧
      N i < observe s.A p b i ∧ N i < observe s.Q p b i ∧
      level s p b i ≤ N i^5 ∧ observe s.Q p b i%3=2 := by
  simpa only [Series.track,startAt] using! (s.track (z.center x).center).single 0

lemma Ready.independent (l : Tendsto N u atTop) :
    AlgebraicIndependent (Tables l) (pair u (observe s.A p b) (observe s.Q p b)) := by
  simpa only [Series.track,startAt] using! (z.plane l x).free 0

lemma Ready.edge : SigmaForecast.transition (row s p b) (row s p (b+1)) :=
  SigmaBracketBound.step (z.step x)

variable (L : Tendsto N u atTop)

lemma Ready.cap : Cap u N (observe s.A p b) (observe s.Q p b) := by
  simpa only [Series.track,startAt] using! (s.track (z.center x).center).cap 0

lemma Ready.many :
    Broad u N (SigmaTables.input (observe s.A p b) (observe s.Q p b)) := by
  simpa only [Series.track,startAt] using! (s.track (z.center x).center).many 0

lemma Ready.run :
    ∀ᶠ i in u,Chain (N i) (b i) (afterAt s.A p i) (afterAt s.Q p i) := by
  filter_upwards [s.good,x,z.middle] with i q e y
  refine ⟨fun j _ => q.1 (p i+j) (by omega),?_⟩
  intro j h
  simp only [afterAt,tail,←add_assoc]
  exact q.2 (p i+j) (by omega)

include L in
lemma Ready.near :
    ∀ᶠ i in u,level s p 0 i≤level s p b i ∧ level s p b i≤2*level s p 0 i := by
  filter_upwards [z.run x,x,s.short 2,
    s.top.eventually (eventually_ge_atTop 10),L.eventually (eventually_gt_atTop 0)] with i q e bound a h
  apply SigmaThick.near h q
  apply le_trans _ bound
  nlinarith only [e,a]

lemma Ready.caps :
    (∀ᶠ i in u,observe s.A p b i≤N i^5) ∧ ∀ᶠ i in u,observe s.Q p b i≤N i^5 := by
  rw [←eventually_and]
  filter_upwards [z.single x] with i m
  obtain ⟨a,q,_,_,v,_⟩ := m
  exact ⟨(Nat.le_mul_of_pos_right _ (pow_pos q.pos _)).trans v,
    (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ a.pos).trans v)⟩

include L in
lemma Ready.boxed :
    ∀ᶠ i in u,0<box s p i ∧ box s p i≤N i^5 ∧ box s p i*N i^2≤4*level s p b i ∧
      observe s.A p b i≤box s p i ∧ observe s.Q p b i≤box s p i := by
  filter_upwards [L.eventually (eventually_ge_atTop 2),z.single x,z.single (Room.zero s),
    z.near x L] with i n e z y
  exact bounds n e.2.2.1 e.2.2.2.1 y.1 y.2 rfl z.2.2.2.2.1

#print axioms Ready.step
#print axioms Ready.single
#print axioms Ready.independent
#print axioms Ready.edge
#print axioms Ready.cap
#print axioms Ready.many
#print axioms Ready.run
#print axioms Ready.near
#print axioms Ready.caps
#print axioms Ready.boxed
end
end SigmaRange
