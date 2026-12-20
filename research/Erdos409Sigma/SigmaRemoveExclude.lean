import SigmaRemoveScale

/-! Uniform broadness rules out a short list of quartic marks throughout the interior. -/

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

lemma cut {j : ℕ} (a : j+k ≤ m) (w : Chain n m T Y) :
    SigmaTurning.Run n k (tail Y j) (tail T j) := by
  apply SigmaTrack3.turn
  refine ⟨fun r _ => w.1 (j+r) (by omega),?_⟩
  intro r g
  simp only [tail,←add_assoc]
  exact w.2 (j+r) (by omega)

set_option exponentiation.threshold 512 in
lemma exclude (l : Tendsto N u atTop) (r : Enough s) (h : Center s p 6) (v : ℤ)
    {W : ℕ → Finset (Polynomial ℚ)}
    (a : ∀ᶠ n in atTop,(W n).card^400≤n ∧ ∀ P∈W n,P.natDegree=4)
    (f : ∀ᶠ i in u,SigmaStateList.Mark (N i) (W (N i)) ((s.track h).Q v i)
      ((s.track h).A v i)) : False := by
  obtain ⟨m,x⟩ := eventually_atTop.mp (span_ok.and a)
  choose! J b g using fun n (u : m≤n) => (x n u).1 (W n) (x n u).2.1 (x n u).2.2
  let V := fun n => (J n).image fun z => z.2*z.1^2
  have z : ∀ᶠ n in atTop,(V n).card^(399+1)≤n^399 :=
    (eventually_ge_atTop m).mono fun n t =>
      (Nat.pow_le_pow_left card_image_le _).trans (b n t)
  obtain ⟨i,t,d,c,o,q,u⟩ := ((s.wide 399 V z).and (f.and (s.good.and (r.and
    ((h.room v).and (l.eventually (eventually_ge_atTop m))))))).exists
  obtain ⟨j,k,w⟩ := g (N i) u _ _ (cut (j:=atZ p v i) (by omega) c) (by
    simpa only [tail,add_zero] using! d)
  exact t (atZ p v i+j) (by omega) (mem_image_of_mem (fun z => z.2*z.1^2) w)

#print axioms cut
#print axioms exclude
end
end SigmaRemove
