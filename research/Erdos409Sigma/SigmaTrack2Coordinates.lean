import SigmaTrack2Box

/-! All coordinates of the track satisfy the initial height bound. -/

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

lemma Track.boxed (l : Tendsto N u atTop) :
    ∀ᶠ i in u,t.A v i ≤ t.box i ∧ t.Q v i ≤ t.box i ∧
      0 < t.box i ∧ t.box i*(N i)^2 ≤ 4*(t.A v i*(t.Q v i)^2) := by
  filter_upwards [t.single v,t.ratio v l 0,t.ratio 0 l v,l.eventually (eventually_gt_atTop 0)]
    with i h e f p
  obtain ⟨a,_,j,r,_⟩ := h
  have x : t.A v i ≤ t.box i := (Nat.le_div_iff_mul_le (pow_pos p 2)).mpr
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left r.le 2)).trans e)
  have z : t.Q v i ≤ t.box i := by
    refine (Nat.le_div_iff_mul_le (pow_pos p 2)).mpr (le_trans ?_ e)
    rw [sq,Track.value,sq]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul j.le r.le)).trans (by ring_nf;exact le_rfl)
  refine ⟨x,z,a.pos.trans_le x,(Nat.div_mul_le_self _ _).trans ?_⟩
  unfold Track.value at f ⊢
  omega

lemma Track.low (l : Tendsto N u atTop) :
    Low u t.box (variableAt u (t.A v)) ∧ Low u t.box (variableAt u (t.Q v)) := by
  rw [Low,Low,←eventually_and]
  filter_upwards [t.boxed v l,eventually_rep_mk u (fun i => (t.A v i:ℚ)),
    eventually_rep_mk u (fun i => (t.Q v i:ℚ))] with i g x y
  exact ⟨⟨_,g.1,x⟩,⟨_,g.2.1,y⟩⟩

lemma Track.nz : variableAt u (t.Q v) ≠0 :=
  SigmaPlace.prime_nz ((t.single v).mono fun _ h => h.2.1)

lemma Track.edge :
    SigmaCorrespondence.Step (variableAt u (t.A v)) (variableAt u (t.Q v))
      (variableAt u (t.A (v+1))) (variableAt u (t.Q (v+1))) :=
  SigmaBracketBound.step (t.step v)

#print axioms Track.boxed
#print axioms Track.low
#print axioms Track.nz
#print axioms Track.edge
end
end SigmaTrack3
