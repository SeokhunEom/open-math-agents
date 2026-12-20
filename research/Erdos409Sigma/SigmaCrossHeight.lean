import SigmaCrossBounds

/-! Both prime coordinates lie in the box and the transported product controls its size. -/

namespace SigmaCrossPath
open SigmaCross (SmallChain independent budget scope room)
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
open SigmaCorrespondence (Triple)
open SigmaWidePath (Tables suffix indexed select)
open SigmaStateRules (input Form onForm)
open SigmaConvert (Idx State transform)
open MvPolynomial
variable {a q r b z : ℕ → ℕ} {A T : ℕ → ℕ → ℕ} {I J : Type} {d e k m n j : ℕ}
variable {p : ℕ → Form}
open SigmaCapacity (Window level)
open SigmaSharp (belongs)
open SigmaBand (cap margin slack)
open SigmaGenericPair (pair)
open SigmaTables (Partial bounded)
variable {P Q : Partial l} {v w : ℤ}
variable (t : Track d e u N) (v : ℤ)
open SigmaLocalization (fractions)
open SigmaPlace (place)
open SigmaTables (ringAt)
open SigmaControlled (Route)
open SigmaLocalization (chart chart_mem)
open SigmaPackBox (Low Fit)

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

#print axioms Track.boxed
#print axioms Track.low
end
end SigmaCrossPath
