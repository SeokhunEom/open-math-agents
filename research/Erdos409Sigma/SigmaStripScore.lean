import SigmaStripStep

/-! A lower bound on a logarithmic determinant after local choices, stable under adjoining one column. -/

namespace SigmaStrip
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
open ArithmeticJacobian hiding logdet
open SigmaSum
variable {I J T : Type} {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {L R : ℝ} {A : J → I → ℚ} {D : J → ℚ} {z w : T → ℚ}

def Score (L : ℝ) (A : J → I → ℚ) (D : J → ℚ) :=
  ∃ f : Place ℚ → ℝ,HasMean f L ∧
    ∀ v : Place ℚ,∃ j,f v≤ log (v.abv (D j))-penalty v (A j)

lemma Score.enlarge (a : Score L A D) (b : Score R (fun j (_ : Unit) => z j) w)
    (nd : ∀ j,D j≠0) (nw : ∀ t,w t≠0) :
    Score (L+R) (fun j : J × T => extend (A j.1) (z j.2)) (fun j => D j.1*w j.2) := by
  obtain ⟨f,h,p⟩ := a
  obtain ⟨g,t,q⟩ := b
  refine ⟨_,h.add t,?_⟩
  intro v
  obtain ⟨i,hi⟩ := p v
  obtain ⟨j,hj⟩ := q v
  refine ⟨(i,j),?_⟩
  change f v+g v≤ log (v.abv (D i*w j))-penalty v (extend (A i) (z j))
  change g v≤ log (v.abv (w j))-fee (z j) v at hj
  rw [map_mul,Real.log_mul (v.abv.pos (nd i)).ne' (v.abv.pos (nw j)).ne']
  linarith only [hi,hj,SigmaRelativeBudget.split (A i) (z j) v]

lemma singleton {q : ℚ} (h : q≠0) :
    Score (-SigmaUltralog.cost q) (fun (_ _ : Unit) => q) (fun _ => 1/q) := by
  have e := (hasMean_log (1/q)).sub (fee_mean h)
  rw [zero_sub] at e
  exact ⟨_,e,fun _ => ⟨(),le_rfl⟩⟩

lemma Score.upper [Finite J] [Finite I] (h : Score L A D) (n : ∀ j i,A j i≠0)
    (b : ∀ s : Place ℚ → J, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (D (s v))) - penalty v (A (s v))) ≤ R) : L≤ R := by
  obtain ⟨f,h,p⟩ := h
  choose s hs using p
  have a : HasMean (fun v : Place ℚ => log (v.abv (D (s v)))-penalty v (A (s v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (D (s v)))-penalty v (A (s v)))) :=
    ⟨(finiteSupport_log D s).sub (finiteSupport_penalty n s),rfl⟩
  exact (h.le a hs).trans (b s)

lemma row {C : ℝ} {a p s x y r : ℚ} (c : 1≤ C) (h : SigmaExcess.Row C a p s x y r) :
    Score (SigmaExcess.excess x (r*y)-log C)
      (fun j (_ : Unit) => SigmaExcess.point a p x j) (SigmaExcess.mult a p s x y) := by
  have e := ((SigmaExcess.earn_mean x (r*y)).sub (hasMean_arch (log C))).sub (hasMean_log r)
  rw [sub_zero] at e
  exact ⟨_,e,h.pick c⟩

#print axioms Score.enlarge
#print axioms singleton
#print axioms Score.upper
#print axioms row
end
end SigmaStrip
