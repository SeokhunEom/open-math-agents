import SigmaSparseBreadth

/-! Independence of the output pair follows from distinctness there and two remaining transitions. The same pair excludes thin projections from either input. -/

namespace SigmaLabels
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
open SigmaGenericPair (pair generic Balanced)
open SigmaFrameSample (Visit)
open SigmaBracketBound (Window cubic_bound original)
open SigmaNewton (Row)
variable {u : Ultrafilter ℕ} {N q a r b z c v f C : ℕ → ℕ}

lemma forward {m q a r b D : ℕ} (g : Window D m q a r b) : Row true D m q a r b := by
  refine ⟨⟨g.edge.src.lq,g.upper.1⟩,⟨g.edge.src.la,g.upper.2.1⟩,⟨g.edge.dst.lq,g.upper.2.2.1⟩,
    ⟨g.edge.dst.la,g.upper.2.2.2⟩,?_⟩
  exact (show b*r^2+1=(a+1)*(q^2+q+1) from g.edge.eq).trans (mul_comm _ _)

lemma reverse {m q a r b D : ℕ} (g : Window D m q a r b) : Row false D m a q r b := by
  have e := forward g
  exact ⟨e.hy,e.hx,e.hr,e.hb,g.edge.eq⟩

lemma cross (l : Tendsto N u atTop) (p : SigmaEnvelope.Cap C) (d : Full u N)
    (e : Distinct u N q a) (t : Distinct u N r b)
    (g : ∀ᶠ i in u,Visit (C (N i)) (N i) (q i) (a i) (r i) (b i) (z i) (c i) (v i) (f i)) :
    SigmaCross.Row u C N q a r b z c v f := by
  have w : ∀ᶠ i in u,Balanced (N i) (r i,b i) := by
    filter_upwards [g,l.eventually p.cube] with i s h
    have m := s.t.e.src.scale
    have j := s.t.w
    exact ⟨cubic_bound m h s.w.upper.2.2.1,cubic_bound m h s.w.upper.2.2.2,
      z i,c i,v i,f i,s.t.s,s.t.t,by omega⟩
  have a' : AlgebraicIndependent (Base l) (pair u r b) := original (generic l (d.diffuse t) w)
  exact ⟨g,d.diffuse e,broad l p d e a' (g.mono fun _ s => forward s.w),
    broad l p d e.swap a' (g.mono fun _ s => reverse s.w)⟩

#print axioms forward
#print axioms reverse
#print axioms cross
end
end SigmaLabels
