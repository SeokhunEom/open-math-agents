import SigmaStripExcess

/-! Transport the positive excess to each copy at the same scale. -/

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
open SigmaSharedFrame (Plane plane_map transport)
open SigmaExcess (Chart point mult excess Row)
variable {I : Type} {u v : Ultrafilter ℕ} {N q a f M : ℕ → ℕ} {l : Tendsto N u atTop}
variable {p t : ℝ} {x : I → U u}

lemma project_small {y : U u} (s : y∈small (rate_top l))
    (m : Tendsto M v atTop) (h : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i)) :
    pull h y∈small (rate_top m) := by
  rw [←show liftQ u y.rep=y from mk_rep _] at s ⊢
  rw [SigmaCopies.pull_mk]
  obtain ⟨k,w⟩ := mk_mem_bddHeight.mp s
  apply mk_mem_bddHeight.mpr
  refine ⟨k,?_⟩
  filter_upwards [e,h.eventually w] with i t o
  unfold rate
  rw [t]
  exact o

lemma Spike.project (s : Spike l q a t) (m : Tendsto M v atTop)
    (h : Tendsto f v u) (e : ∀ᶠ i in v,M i=N (f i)) : Spike m (q ∘ f) (a ∘ f) t := by
  obtain ⟨b,c,P,S,X,Y,R,C,D,hP,hX,dq,da,es,ey,o,g,w⟩ := s
  obtain ⟨d,p⟩ := SigmaSharedFrame.extend (pull h) D
  refine ⟨?_,?_,P ∘ f,S ∘ f,X ∘ f,Y ∘ f,R ∘ f,C ∘ f,d,?_,?_,?_,?_,?_,?_,
    fun i => o _,h.eventually g,?_⟩
  · rw [←pull_at h]
    exact project_small (l:=l) b m h e
  · rw [←pull_at h]
    exact project_small (l:=l) c m h e
  · rw [←pull_at h,←pull_at h,←SigmaCopies.pull_mk h,plane_map]
    exact hP
  · rw [←pull_at h,←pull_at h,←SigmaCopies.pull_mk h,plane_map]
    exact hX
  · rw [←pull_at h,p,dq,map_zero]
  · rw [←pull_at h,p,da,map_one]
  · rw [←SigmaCopies.pull_mk h,←SigmaCopies.pull_mk h,p,es]
  · rw [←SigmaCopies.pull_mk h,←SigmaCopies.pull_mk h,p,ey]
  filter_upwards [e,h.eventually w] with i a b
  unfold rate
  rw [a]
  exact b

#print axioms project_small
#print axioms Spike.project
end
end SigmaStrip
