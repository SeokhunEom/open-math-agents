import SigmaStripWidths

/-! A strip containing samples off every bounded collection of curves supplies one normalized derivative on the original triple field. -/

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
variable {u v : Ultrafilter ℕ} {N q a r f g h : ℕ → ℕ}
variable {l : Tendsto N u atTop} {x : Fin 3 → U u}
open SigmaDirections (Direction)

lemma labeled {J : Type} {c : ℕ → J} (p : Tendsto f v u) (y : U u)
    (k : J → ℕ) (e : k ∘ c=f) : pull p y∈fieldOf v c := by
  refine ⟨y.rep ∘ k,?_⟩
  change liftQ v (y.rep ∘ (k ∘ c))=_
  rw [e,←SigmaCopies.pull_mk p,mk_rep]

theorem Wide.direction (l : Tendsto N u atTop) (s : Wide u N q a)
    (ai : AlgebraicIndependent ℚ x)
    (b : ∀ {v : Ultrafilter ℕ} {M f : ℕ → ℕ} (l' : Tendsto M v atTop)
      (h : Tendsto f v u), (∀ᶠ i in v,M i=N (f i)) →
      Arm l' (pull h ∘ x) (variableAt v (q ∘ f)) (variableAt v (a ∘ f))
        (variableAt v (r ∘ f))) :
    Direction l x (variableAt u q) (variableAt u a) (variableAt u r) := by
  obtain ⟨d⟩ := s.project
  let k := l.comp d.p
  have h := b k d.p (.of_forall fun _ => rfl)
  have g := b k d.b ((d.near 1).mono fun _ t => t.1)
  have eq := (d.near 1).mono fun _ t => t.2.1
  have w := b k d.c eq
  have F := d.second.free h.sat.ind (fun i => labeled d.p (x i) id rfl)
  let c := fun i => (d.x i,d.y i)
  have y (i) : two (pull d.p ∘ x) (variableAt d.v (q ∘ d.y)) (variableAt d.v (a ∘ d.y)) i
      ∈fieldOf d.v c := by
    rcases i with ((i|_)|_)
    · exact labeled d.p (x i) Prod.fst rfl
    · exact from_label _ c (q ∘ Prod.snd)
    exact from_label _ c (a ∘ Prod.snd)
  have G := d.third.free (F.ai h.sat.ind) y
  obtain ⟨o,p,t⟩ := d.moves l
  obtain ⟨D,z,e,n⟩ := arm h.sat h.base g w o p t F G
  obtain ⟨δ,v,hδ⟩ := SigmaPullback.descend l k d.c eq ai n
  rw [←pull_at d.c] at z
  rw [←pull_at d.c,←pull_at d.c] at e
  have mq := w.base
  have ma := w.input
  rw [←pull_at d.c] at mq ma
  refine ⟨δ,(pull d.c).injective ?_,(pull d.c).injective ?_,v⟩
  · rw [hδ _ ((reflects _).mp mq),map_zero,z]
  rw [hδ _ ((reflects _).mp ma),e]

#print axioms labeled
#print axioms Wide.direction
end
end SigmaStrip
