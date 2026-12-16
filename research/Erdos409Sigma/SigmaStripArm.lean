import SigmaStripFields

/-! Differentiate over the last of three triples and use both preceding triples for descent. -/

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
open SigmaDirections (Direction)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x y v : Fin 3 → U u} {p m n q a r t : U u}

structure Arm (l : Tendsto N u atTop) (x : Fin 3 → U u) (q a r : U u) : Prop where
  sat : Saturated l x
  base : q∈Hull x
  input : a∈Hull x
  scale : r∈Hull x
  price : Grade l q 1
  added : ∀ {I : Type} [Fintype I] (w : I → U u) (δ : Derivation ℚ (U u) (U u)),
    Saturated l w → q∈Hull w → Fiber w a δ →
      Hull x≤ Hull (extend w a) ∧ Control l (Hull (extend w a)) δ r

lemma Arm.join (g : Arm l y q a r) (h : Saturated l x) (s : p∈Hull x)
    (b : Shift l p q) (e : Free x q a) : Hull y≤ Hull (two x q a) := by
  have z := b.adjoin h s g.price e.left
  obtain ⟨d,k⟩ := coordinates (e.ai h.ind)
  exact (g.added (extend x q) (d (.inr ())) z (axis (extend x q) (.inr ())) (fiber k)).1

theorem arm (h : Saturated l x) (s : p∈Hull x) (b : Arm l y m n t) (c : Arm l v q a r)
    (sm : Shift l p m) (sq : Shift l p q) (mq : Shift l m q)
    (f : Free x m n) (e : Free (two x m n) q a) : Direction l v q a r := by
  have g := b.join h s sm f
  have i := e.restrict (show Hull x≤ Hull (two x m n) from early)
  have j := e.restrict g
  have zx := sq.adjoin h s c.price i.left
  have zy := mq.adjoin b.sat b.base c.price j.left
  obtain ⟨d,k⟩ := coordinates (e.ai (f.ai h.ind))
  let D := d (.inr ())
  have o : Fiber (extend (two x m n) q) a D := fiber k
  have ko {w : Fin 3 → U u} (j : Hull w≤ Hull (two x m n)) : Fiber (extend w q) a D := by
    refine ⟨fun t => o.zero (add_le (j.trans inc)
      (axis (extend (two x m n) q) (.inr ())) (axis (extend w q) t)),o.own⟩
  have dx := ko (w:=x) early
  have dy := ko g
  obtain ⟨A,B⟩ := c.added _ _ zx (axis (extend x q) (.inr ())) dx
  have H := (c.added _ _ zy (axis (extend y q) (.inr ())) dy).1
  refine ⟨r • D,?_,?_,?_,?_⟩
  · change r*D q=0
    rw [show D q=0 from dx.zero (axis (extend x q) (.inr ())),mul_zero]
  · change r*D a=r
    rw [dx.own,mul_one]
  · intro z hz
    exact mul_mem c.scale (meet_pair c.sat.ind A H (f.interchange e h.ind) b.base b.input
      (FiberStable dx (A hz)) (FiberStable dy (H hz)))
  intro z hz
  exact B z (A hz)

#print axioms Arm.join
#print axioms arm
end
end SigmaStrip
