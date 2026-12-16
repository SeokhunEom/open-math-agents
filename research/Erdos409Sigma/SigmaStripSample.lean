import SigmaStripPartial

/-! Either repeated coordinates or wide strips supply the two normalized derivatives on the algebraic plane. -/

namespace SigmaStripSample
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
open SigmaSharedFrame (Plane)
open SigmaGenericPair SigmaBracketBound
open SigmaStrip (Wide)
open SigmaThreeMin (Step phi disc)
open SigmaTwoPartials

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}
variable {P Q : Partial l} {x y : U u}

def Spread (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) := Rich u N q a ∨ Wide u N q a

structure Data (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) : Prop where
  diffuse : Diffuse u N q a
  first : Spread u N q a
  second : Spread u N a q

theorem derivative {C : ℕ → ℝ} {D₀ : Derivation ℚ (U u) (U u)} (l : Tendsto N u atTop) (d : Spread u N q a)
    (n : ∀ᶠ i in u,N i≤ q i ∧ N i≤ a i)
    (hq : fits u N (variableAt u q)) (ha : fits u N (variableAt u a))
    (dq : D₀ (variableAt u q)=0) (da : D₀ (variableAt u a)=1)
    {r b s : ℕ → ℕ}
    (hp : IsAlgebraic (Plane (variableAt u q) (variableAt u a))
      (variableAt u b*variableAt u r^2))
    (es : D₀ (variableAt u b*variableAt u r^2)=variableAt u s)
    (cp : ∀ m,1≤ C m) (fee : Tiny u (rate N) (fun i => Real.log (C (N i))))
    (g : ∀ᶠ i in u,0< b i ∧ 0< r i ∧ 0< s i ∧
      (r i).Coprime (s i) ∧ (a i:ℝ)≤ C (N i)*r i)
    (hx : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) x)
    (h : Light l x) : Light l (variableAt u r*D₀ x) := by
  rcases d with d|d
  · exact SigmaSaturation.derivative l d n hq ha dq da hp es cp fee g hx h
  exact SigmaStrip.derivative l d n hq ha dq da hp es cp fee g hx h

theorem partials (cp : SigmaEnvelope.Cap C) (d : Data u N q a)
    (e : ∀ᶠ i in u, Window (C (N i)) (N i) (q i) (a i) (r i) (b i))
    (h : SigmaBracketBound.axes P Q (pair u q a))
    (m : x∈fieldAt (Set.range (pair u q a))) (f : Light l x) :
    Light l (variableAt u r*P x) ∧ Light l (variableAt u r*Q x) := by
  have g := e.mono fun _ i => i.edge
  have t := state (step g)
  have v := slopes g h
  have n : ∀ m, 1≤ (C m:ℝ) := cp.unit
  have hq := SigmaEnvelope.Cap.light l cp (x:=q) (e.mono fun _ i => ⟨i.edge.src.lq,i.upper.1⟩)
  have ha := SigmaEnvelope.Cap.light l cp (x:=a) (e.mono fun _ i => ⟨i.edge.src.la,i.upper.2.1⟩)
  rw [fieldAt,SigmaTwoPartials.range] at m
  have p : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) x := mem_acl.mp m
  constructor
  · rw [swap] at p t
    refine derivative l d.second (g.mono fun _ i => ⟨i.src.la.le,i.src.lq.le⟩)
      ha.2 hq.2 (D₀:=dv P) h.2.1 h.1 t v.1 n (cp.cheap l) ?_ p f
    filter_upwards [e,l.eventually cp.triple] with i w j
    refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,by unfold SigmaTwoPartials.slope;positivity,
      unit_slope w.edge j w.upper.2.1,?_⟩
    exact_mod_cast w.upper.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)
  refine derivative l d.first (g.mono fun _ i => ⟨i.src.lq.le,i.src.la.le⟩)
    hq.2 ha.2 (D₀:=dv Q) h.2.2.1 h.2.2.2 t v.2 n (cp.cheap l) ?_ p f
  filter_upwards [e] with i w
  refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,Nat.succ_pos _,w.edge.unit_b.2.symm,?_⟩
  exact_mod_cast w.upper.2.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)

#print axioms derivative
#print axioms partials
end
end SigmaStripSample
