import SigmaCrossPlane

/-! Local variation in either output suffices for the two partial estimates if the third coordinate is algebraic. -/

namespace SigmaCross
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
open SigmaGenericPair
open SigmaBracketBound hiding axes
open SigmaStrip (Wide)
open SigmaThreeMin (Step phi disc)
open SigmaTwoPartials

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ → ℕ}
variable {P Q : Partial l} {x y : U u}



structure Data (u : Ultrafilter ℕ) (N q a r b : ℕ → ℕ) : Prop where
  diffuse : Diffuse u N q a
  first : Broad u N q a r b
  second : Broad u N a q r b

theorem plane_derivative {C : ℕ → ℝ} {D₀ : Derivation ℚ (U u) (U u)} (l : Tendsto N u atTop) (d : PlaneTest u N q a)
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
  obtain ⟨y,o,j⟩ := d
  exact derivative l o j n hq ha dq da hp es cp fee g hx h

theorem partials (cp : SigmaEnvelope.Cap C) (d : Data u N q a r b)
    (hr : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (variableAt u r))
    (e : ∀ᶠ i in u, Window (C (N i)) (N i) (q i) (a i) (r i) (b i))
    (h : SigmaBracketBound.axes P Q (pair u q a))
    (m : x∈fieldAt (Set.range (pair u q a))) (f : Light l x) :
    Light l (variableAt u r*P x) ∧ Light l (variableAt u r*Q x) := by
  have g := e.mono fun _ i => i.edge
  have t := state (step g)
  have v := slopes g h
  have nz : variableAt u r≠0 := (large (x:=r) l (e.mono fun _ i => i.edge.dst.lq.le)).1
  have hb := div_mem (mem_acl.mpr t) (pow_mem (mem_acl.mpr hr) 2)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ nz)] at hb
  have R : Reach u q a r := reach hr
  have B : Reach u q a b := reach (y:=b) (mem_acl.mp hb)
  have n : ∀ m, 1≤ (C m:ℝ) := cp.unit
  have hq := SigmaEnvelope.Cap.light l cp (x:=q) (e.mono fun _ i => ⟨i.edge.src.lq,i.upper.1⟩)
  have ha := SigmaEnvelope.Cap.light l cp (x:=a) (e.mono fun _ i => ⟨i.edge.src.la,i.upper.2.1⟩)
  rw [fieldAt,SigmaTwoPartials.range] at m
  have p : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) x := mem_acl.mp m
  constructor
  · rw [swap] at p t
    refine plane_derivative l (d.second.plane R.swap B.swap) (g.mono fun _ i => ⟨i.src.la.le,i.src.lq.le⟩)
      ha.2 hq.2 (D₀:=dv P) h.2.1 h.1 t v.1 n (cp.cheap l) ?_ p f
    filter_upwards [e,l.eventually cp.triple] with i w j
    refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,by unfold SigmaTwoPartials.slope;positivity,
      unit_slope w.edge j w.upper.2.1,?_⟩
    exact_mod_cast w.upper.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)
  refine plane_derivative l (d.first.plane R B) (g.mono fun _ i => ⟨i.src.lq.le,i.src.la.le⟩)
    hq.2 ha.2 (D₀:=dv Q) h.2.2.1 h.2.2.2 t v.2 n (cp.cheap l) ?_ p f
  filter_upwards [e] with i w
  refine ⟨w.edge.dst.ap.pos,w.edge.dst.qp.pos,Nat.succ_pos _,w.edge.unit_b.2.symm,?_⟩
  exact_mod_cast w.upper.2.1.trans (Nat.mul_le_mul_left _ w.edge.dst.lq.le)

theorem third (l : Tendsto N u atTop) {B : ℕ → ℕ} (cp : SigmaEnvelope.Cap B)
    (d : Data u N q a r b) (h : ∀ᶠ i in u, Window (B (N i)) (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent (Base l) (pair u q a) ∧
      Transcendental (Plane (variableAt u q) (variableAt u a)) (variableAt u r) := by
  have w : ∀ᶠ i in u,SigmaGenericPair.Balanced (N i) (q i,a i) := by
    filter_upwards [h,l.eventually cp.cube] with i e g
    have m := e.edge.src.scale
    obtain ⟨v,y,hv⟩ := e.next
    exact ⟨cubic_bound m g e.upper.1,cubic_bound m g e.upper.2.1,
      r i,b i,v,y,e.edge,hv,e.away⟩
  have ai : Generic l 100 (pair u q a) := generic l d.diffuse w
  have li := original ai
  refine ⟨li,fun alg => ?_⟩
  obtain ⟨P,Q,j,m⟩ := axes_exist li
  have xq := SigmaEnvelope.Cap.light l cp (x := q) (h.mono fun i e => ⟨e.edge.src.lq,e.upper.1⟩)
  have xa := SigmaEnvelope.Cap.light l cp (x := a) (h.mono fun i e => ⟨e.edge.src.la,e.upper.2.1⟩)
  have xr := SigmaEnvelope.Cap.light l cp (x := r) (h.mono fun i e => ⟨e.edge.dst.lq,e.upper.2.2.1⟩)
  have xb := SigmaEnvelope.Cap.light l cp (x := b) (h.mono fun i e => ⟨e.edge.dst.la,e.upper.2.2.2⟩)
  have rb := large (x := b) l (h.mono fun i e => e.edge.dst.la.le)
  have v := step (h.mono fun i e => e.edge)
  apply SigmaJacobianClosure.impossible ai j m (h.mono fun _ e => e.edge.dst.lq.le)
    xq xa xr xb rb.1 rb.2 v (fun _ k => partials cp d alg h j k.1 k.2)
  rw [fieldAt,SigmaTwoPartials.range]
  exact mem_acl.mpr alg

theorem flexible (l : Tendsto N u atTop) {B : ℕ → ℕ} (cp : SigmaEnvelope.Cap B)
    (d : Data u N q a r b) (h : ∀ᶠ i in u, Window (B (N i)) (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent ℚ (SigmaJacobianClosure.triple (variableAt u q) (variableAt u a) (variableAt u r)) := by
  obtain ⟨p,t⟩ := third l cp d h
  let : IsScalarTower ℚ (Base l) (U u) := IsScalarTower.of_algebraMap_eq fun t => by simp
  change AlgebraicIndependent ℚ (Sum.elim (pair u q a) (fun _ : Unit => variableAt u r))
  rw [ai_sum_iff,algebraicIndependent_unique_type_iff (ι:=Unit),SigmaTwoPartials.range]
  exact ⟨p.restrictScalars (algebraMap ℚ (Base l)).injective,t⟩

#print axioms plane_derivative
#print axioms partials
#print axioms third
#print axioms flexible
end
end SigmaCross
