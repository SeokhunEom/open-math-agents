import SigmaStripEliminate

/-! A derivative estimate with variable first coordinate, assuming local avoidance of bounded families of curves. -/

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
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}
variable {D₀ : Derivation ℚ (U u) (U u)}
open SigmaSaturation (transferLight light_zero twice)

theorem tiny (l : Tendsto N u atTop) (d : Wide u N q a)
    (n : ∀ᶠ i in u,N i≤ q i ∧ N i≤ a i)
    (hq : fits u N (variableAt u q)) (ha : fits u N (variableAt u a))
    (dq : D₀ (variableAt u q)=0) (da : D₀ (variableAt u a)=1)
    (hp : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u P))
    (hx : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u X))
    (es : D₀ (liftQ u P)=liftQ u S) (ey : D₀ (liftQ u X)=liftQ u Y)
    (cp : ∀ m,1≤ C m) (fee : Tiny u (rate N) (fun i => Real.log (C (N i))))
    (g : ∀ᶠ i in u,Row (C (N i)) (a i) (P i) (S i) (X i) (Y i) (R i)) :
    Tiny u (rate N) (fun i => excess (X i) (R i*Y i)) := by
  intro ε e
  by_contra h
  have v : Spike l q a (ε/2) := by
    refine ⟨mk_mem_bddHeight.mpr ⟨2,twice hq⟩,mk_mem_bddHeight.mpr ⟨2,twice ha⟩,
      P,S,X,Y,R,(C ∘ N),D₀,hp,hx,dq,da,es,ey,fun _ => cp _,g,?_⟩
    filter_upwards [Ultrafilter.eventually_not.mpr h,fee (ε/2) (half_pos e)] with i hi f
    rw [Function.comp_apply]
    linarith only [hi,f]
  exact d.exclude (n.mono fun _ r => r.1) hq v (half_pos e)

theorem derivative (l : Tendsto N u atTop) (d : Wide u N q a)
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
  by_cases z : D₀ x=0
  · rw [z,mul_zero]
    exact light_zero l
  have nz : x≠0 := by intro e;exact z (by rw [e,map_zero])
  let v := fun w : ℕ → ℕ => fun i => (w i:ℚ)
  let P := v b*(v r)^2
  have e : liftQ u P=variableAt u b*variableAt u r^2 := by
    rw [show P=v b*(v r)^2 from rfl,map_mul,map_pow]
    rfl
  have ex : liftQ u x.rep=x := mk_rep x
  have ey : liftQ u (D₀ x).rep=D₀ x := mk_rep _
  have f : ∀ᶠ i in u,Row (C (N i)) (a i) (P i) (v s i) (x.rep i) ((D₀ x).rep i) (v r i) := by
    have tx := mk_ne_zero.mp (ne_of_eq_of_ne ex nz)
    have ty := mk_ne_zero.mp (ne_of_eq_of_ne ey z)
    filter_upwards [tx,ty,n,g,l.eventually (eventually_gt_atTop 0)] with i ix iy bnd hi np
    exact ⟨ix,iy,a i,b i,s i,r i,np.trans_le bnd.2,hi.1,hi.2.2.1,hi.2.1,hi.2.2.2.1,
      hi.2.2.2.2,rfl,rfl,rfl,rfl⟩
  have B := tiny l d n hq ha dq da (P:=P) (X:=x.rep) (Y:=(D₀ x).rep) (S:=v s) (R:=v r)
    (by rwa [e]) (by rwa [ex]) (by rw [e,es];rfl) (by rw [ex,ey]) cp fee f
  have t := transferLight (Y:=v r*(D₀ x).rep) (X:=x.rep) l (by rwa [ex]) B
  rw [map_mul,ey] at t
  exact t

#print axioms tiny
#print axioms derivative
end
end SigmaStrip
