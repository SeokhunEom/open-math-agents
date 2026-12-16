import SigmaSharedFrameAll

/-! Negligible excess preserves lightness, both at finite places and at infinity. -/

namespace SigmaSaturation
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}

theorem transferLight (l : Tendsto N u atTop) (h : Light l (liftQ u X))
    (b : Tiny u (rate N) (fun i => excess (X i) (Y i))) : Light l (liftQ u Y) := by
  have d := cheap_mk.mp (mem_regular.mp h.1)
  have t := fits_mk.mp h.2
  constructor
  · apply mem_regular.mpr
    apply cheap_mk.mpr
    exact (b.add (d.mul (rate_top l) (by norm_num : (0:ℝ)≤2))).mono
      (.of_forall fun i => (control (X i) (Y i)).1)
  apply fits_mk.mpr
  apply ((t.add b).add d).mono
  exact .of_forall fun i => by linarith only [(control (X i) (Y i)).2]

lemma twice (h : fits u N (liftQ u X)) : ∀ᶠ i in u,height (X i)≤2*rate N i := by
  filter_upwards [fits_mk.mp h 1 one_pos] with i hi
  linarith only [hi]

lemma moderate (z : Tendsto f v u) (h : fits u N x) (l : Tendsto N u atTop) :
    pull z x∈small (rate_top (l.comp z)) := by
  have e : liftQ u x.rep=x := mk_rep x
  have b := z.eventually (twice (X:=x.rep) (e.symm ▸ h))
  rw [←e,pull_mk]
  apply mk_mem_bddHeight.mpr
  exact ⟨2,b⟩

#print axioms transferLight
#print axioms twice
#print axioms moderate
end
end SigmaSaturation

/-! Heights are bounded on the algebraic extension of each copied coordinate pair. -/

namespace SigmaSaturation
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}
variable {D₀ : Derivation ℚ (U u) (U u)}

lemma polynomial {H : ℕ → ℝ} (t : Tendsto H v atTop) {z q a : U v}
    (hq : q∈small t) (ha : a∈small t) (p : IsAlgebraic (Plane q a) z) : z∈small t := by
  have l : (Plane q a).toSubfield ≤ small t := by
    apply adjoin_le_subfield
    · rintro _ ⟨r,rfl⟩
      exact SubfieldClass.ratCast_mem _ r
    rintro _ (rfl|e)
    · exact hq
    rwa [Set.mem_singleton_iff.mp e]
  obtain ⟨P,hP,e⟩ := p
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  exact SigmaVojta.closed t (algebraMap (Plane q a) (U v)) (fun x => l x.property) P hP e

variable (d : Copies u N q a k)

include d in
lemma anchor (l : Tendsto N u atTop) (hq : fits u N (variableAt u q)) :
    variableAt d.v (q ∘ d.f)∈small (rate_top (l.comp d.anchor)) := by
  rw [←pull_at d.anchor]
  exact moderate d.anchor hq l

include d in
lemma inputs (l : Tendsto N u atTop) (ha : fits u N (variableAt u a)) (j : Fin k) :
    pull (d.proj j) (variableAt u a) ∈ small (rate_top (l.comp d.anchor)) := by
  have h := (d.proj j).eventually (twice ha)
  rw [pull_at,variableAt]
  apply mk_mem_bddHeight.mpr
  refine ⟨2,?_⟩
  filter_upwards [h,d.same] with i hi e
  change height (a (d.g j i):ℚ)≤2*log (N (d.f i))
  rw [←(e j).1]
  exact hi

include d in
lemma copies (l : Tendsto N u atTop)
    (hq : fits u N (variableAt u q)) (ha : fits u N (variableAt u a))
    (e : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) x) (j : Fin k) :
    pull (d.proj j) x ∈ small (rate_top (l.comp d.anchor)) := by
  apply polynomial _ (anchor d l hq) (inputs d l ha j)
  rw [←d.shared j,plane_map]
  exact e

#print axioms polynomial
#print axioms anchor
#print axioms inputs
#print axioms copies
end
end SigmaSaturation

/-! A fixed excess on one fibre-rich sample would bound the number of copies. -/

namespace SigmaSaturation
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}
variable {D₀ : Derivation ℚ (U u) (U u)}

def along (d : Copies u N q a k) (X : ℕ → ℚ) (i : ℕ) (j : Fin k) := X (d.g j i)

theorem bound (d : Copies u N q a k) (l : Tendsto N u atTop) (nq : ∀ᶠ i in u,N i≤ q i)
    (hq : fits u N (variableAt u q)) (ha : fits u N (variableAt u a))
    (dq : D₀ (variableAt u q)=0) (da : D₀ (variableAt u a)=1)
    (hp : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u P))
    (hx : IsAlgebraic (Plane (variableAt u q) (variableAt u a)) (liftQ u X))
    (es : D₀ (liftQ u P)=liftQ u S) (ey : D₀ (liftQ u X)=liftQ u Y)
    (cp : ∀ m,1≤ C m) (fee : Tiny u (rate N) (fun i => Real.log (C (N i))))
    (g : ∀ᶠ i in u,Row (C (N i)) (a i) (P i) (S i) (X i) (Y i) (R i))
    (bad : ∀ᶠ i in u,δ*rate N i≤ excess (X i) (R i*Y i)) : k*δ≤6 := by
  let F := fun j => pull (d.proj j)
  have ai : AlgebraicIndependent ℚ (tuple (variableAt d.v (q ∘ d.f)) (fun j => F j (variableAt u a))) := by
    simp only [F,pull_at]
    exact d.ind
  obtain ⟨K,_,_,_,f,b,w,t,p,s,x,y,m,r,fw,ft,fp,fs,fx,fy⟩ := realize
    (g:=F) (rate_top (l.comp d.anchor)) ai d.shared (anchor d l hq) (inputs d l ha)
    (copies d l hq ha hp) (copies d l hq ha hx) hp hx dq da
  let Q := fun i => (q (d.f i):ℚ)
  let A := along d (fun i => (a i:ℚ))
  have z : Display f w t p s x y Q A (along d P) (along d S) (along d X) (along d Y) := by
    refine ⟨fw,fun j => (ft j).trans (pull_at (d.proj j) a),
      fun j => (fp j).trans (pull_mk (d.proj j) P),?_,fun j => (fx j).trans (pull_mk (d.proj j) X),?_⟩
    · intro j
      rw [fs,es]
      exact pull_mk (d.proj j) S
    intro j
    rw [fy,ey]
    exact pull_mk (d.proj j) Y
  rw [←Fintype.card_fin k]
  apply SigmaSharedBound.count (R:=along d R) (C:=fun i => C (N (d.f i))) m z r (fun i => cp _)
  · have z := d.anchor.eventually (nq.and (l.eventually (eventually_gt_atTop 0)))
    filter_upwards [z,eventually_all.mpr (fun j => (d.proj j).eventually g),d.same] with i hi hj hsame
    refine ⟨by unfold Q;exact_mod_cast (hi.2.trans_le hi.1).ne',?_⟩
    intro j
    simp only [←(hsame j).1]
    exact hj j
  · exact fun ε p => d.anchor.eventually (fee ε p)
  · exact d.anchor.eventually (twice hq)
  filter_upwards [d.same,eventually_all.mpr (fun j => (d.proj j).eventually bad)] with i hi h
  intro j
  change δ*rate N (d.f i) ≤ _
  unfold rate
  rw [←(hi j).1]
  exact h j

#print axioms bound
end
end SigmaSaturation

/-! Arbitrarily many copies exclude positive normalized excess. -/

namespace SigmaSaturation
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}
variable {D₀ : Derivation ℚ (U u) (U u)}

theorem tiny (l : Tendsto N u atTop) (d : SigmaDense.Rich u N q a)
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
  obtain ⟨k,hk⟩ := exists_nat_gt (6/ε)
  obtain ⟨c⟩ := SigmaCopies.copy l n d k
  apply (div_lt_iff₀ e).mp hk |>.not_ge
  exact bound c l (n.mono fun _ p => p.1) hq ha dq da hp hx es ey cp fee g
    ((Ultrafilter.eventually_not.mpr h).mono fun _ r => le_of_not_ge r)

lemma light_zero (l : Tendsto N u atTop) : Light l 0 := by
  refine ⟨zero_mem _,?_⟩
  rw [←map_zero (liftQ u),fits_mk]
  apply (Tiny.const (rate_top l) (height (0:ℚ))).mono
  filter_upwards [(rate_top l).eventually (eventually_ge_atTop 0)] with i hi
  exact sub_le_self _ hi

#print axioms tiny
#print axioms light_zero
end
end SigmaSaturation

/-! The normalized derivative preserves the height and denominator bounds on the algebraic plane. -/

namespace SigmaSaturation
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound SigmaCopies
open SigmaSharedFrame SigmaLookup SigmaExcess SigmaGenericPair SigmaDenominators SigmaBracketBound
open Real (log)

variable {u v : Ultrafilter ℕ} {N q a : ℕ → ℕ} {l : Tendsto N u atTop}
variable {Q A P S X Y R : ℕ → ℚ} {f : ℕ → ℕ} {C : ℕ → ℝ} {δ : ℝ}
variable {x y : U u} {k : ℕ}
variable {D₀ : Derivation ℚ (U u) (U u)}

theorem derivative (l : Tendsto N u atTop) (d : SigmaDense.Rich u N q a)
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

#print axioms derivative
end
end SigmaSaturation
