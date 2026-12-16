import SigmaTwoPartialsAll

/-! The commutator supplies a second denominator bound. A two-by-two minor identity and the transition eliminate the denominator completely. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

lemma bracket (h : Function.Commute P Q) (s x : U u) :
    jac P Q s s x=s*P (s*Q x)-s*Q (s*P x) := by
  rw [jac,Derivation.leibniz,Derivation.leibniz,h x]
  simp only [smul_eq_mul]
  ring

lemma determinant (P Q : Partial l) (s x y : U u) :
    s*jac P Q s x y=(s*P x)*(s*Q y)-(s*Q x)*(s*P y) := by
  rw [jac]
  ring

lemma minor (P Q : Partial l) (s x y : U u) :
    (s*Q s)*jac P Q s x y=(s*Q x)*jac P Q s s y-(s*Q y)*jac P Q s s x := by
  simp only [jac]
  ring

lemma bezout (eq : t*s^2+1=(v+1)*(w^2+w+1))
    (dq : Q w=0) (da : Q v=1) :
    ((v+1)*(s*Q t)-t*s)*s+((v+1)*(2*t))*(s*Q s)=1 := by
  have z := congrArg Q eq
  simp only [map_add,Derivation.map_one_eq_zero,Derivation.leibniz,Derivation.leibniz_pow,
    smul_eq_mul,nsmul_eq_mul,dq,da] at z
  norm_num at z
  linear_combination (v+1)*z - eq

lemma cancel (eq : t*s^2+1=(v+1)*(w^2+w+1)) (dq : Q w=0) (da : Q v=1)
    (mv : v∈regular l) (ms : s∈regular l) (mt : t∈regular l) (ft : s*Q t∈regular l)
    (g : s*x∈regular l) (e : (s*Q s)*x∈regular l) : x∈regular l := by
  have m := add_mem mv (one_mem (regular l))
  have b := add_mem (mul_mem (sub_mem (mul_mem m ft) (mul_mem mt ms)) g)
    (mul_mem (mul_mem m (mul_mem (show (2:U u)∈regular l from ofNat_mem _ _) mt)) e)
  rw [←mul_assoc _ s x,←mul_assoc _ (s*Q s) x,←add_mul,bezout eq dq da,one_mul] at b
  exact b

#print axioms bracket
#print axioms determinant
#print axioms minor
#print axioms bezout
#print axioms cancel
end
end SigmaJacobianClosure

/-! The archimedean estimate saves the full height of the next prime. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

open SigmaExcess

lemma size_height (p : ℚ) : size p≤ height p := by
  rw [split_height,den_eq]
  exact le_add_of_nonneg_left (cost_pos p)

lemma real_bound {f g h i j : ℚ} {n R : ℕ} {ε : ℝ}
    (np : 0< n) (b : n≤ R) (e : 0< ε)
    (a₁ : height f-log n≤ ε*log n) (a₂ : height g-log n≤ ε*log n)
    (a₃ : height h-log n≤ ε*log n) (a₄ : height i-log n≤ ε*log n)
    (t : (R:ℚ)*j=f*g-h*i) :
    height j-log n≤ SigmaDenominators.cost j+log 2+2*ε*log n := by
  have n0 : 0≤ log n := Real.log_nonneg (by exact_mod_cast np)
  have r0 := np.trans_le b
  have l : log n≤ log R := Real.log_le_log (by positivity) (by exact_mod_cast b)
  have k : 0≤ log 2 := Real.log_nonneg (by norm_num)
  have u : size (f*g-h*i)≤ log 2+2*log n+2*ε*log n := by
    apply (size_sub _ _).trans
    rw [add_assoc]
    apply add_le_add le_rfl
    apply max_le
    · linarith only [size_mul f g,size_height f,size_height g,a₁,a₂]
    linarith only [size_mul h i,size_height h,size_height i,a₃,a₄]
  rw [split_height,den_eq]
  have m : size j≤ log 2+log n+2*ε*log n := by
    have nn : 0≤ log 2+log n+2*ε*log n := by positivity
    apply max_le nn
    by_cases z : j=0
    · simpa [z] using nn
    have w := (show log (((R:ℚ)*j:ℚ):ℝ)≤ size ((R:ℚ)*j) from le_max_right ..)
    rw [←t] at u
    rw [Rat.cast_mul,Rat.cast_natCast,Real.log_mul (by positivity) (by exact_mod_cast z)] at w
    linarith only [l,w,u]
  linarith only [m]

#print axioms size_height
#print axioms real_bound
end
end SigmaJacobianClosure

/-! Pass the archimedean estimate to the ultrafield and add back a negligible denominator. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

theorem light_det {f g h i j : U u} (l : Tendsto N u atTop) (p : ∀ᶠ k in u,N k≤ r k)
    (e : variableAt u r*j=f*g-h*i) (a₁ : fits u N f) (a₂ : fits u N g)
    (a₃ : fits u N h) (a₄ : fits u N i) (rj : j∈regular l) : Light l j := by
  have z : ∀ᶠ k in u,(r k:ℚ)*j.rep k=f.rep k*g.rep k-h.rep k*i.rep k := by
    have m : liftQ u ((fun k => (r k:ℚ))*j.rep)=liftQ u (f.rep*g.rep-h.rep*i.rep) := by
      rw [map_mul,map_sub,map_mul,map_mul,liftQ,mk_rep,mk_rep,mk_rep,mk_rep,mk_rep]
      exact e
    exact mk_eq_mk.mp m
  refine ⟨rj,?_⟩
  intro ε e
  have v : 0< ε/4 := by positivity
  have d := mem_regular.mp rj
  filter_upwards [z,p,l.eventually (eventually_gt_atTop 0),a₁ _ v,a₂ _ v,a₃ _ v,a₄ _ v,
    d _ v,Tiny.const (rate_top l) (log 2) _ v] with k m b n g₁ g₂ g₃ g₄ u w
  have o := real_bound n b v g₁ g₂ g₃ g₄ m
  unfold rate at *
  linarith only [o,u,w]

#print axioms light_det
end
end SigmaJacobianClosure

/-! Closure of the whole normalized Jacobian at all finite places from closure along the two coordinate directions. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

def space (l : Tendsto N u atTop) (z : Bool → U u) :=
  {x | x∈fieldAt (Set.range z) ∧ Light l x}

def Preserves (z : Bool → U u) (s : U u) (P : Partial l) :=
  ∀ x∈space l z,s*P x∈space l z

lemma lift_partial (ms : s∈fieldAt (Set.range z))
    (hp : ∀ i,P (z i)=0 ∨ P (z i)=1)
    (n : ∀ x∈space l z,Light l (s*P x)) : Preserves z s P := by
  intro x hx
  exact ⟨mul_mem ms (SigmaBracketBound.closed Set.subset_union_right hp hx.1),n x hx⟩

lemma integral (ax : SigmaBracketBound.axes P Q z) (h : Function.Commute P Q)
    (lp : Preserves z s P) (lq : Preserves z s Q)
    (eq : t*s^2+1=(z false+1)*((z true)^2+z true+1))
    (mv : z false∈space l z) (ms : s∈space l z) (mt : t∈space l z)
    (mx : x∈space l z) (my : y∈space l z) : jac P Q s x y∈regular l := by
  have p (v) (m : v∈space l z) := (lp v m).2.1
  have q (v) (m : v∈space l z) := (lq v m).2.1
  have j (v) (m : v∈space l z) : jac P Q s s v∈regular l := by
    rw [bracket h]
    exact sub_mem (p _ (lq _ m)) (q _ (lp _ m))
  apply cancel eq ax.2.2.1 ax.2.2.2 mv.2.1 ms.2.1 mt.2.1 (q _ mt)
  · rw [determinant]
    exact sub_mem (mul_mem (p _ mx) (q _ my)) (mul_mem (q _ mx) (p _ my))
  rw [minor]
  exact sub_mem (mul_mem (q _ mx) (j _ my)) (mul_mem (q _ my) (j _ mx))

#print axioms lift_partial
#print axioms integral
end
end SigmaJacobianClosure

/-! Finite-dimensionality, spectral obstruction and the normalized derivative bounds preclude an algebraic next prime. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

theorem impossible (ai : Generic l 100 z) (ax : SigmaBracketBound.axes P Q z)
    (h : Function.Commute P Q) (p : ∀ᶠ k in u,N k≤ r k)
    (mw : Light l (z true)) (mv : Light l (z false)) (ms : Light l (variableAt u r))
    (mt : Light l t) (nt : t≠0) (ht : t⁻¹∉regular l)
    (eq : t*variableAt u r^2+1=(z false+1)*((z true)^2+z true+1))
    (d : ∀ x∈space l z,Light l (variableAt u r*P x) ∧ Light l (variableAt u r*Q x))
    (j : variableAt u r∈fieldAt (Set.range z)) : False := by
  let S := space l z
  have i : Set.range z ⊆ (Base l : Set (U u)) ∪ Set.range z := Set.subset_union_right
  have dim : FiniteDimensional (Base l) (Submodule.span (Base l) S) :=
    SigmaDenominators.span ai S (Set.range z) (Set.finite_range z) (fun _ m => mem_acl.mp m.1)
      (fun _ m => within i m.1) (fun _ m => m.2.1) (fun _ m => m.2.2)
  have m (v) : z v∈fieldAt (Set.range z) := le_acl _ (subset_adjoin ℚ _ ⟨v,rfl⟩)
  obtain ⟨ns,hs⟩ := large l p
  have e := cofactor (m true) (m false) j ns eq
  obtain ⟨x,hx,y,hy,out⟩ := obstruction h S (fun _ k => k.2.1) dim
    ⟨m true,mw⟩ ⟨m false,mv⟩ ⟨j,ms⟩ ⟨e,mt⟩ ns nt hs ht eq (ax.norm _)
  have lp : Preserves z (variableAt u r) P := by
    refine lift_partial j ?_ (fun x hx => (d x hx).1)
    rintro (_|_)
    · exact Or.inl ax.2.1
    exact Or.inr ax.1
  have lq : Preserves z (variableAt u r) Q := by
    refine lift_partial j ?_ (fun x hx => (d x hx).2)
    rintro (_|_)
    · exact Or.inr ax.2.2.2
    exact Or.inl ax.2.2.1
  have b := integral ax h lp lq eq ⟨m false,mv⟩ ⟨j,ms⟩ ⟨e,mt⟩ hx hy
  exact out ⟨ax.member i j hx.1 hy.1,light_det l p (determinant P Q _ x y)
    (lp _ hx).2.2 (lq _ hy).2.2 (lq _ hx).2.2 (lp _ hy).2.2 b⟩

#print axioms impossible
end
end SigmaJacobianClosure

/-! The third prime cannot be algebraic over the first pair. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

theorem third (l : Tendsto N u atTop) {B : ℕ → ℕ} (cp : SigmaEnvelope.Slow B)
    (d : Sample u N q a) (h : ∀ᶠ i in u, Window (B (N i)) (N i) (q i) (a i) (r i) (b i)) :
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
  have xq := SigmaEnvelope.Slow.light l cp (x := q) (h.mono fun i e => ⟨e.edge.src.lq,e.upper.1⟩)
  have xa := SigmaEnvelope.Slow.light l cp (x := a) (h.mono fun i e => ⟨e.edge.src.la,e.upper.2.1⟩)
  have xr := SigmaEnvelope.Slow.light l cp (x := r) (h.mono fun i e => ⟨e.edge.dst.lq,e.upper.2.2.1⟩)
  have xb := SigmaEnvelope.Slow.light l cp (x := b) (h.mono fun i e => ⟨e.edge.dst.la,e.upper.2.2.2⟩)
  have rb := large (x := b) l (h.mono fun i e => e.edge.dst.la.le)
  have v := step (h.mono fun i e => e.edge)
  apply impossible ai j m (h.mono fun _ e => e.edge.dst.lq.le)
    xq xa xr xb rb.1 rb.2 v (fun _ k => normalize cp d h j k.1 k.2)
  rw [fieldAt,SigmaTwoPartials.range]
  exact mem_acl.mpr alg

#print axioms third
end
end SigmaJacobianClosure

/-! Algebraic independence of the three consecutive prime coordinates over the rationals. -/

namespace SigmaJacobianClosure
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaSharedBound
open SigmaSharedFrame SigmaLookup SigmaGenericPair SigmaDenominators SigmaBracketBound SigmaDense
open SigmaThreeMin (Step phi disc)
open Real (log)
open SigmaTwoPartials SigmaSum

variable {u : Ultrafilter ℕ} {N q a r b : ℕ → ℕ} {l : Tendsto N u atTop} {C : ℕ}
variable {P Q : Partial l} {x y : U u}
variable {w v s t : U u} {z : Bool → U u} {A : Set (U u)}

abbrev triple {K : Type} (q a r : K) :=
  Sum.elim (fun j : Bool => if j then q else a) (fun _ : Unit => r)

theorem flexible (l : Tendsto N u atTop) {B : ℕ → ℕ} (cp : SigmaEnvelope.Slow B)
    (d : Sample u N q a) (h : ∀ᶠ i in u, Window (B (N i)) (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent ℚ (triple (variableAt u q) (variableAt u a) (variableAt u r)) := by
  obtain ⟨p,t⟩ := third l cp d h
  let : IsScalarTower ℚ (Base l) (U u) := IsScalarTower.of_algebraMap_eq fun t => by simp
  change AlgebraicIndependent ℚ (Sum.elim (pair u q a) (fun _ : Unit => variableAt u r))
  rw [ai_sum_iff,algebraicIndependent_unique_type_iff (ι:=Unit),SigmaTwoPartials.range]
  exact ⟨p.restrictScalars (algebraMap ℚ (Base l)).injective,t⟩

theorem independent (l : Tendsto N u atTop) (cp : 0< C)
    (d : Sample u N q a) (h : ∀ᶠ i in u, Window C (N i) (q i) (a i) (r i) (b i)) :
    AlgebraicIndependent ℚ (triple (variableAt u q) (variableAt u a) (variableAt u r)) :=
  flexible l (SigmaEnvelope.constant cp) d h

#print axioms flexible
#print axioms independent
end
end SigmaJacobianClosure
