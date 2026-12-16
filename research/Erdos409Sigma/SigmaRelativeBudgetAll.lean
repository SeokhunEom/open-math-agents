import SigmaVolumeModelAll

/-! One new independent variable, with a derivative fixing the original coordinates. -/

namespace SigmaRelativeBudget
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
open SigmaVolumeModel ArithmeticJacobian

variable {I J T E : Type} [Fintype I] [Field E] [CharZero E]
variable {x a : I → E} {y z : E} {d : I → Derivation ℚ E E} {δ : Derivation ℚ E E}
variable {w : I ⊕ Unit → Derivation ℚ E E}

abbrev extend {I A : Type} (a : I → A) (b : A) := Sum.elim a (fun _ : Unit => b)

structure Fiber (x : I → E) (y : E) (δ : Derivation ℚ E E) : Prop where
  fixed : ∀ i,δ (x i)=0
  own : δ y=1

omit [Fintype I] in
lemma grows (a : AlgebraicIndependent ℚ x) (h : y∉Hull x) :
    AlgebraicIndependent ℚ (extend x y) := by
  apply ai_sum_iff.mpr
  refine ⟨a,algebraicIndependent_unique_type_iff.mpr ?_⟩
  exact fun m => h (mem_acl.mpr m)

omit [Fintype I] in
lemma inc : Hull x≤ Hull (extend x y) := by
  apply acl_mono
  apply adjoin.mono
  rintro _ ⟨i,rfl⟩
  exact ⟨.inl i,rfl⟩

omit [Fintype I] in
lemma fiber (k : Coordinates (extend x y) w) : Fiber x y (w (.inr ())) := by
  constructor
  · intro i
    simpa only [extend,Sum.elim_inl,reduceCtorEq,↓reduceIte] using k.dual (.inr ()) (.inl i)
  simpa only [extend,Sum.elim_inr,↓reduceIte] using k.dual (.inr ()) (.inr ())

omit [Fintype I] in
lemma Fiber.zero (k : Fiber x y δ) (h : z∈Hull x) : δ z=0 := by
  apply deriv_zero_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨i,rfl⟩
  exact k.fixed i

omit [Fintype I] in
lemma Fiber.unique {δ' : Derivation ℚ E E} (k : Fiber x y δ)
    (s : Fiber x y δ') (h : z∈Hull (extend x y)) : δ z=δ' z := by
  apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨i,rfl⟩
  rcases i with i|i
  · exact (k.fixed i).trans (s.fixed i).symm
  exact k.own.trans s.own.symm

omit [Fintype I] in
lemma old (c : Coordinates x d) (k : Coordinates (extend x y) w) (h : z∈Hull x) (i : I) :
    w (.inl i) z=d i z := by
  apply deriv_eq_of_isAlgebraic_adjoin (mem_acl.mp h)
  rintro _ ⟨j,rfl⟩
  change w (.inl i) (extend x y (.inl j))=d i (x j)
  simp only [k.dual,c.dual,Sum.inl.injEq]

#print axioms grows
#print axioms inc
#print axioms fiber
#print axioms Fiber.zero
#print axioms Fiber.unique
#print axioms old
end
end SigmaRelativeBudget

/-! The added logarithmic column contributes precisely its derivative along the fibre divided by its value. -/

namespace SigmaRelativeBudget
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
open ArithmeticJacobian hiding logdet

variable {I J T E : Type} [Fintype I] [Field E] [CharZero E]
variable {x a : I → E} {y z : E} {d : I → Derivation ℚ E E} {δ : Derivation ℚ E E}
variable {w : I ⊕ Unit → Derivation ℚ E E}

lemma block (c : Coordinates x d) (k : Coordinates (extend x y) w) (h : Fiber x y δ)
    (b : ∀ j,a j∈Hull x) (p : z∈Hull (extend x y)) :
    ordinary w (extend a z)=ordinary d a*δ z := by
  let A := Matrix.of (fun i j => d i (a j))
  let B := Matrix.of (fun (i : I) (_ : Unit) => w (.inl i) z)
  let D := Matrix.of (fun (_ _ : Unit) => δ z)
  have e : (Matrix.of fun i j => w i (extend a z j))=Matrix.fromBlocks A B 0 D := by
    ext (i|i) (j|j)
    · exact old c k (b j) i
    · rfl
    · exact (fiber k).zero (b j)
    exact (fiber k).unique h p
  have t := Matrix.det_fromBlocks_zero₂₁ A B D
  rw [Matrix.det_unique D] at t
  rw [ordinary,e]
  convert t using 2 <;> rfl

lemma factor (c : Coordinates x d) (k : Coordinates (extend x y) w) (h : Fiber x y δ)
    (b : ∀ j,a j∈Hull x) (p : z∈Hull (extend x y)) :
    logdet w (extend a z)=logdet d a*(δ z/z) := by
  rw [logdet,block c k h b p,logdet,Fintype.prod_sum_type,Fintype.prod_unique (ι:=Unit),div_mul_div_comm]
  rfl

omit [Fintype I] in
lemma split (a : I → ℚ) (z : ℚ) (v : Place ℚ) :
    penalty v (extend a z)≤ penalty v a+fee z v := by
  by_cases e : ∀ i,v.abv (a i)=1
  · rw [penalty_of_unit e,zero_add]
    by_cases w : v.abv z=1
    · have h : ∀ i,v.abv (extend a z i)=1 := by
        rintro (i|i)
        · exact e i
        exact w
      rw [penalty_of_unit h,fee_zero w]
    rw [fee_eq w]
    exact penalty_le ..
  rw [penalty_of_nonunit e]
  exact (penalty_le ..).trans (le_add_of_nonneg_right (fee_nn ..))

#print axioms block
#print axioms factor
#print axioms split
end
end SigmaRelativeBudget

/-! Charge the original family only its constant archimedean error. -/

namespace SigmaRelativeBudget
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
open ArithmeticJacobian hiding logdet

variable {I J T : Type} [Fintype I] [Finite J] [Finite T] {C L : ℝ} {g : ℚ}
variable {a : J → I → ℚ} {r : J → ℚ} {z s : T → ℚ}

lemma deduct (p : Covers C g a r) (ng : g≠0) (na : ∀ j i,a j i≠0)
    (nr : ∀ j,r j≠0) (nz : ∀ t,z t≠0) (ns : ∀ t,s t≠0)
    (bound : ∀ sel : Place ℚ → J × T, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (r (sel v).1*s (sel v).2))-penalty v (extend (a (sel v).1) (z (sel v).2)))≤ L)
    (w : Place ℚ → T) :
    (∑ᶠ v : Place ℚ,v.weight*(log (v.abv (s (w v)))-fee (z (w v)) v))-C≤ L := by
  choose b hb using p
  let sel := fun v => (b v,w v)
  have n : ∀ j : J × T,∀ i,extend (a j.1) (z j.2) i≠0 := by
    rintro j (i|i)
    · exact na j.1 i
    exact nz j.2
  have l : HasMean (fun v : Place ℚ => log (v.abv (s (w v)))-fee (z (w v)) v)
      (∑ᶠ v : Place ℚ,v.weight*(log (v.abv (s (w v)))-fee (z (w v)) v)) :=
    ⟨(finiteSupport_log s w).sub (finiteSupport_penalty (f:=fun t (_ : Unit) => z t)
      (fun t _ => nz t) w),rfl⟩
  have m : HasMean (fun v : Place ℚ => log (v.abv (r (b v)*s (w v)))-
      penalty v (extend (a (b v)) (z (w v))))
      (∑ᶠ v : Place ℚ,v.weight*(log (v.abv (r (b v)*s (w v)))-
        penalty v (extend (a (b v)) (z (w v))))) :=
    ⟨(finiteSupport_log (fun j : J × T => r j.1*s j.2) sel).sub
      (finiteSupport_penalty n sel),rfl⟩
  have t := (l.sub (hasMean_arch C)).sub (hasMean_log g)
  rw [sub_zero] at t
  refine (t.le m ?_).trans (bound sel)
  intro v
  have k := hb v
  rw [map_mul,Real.log_mul (v.abv.pos ng).ne' (v.abv.pos (nr _)).ne'] at k
  rw [map_mul,Real.log_mul (v.abv.pos (nr _)).ne' (v.abv.pos (ns _)).ne']
  linarith! only [k,split (a (b v)) (z (w v)) v]

#print axioms deduct
end
end SigmaRelativeBudget

/-! Remove the old coordinates from a bound for the combined family, absorbing the fixed real loss. -/

namespace SigmaRelativeBudget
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
open ArithmeticJacobian hiding logdet

variable {I J : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)} {F : J → I → U u}
variable {g : U u} {C : ℕ → ℝ} {f : I → U u}
variable {T : Type} [Finite T] {z s : T → U u} {D : J → U u}
variable {y : U u} {δ : Derivation ℚ (U u) (U u)}

omit [Fintype I] [Finite T] in
lemma rep_mul (y z : U u) : ∀ᶠ i in u,(y*z).rep i=y.rep i*z.rep i := by
  have h : liftQ u (y*z).rep=liftQ u (y.rep*z.rep) := by
    rw [map_mul,liftQ,mk_rep,mk_rep,mk_rep]
  rw [liftQ,mk_rep] at h
  filter_upwards [mk_eq_iff.mp h.symm] with i hi
  exact hi.symm

lemma transfer [Finite J] (p : Paid C g F D) (err : Loss u (rate N) C) (ng : g≠0)
    (na : ∀ j i,F j i≠0) (nr : ∀ j,D j≠0) (nz : ∀ t,z t≠0) (ns : ∀ t,s t≠0)
    (b : Budget u (rate N) (fun j : J × T => extend (F j.1) (z j.2))
      (fun j => D j.1*s j.2)) :
    Budget u (rate N) (fun t (_ : Unit) => z t) s := by
  have m := eventually_all.mpr fun j => eventually_all.mpr fun i => away (na j i)
  have e := eventually_all.mpr fun j => eventually_all.mpr fun t => rep_mul (D j) (s t)
  intro ε he
  have t : 0<ε/2 := by positivity
  filter_upwards [p,away ng,m,e,eventually_all.mpr (fun j => away (nr j)),
    eventually_all.mpr (fun j => away (nz j)),eventually_all.mpr (fun j => away (ns j)),
    b _ t,err.2 _ t] with i hi ni a k r hz hs w h
  intro sel
  have u (j : J × T) :
      (fun v => (extend (F j.1) (z j.2) v).rep i)=
      extend (fun v => (F j.1 v).rep i) ((z j.2).rep i) := by
    funext v
    cases v <;> rfl
  simp only [u,k] at w
  have l' := deduct hi ni a r hz hs w sel
  change (∑ᶠ v : Place ℚ,v.weight*(log (v.abv ((s (sel v)).rep i))-fee ((z (sel v)).rep i) v))≤_
  linarith only [l',h]

#print axioms rep_mul
#print axioms transfer
end
end SigmaRelativeBudget

/-! Relative Jacobian inequality for a single coordinate over a covered field. -/

namespace SigmaRelativeBudget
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
open ArithmeticJacobian hiding logdet

variable {I J : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)} {F : J → I → U u}
variable {g : U u} {C : ℕ → ℝ} {f : I → U u}
variable {T : Type} [Finite T] {z s : T → U u} {D : J → U u}
variable {y : U u} {δ : Derivation ℚ (U u) (U u)}

def Relative (_l : Tendsto N u atTop) (A : IntermediateField ℚ (U u))
    (δ : Derivation ℚ (U u) (U u)) :=
  ∀ {T : Type} [Finite T] [Nonempty T] (z : T → U u), (∀ t,z t∈A) → (∀ t,δ (z t)≠0) →
    Budget u (rate N) (fun t (_ : Unit) => z t) (fun t => δ (z t)/z t)

lemma inhabited {I J : Type} {F : J → I → U u} {D : J → U u} (h : Paid C g F D) : Nonempty J := by
  obtain ⟨i,m⟩ := h.exists
  obtain ⟨j,_⟩ := m (.inf (Classical.arbitrary _))
  exact ⟨j⟩

theorem relative (h : Covered l x d g) (p : y∈small (rate_top l)) (n : y∉Hull x)
    (a : Fiber x y δ) : Relative l (Hull (extend x y)) δ := by
  obtain ⟨c,b,ng,J,t,F,C,err,q,r,e⟩ := h
  have ne := inhabited e
  obtain ⟨w,k⟩ := coordinates (grows c.ai n)
  have m : ∀ i,extend x y i∈small (rate_top l) := by
    rintro (i|i)
    · exact b i
    exact p
  intro T _ _ z hz nz
  have u (i) : z i≠0 := fun r => nz i (by rw [r,map_zero])
  let f := fun j : J × T => extend (F j.1) (z j.2)
  have hf : ∀ j i,f j i∈Hull (extend x y) := by
    rintro j (i|i)
    · exact inc (q _ i)
    exact hz _
  have nf (j) : ordinary w (f j)≠0 := by
    rw [show f j=extend (F j.1) (z j.2) by rfl,block c k a (q _) (hz _)]
    exact mul_ne_zero (r _) (nz _)
  have v := k.budget (rate_top l) m hf nf
  have v' (j) : logdet w (f j)=logdet d (F j.1)*(δ (z j.2)/z j.2) :=
    factor c k a (q _) (hz _)
  simp only [v'] at v
  exact transfer e err ng (fun j => nonzero (r j)) (fun j => logged.mpr (r j))
    u (fun i => div_ne_zero (nz i) (u i)) v

#print axioms inhabited
#print axioms relative
end
end SigmaRelativeBudget

/-! One-variable covers bound the derivative of every algebraic test, including tests of degree zero. -/

namespace SigmaRelativeBudget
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
open ArithmeticJacobian hiding logdet

variable {I J : Type} [Fintype I] {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop}
variable {x : I → U u} {d : I → Derivation ℚ (U u) (U u)} {F : J → I → U u}
variable {g : U u} {C : ℕ → ℝ} {f : I → U u}
variable {T : Type} [Finite T] {z s : T → U u} {D : J → U u}
variable {y : U u} {δ : Derivation ℚ (U u) (U u)}

variable {A : IntermediateField ℚ (U u)}

def Control (l : Tendsto N u atTop) (A : IntermediateField ℚ (U u))
    (δ : Derivation ℚ (U u) (U u)) (g : U u) :=
  ∀ y∈A,∀ m,Grade l y m → Grade l (g*δ y) m

theorem Relative.control (h : Relative l A δ) (ng : g≠0) (cp : Loss u (rate N) C)
    (e : ∀ t,z t∈A) (r : ∀ t,δ (z t)≠0)
    (p : Paid C g (fun t (_ : Unit) => z t) (fun t => δ (z t)/z t)) :
    Control l A δ g := by
  intro y a m b
  by_cases k : δ y=0
  · rw [k,mul_zero]
    exact zero_grade l _
  let w : Option T → U u := fun t => t.elim y z
  have q : ∀ t,w t∈A := by
    rintro (_|t)
    · exact a
    exact e _
  have n : ∀ t,δ (w t)≠0 := by
    rintro (_|t)
    · exact k
    exact r _
  have f (t) : w t≠0 := fun i => n t (by rw [i,map_zero])
  have s : Paid C g (fun t (_ : Unit) => w t) (fun t => δ (w t)/w t) := by
    filter_upwards [p] with i hi
    intro v
    obtain ⟨t,ht⟩ := hi v
    exact ⟨some t,ht⟩
  have v := h w q n
  have j : Fine u (rate N) (fun _ : Unit => y) (g*δ y) := by
    apply Budget.fine (rate_top l) v s cp ng (fun t _ => f t)
      (fun t => div_ne_zero (n t) (f t)) none
    rw [Fintype.prod_unique,mul_assoc,div_mul_cancel₀ _ (f none)]
    rfl
  simpa only [Fintype.sum_unique] using j.grade (w:=fun _ => m) (fun _ => b)

theorem no_gain (h : Relative l A δ) (a : y∈A) (b : Grade l y 1) (k : δ y=1)
    (ng : g≠0) (cp : Loss u (rate N) C) (e : ∀ t,z t∈A) (r : ∀ t,δ (z t)≠0)
    (p : Paid C g (fun t (_ : Unit) => z t) (fun t => δ (z t)/z t)) : Grade l g 1 := by
  simpa only [k,mul_one] using h.control ng cp e r p y a 1 b

#print axioms Relative.control
#print axioms no_gain
end
end SigmaRelativeBudget
