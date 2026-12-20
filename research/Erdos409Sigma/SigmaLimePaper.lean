import SigmaElmPaper

/-! In a stable family, every fixed window length admits a sample of transcendence degree at most three. -/

/-! Every coefficient determined by the level comes from a rational sequence. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}

abbrev R := ℕ → ℚ

def transfer (u : Ultrafilter ℕ) (N : ℕ → ℕ) : R →+* U u :=
  (liftQ u).comp (sampleMap N)

abbrev exactAt (u : Ultrafilter ℕ) (N : ℕ → ℕ) := exactField u N plain

def level (u : Ultrafilter ℕ) (N : ℕ → ℕ) : R →+* exactAt u N :=
  (transfer u N).codRestrict _ fun f =>
    (SigmaLabels.of_mk (v:=f ∘ N) (c:=plain) (u:=u) (N:=N)).mpr
      ⟨fun n _ => f n,.of_forall fun _ => rfl⟩

lemma onto (u : Ultrafilter ℕ) (N : ℕ → ℕ) : Function.Surjective (level u N) := by
  intro y
  obtain ⟨p,h⟩ := y.property
  refine ⟨fun n => p n (),Subtype.ext ?_⟩
  change liftQ u (fun i => p (N i) ())=y.val
  exact ((mk_eq_mk.mpr h).symm).trans (mk_rep y.val)

def tab (l : Tendsto N u atTop) : R →+* lookup l plain :=
  (transfer u N).codRestrict _ fun f => on_label l plain (fun n _ => f n)

def Solid (p : MvPolynomial I R) := ∀ (u : Ultrafilter ℕ) (N : ℕ → ℕ),
  MvPolynomial.map (transfer u N) p≠0

lemma Solid.nonzero {p : MvPolynomial I R} (h : Solid p)
    (φ : R →+* K) (e : K.subtype.comp φ=transfer u N) :
    MvPolynomial.map φ p≠0 := by
  intro w
  apply h u N
  rw [←e,←MvPolynomial.map_map,w,map_zero]

#print axioms onto
#print axioms Solid.nonzero
end
end SigmaLime

/-! Lift a polynomial while keeping a chosen coefficient nonzero at every level. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}

variable {p q : MvPolynomial I R}

lemma Solid.mul (a : Solid p) (b : Solid q) : Solid (p*q) := by
  intro u N
  rw [map_mul]
  exact mul_ne_zero (a u N) (b u N)

lemma solid_one : Solid (1 : MvPolynomial I R) := fun _ _ => by rw [map_one];exact one_ne_zero

lemma solid_lift {P : MvPolynomial I (exactAt u N)} (w : P≠0) :
    ∃ p : MvPolynomial I R,Solid p ∧ MvPolynomial.map (level u N) p=P := by
  obtain ⟨p,rfl⟩ := MvPolynomial.map_surjective _ (onto u N) P
  obtain ⟨t,b⟩ := support_nonempty.mpr w
  have g := MvPolynomial.mem_support_iff.mp b
  rw [coeff_map] at g
  have x : liftQ u (p.coeff t ∘ N)≠0 := fun a => g (Subtype.ext a)
  let d : R := fun n => if p.coeff t n=0 then 1 else 0
  refine ⟨p+monomial t d,?_,?_⟩
  · intro v M f
    have z := (coeff_map (transfer v M) (p+monomial t d) t).symm
    have dz : AddMonoidAlgebra.coeff (p+monomial t d) t = AddMonoidAlgebra.coeff p t + d := by simp
    rw [f,dz] at z
    change liftQ v ((p.coeff t + d) ∘ M)=0 at z
    refine (mk_ne_zero.mpr ?_) z
    filter_upwards with i
    simp only [Function.comp_apply,Pi.add_apply,d]
    by_cases y : p.coeff t (M i)=0 <;> simp [y]
  have y : level u N d=0 := by
    apply Subtype.ext
    change liftQ u (d ∘ N)=0
    apply mk_eq_zero.mpr
    filter_upwards [mk_ne_zero.mp x] with i h
    exact ite_eq_right h
  rw [map_add,map_monomial,y,map_zero,add_zero]

#print axioms Solid.mul
#print axioms solid_one
#print axioms solid_lift
end
end SigmaLime

/-! One level-dependent equation for all tuples at a single sampled position. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}

def hits (N : ℕ → ℕ) (x : J → ℕ → ℚ) (p : MvPolynomial I R) (i : ℕ) :=
  ∀ s : I → J,eval₂Hom (sampleMap N) (x ∘ s) p i=0

lemma lift_hit (φ : R →+* K) (e : K.subtype.comp φ=transfer u N)
    (p : MvPolynomial I R) (v : I → R) :
    aeval (liftQ u ∘ v) (MvPolynomial.map φ p)=
      liftQ u (eval₂Hom (sampleMap N) v p) := by
  rw [aeval_eq_eval₂Hom,eval₂Hom_map_hom,map_eval₂Hom]
  change eval₂Hom (K.subtype.comp φ) _ p=_
  rw [e]
  rfl

lemma obtain_law [Fintype I] [Fintype J]
    (w : ∀ s : I → J,¬AlgebraicIndependent (exactAt u N) (liftQ u ∘ x ∘ s)) :
    ∃ p : MvPolynomial I R,Solid p ∧ ∀ᶠ n in u,hits N x p n := by
  have b (s : I → J) : ∃ P : MvPolynomial I (exactAt u N),
      P≠0 ∧ aeval (liftQ u ∘ x ∘ s) P=0 := by
    have r := w s
    rw [algebraicIndependent_iff] at r
    push Not at r
    obtain ⟨P,p,q⟩ := r
    exact ⟨P,q,p⟩
  choose P z g using b
  obtain ⟨p,d,v⟩ := solid_lift (show ∏ s,P s≠0 from prod_ne_zero_iff.mpr fun s _ => z s)
  refine ⟨p,d,eventually_all.mpr fun s => mk_eq_zero.mp ?_⟩
  rw [←lift_hit (level u N) rfl,v,map_prod]
  exact prod_eq_zero (mem_univ s) (g s)

#print axioms lift_hit
#print axioms obtain_law
end
end SigmaLime

/-! A single equation works for the whole filter when every refining ultrafilter satisfies one. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}

def avoiding (F : Filter ℕ) (N : ℕ → ℕ) (x : J → R) (I : Type) : Filter ℕ where
  sets := {S | ∃ p : MvPolynomial I R,Solid p ∧ ∀ᶠ n in F,¬hits N x p n → n∈S}
  univ_sets := ⟨1,solid_one,.of_forall fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro A B ⟨p,e,h⟩ g
    exact ⟨p,e,h.mono fun _ w n => g (w n)⟩
  inter_sets := by
    rintro A B ⟨p,e,h⟩ ⟨q,b,c⟩
    refine ⟨p*q,e.mul b,?_⟩
    filter_upwards [h,c] with n v w
    intro z
    refine ⟨v (fun t => z ?_),w (fun t => z ?_)⟩
    · intro s
      rw [map_mul,Pi.mul_apply,t s,zero_mul]
    intro s
    rw [map_mul,Pi.mul_apply,t s,mul_zero]

theorem uniform [Fintype I] [Fintype J]
    (w : ∀ u : Ultrafilter ℕ,(u : Filter ℕ)≤ F →
      ∀ s : I → J,¬AlgebraicIndependent (exactAt u N) (liftQ u ∘ x ∘ s)) :
    ∃ p : MvPolynomial I R,Solid p ∧ ∀ᶠ n in F,hits N x p n := by
  by_contra b
  have : (avoiding F N x I).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    rintro ⟨p,e,r⟩
    exact b ⟨p,e,r.mono fun _ t => Classical.byContradiction t⟩
  let u := Ultrafilter.of (avoiding F N x I)
  have v : (u : Filter ℕ)≤ avoiding F N x I := Ultrafilter.of_le _
  have g : (u : Filter ℕ)≤ F :=
    fun _ h => v ⟨1,solid_one,Filter.Eventually.mono h fun _ t _ => t⟩
  obtain ⟨p,e,r⟩ := obtain_law (w u g)
  have no : ∀ᶠ n in u,¬hits N x p n := v ⟨p,e,.of_forall fun _ t => t⟩
  obtain ⟨i,h,q⟩ := (r.and no).exists
  exact q h

#print axioms uniform
end
end SigmaLime

/-! The same polynomial over table coefficients holds at every fixed shift. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}

def move (u : Ultrafilter ℕ) (τ : ℕ → ℕ) (x : J → R) (i : ℕ) (j : J) :=
  liftQ u (x j ∘ τ^[i])

lemma shifted (c : ∀ n,N (τ n)=N n) (p : MvPolynomial I R)
    (v : I → R) (i : ℕ) :
    aeval (move u τ v i) (MvPolynomial.map (tab l) p)=
      liftQ u ((eval₂Hom (sampleMap N) v p) ∘ τ^[i]) := by
  have fixed : (sampleMap (τ^[i])).comp (sampleMap N)=sampleMap N := by
    ext f n
    change f (N (τ^[i] n))=f (N n)
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',c,ih]
  change aeval (liftQ u ∘ (sampleMap (τ^[i]) ∘ v)) _=
    liftQ u ((sampleMap (τ^[i])) (eval₂Hom (sampleMap N) v p))
  refine (lift_hit (K:=(lookup l plain).toSubfield) (tab l) (N:=N) rfl p
    (sampleMap (τ^[i]) ∘ v)).trans ?_
  rw [map_eval₂Hom _ _ (sampleMap (τ^[i])),fixed]
  rfl

theorem all_shifts [Fintype I] [Fintype J] (b : SigmaChord.Stable τ F)
    (c : ∀ n,N (τ n)=N n) (e : (u : Filter ℕ)≤ F) (l : Tendsto N u atTop)
    (w : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F →
      ∀ s : I → J,¬AlgebraicIndependent (exactAt v N) (liftQ v ∘ x ∘ s)) :
    ∃ P : MvPolynomial I (lookup l plain),P≠0 ∧
      ∀ i (s : I → J),aeval (move u τ x i ∘ s) P=0 := by
  obtain ⟨p,g,t⟩ := uniform w
  refine ⟨MvPolynomial.map (tab l) p,g.nonzero (K:=(lookup l plain).toSubfield) (tab l) (N:=N) rfl,fun i s => ?_⟩
  change aeval (move u τ (x ∘ s) i) _=0
  rw [shifted c]
  apply mk_eq_zero.mpr
  exact (Filter.eventually_map.mp (t.filter_mono (b.iterate e i))).mono fun _ y => y s

#print axioms shifted
#print axioms all_shifts
end
end SigmaLime

/-! Two different algebraic closures can be compared inside a common field. -/

namespace SigmaLime
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence (Graph)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {I J : Type} {n m : ℕ}

variable [Algebra K M]

def join (f : B →ₐ[K] M) (g : H →ₐ[K] M) : SigmaCorrespondence.Graph L where
  rel x y := ∃ (a : B) (b : H), (a:L)=x ∧ (b:L)=y ∧ f a=g b
  zero := ⟨0,0,rfl,rfl,by rw [map_zero,map_zero]⟩
  one := ⟨1,1,rfl,rfl,by rw [map_one,map_one]⟩
  add := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl,e⟩ ⟨c,d,rfl,rfl,k⟩
    exact ⟨a+c,b+d,rfl,rfl,by rw [map_add,map_add,e,k]⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,rfl,rfl,e⟩ ⟨c,d,rfl,rfl,k⟩
    exact ⟨a*c,b*d,rfl,rfl,by rw [map_mul,map_mul,e,k]⟩
  neg := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact ⟨-a,-b,rfl,rfl,by rw [map_neg,map_neg,e]⟩
  inv := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    exact ⟨a⁻¹,b⁻¹,rfl,rfl,by rw [map_inv₀,map_inv₀,e]⟩
  same := by
    rintro _ _ ⟨a,b,rfl,rfl,e⟩
    change (a:L)=((0:B):L) ↔ (b:L)=((0:H):L)
    rw [Subtype.coe_inj,Subtype.coe_inj,←map_eq_zero f,e,map_eq_zero g]

lemma fixes (f : B →ₐ[K] M) (g : H →ₐ[K] M) : (join f g).Fixes K := by
  intro x h
  let a : K := ⟨x,h⟩
  exact ⟨algebraMap K B a,algebraMap K H a,rfl,rfl,by rw [f.commutes,g.commutes]⟩

#print axioms join
#print axioms fixes
end
end SigmaLime

/-! Send each independent tuple to the same symbols. -/

namespace SigmaLime
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence (Graph)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {I J : Type} {n m : ℕ}

abbrev Space (m : ℕ) (K : Type) [Field K] := FractionRing (MvPolynomial (Fin m) K)
abbrev Omega (m : ℕ) (K : Type) [Field K] := AlgebraicClosure (Space m K)

def symbol (m : ℕ) (K : Type) [Field K] (i : (Fin m)) : Omega m K :=
  algebraMap (Space m K) (Omega m K)
    (algebraMap (MvPolynomial (Fin m) K) (Space m K) (MvPolynomial.X i))

lemma embed (x : (Fin m) → L) (a : AlgebraicIndependent K x)
    (b : B=(adjoin K (Set.range x)).acl) :
    ∃ f : B →ₐ[K] Omega m K,∀ i : (Fin m),
      ∀ y : B,(y:L)=x i → f y=symbol m K i := by
  subst B
  let H := adjoin K (Set.range x)
  let ψ := (IsScalarTower.toAlgHom K (Space m K) (Omega m K)).comp a.reprField
  obtain ⟨f,k⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (E:=algebraicClosure H L) ψ
  refine ⟨f,?_⟩
  intro i y e
  let d := algebraMap (MvPolynomial (Fin m) K) (Space m K) (MvPolynomial.X i)
  have g : (a.aevalEquivField d : L)=x i := by
    unfold d
    rw [a.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]
  have s : (algebraMap H (algebraicClosure H L) (a.aevalEquivField d))=y :=
    Subtype.ext (g.trans e.symm)
  have t := DFunLike.congr_fun k (a.aevalEquivField d)
  change f (algebraMap H (algebraicClosure H L) (a.aevalEquivField d)) =
    algebraMap (Space m K) (Omega m K) (a.aevalEquivField.symm (a.aevalEquivField d)) at t
  rwa [s,AlgEquiv.symm_apply_apply] at t

#print axioms embed
end
end SigmaLime

/-! After fixing independent coordinates, each remaining coordinate belongs to a finite root list. -/

namespace SigmaLime
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence (Graph)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {I J : Type} {n m : ℕ}
variable [Algebra K M]

abbrev Rule (m : ℕ) (K : Type) [Field K] := MvPolynomial (Option (Fin m)) K

def append (x : Fin m → M) (z : M) : Option (Fin m) → M := fun j => j.elim z x

def put (x : Fin m → M) (z : M) : Rule m K →+* M :=
  (eval₂RingHom (MvPolynomial.eval₂Hom (algebraMap K M) x) z).comp
    (MvPolynomial.optionEquivLeft K (Fin m)).toRingEquiv.toRingHom

lemma put_form (x : Fin m → M) (z : M) :
    put (K:=K) x z=MvPolynomial.eval₂Hom (algebraMap K M) (append x z) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp [put]
  intro i
  cases i <;> simp [put,append]

def options (x : Fin m → M) (p : Rule m K) : Finset M :=
  (((MvPolynomial.optionEquivLeft K (Fin m)) p).map
    (MvPolynomial.eval₂Hom (algebraMap K M) x)).roots.toFinset

lemma listed {x : Fin m → M} {z : M} {p : Rule m K}
    (a : AlgebraicIndependent K x) (k : p≠0)
    (h : MvPolynomial.aeval (append x z) p=0) : z∈options x p := by
  have t : Function.Injective (MvPolynomial.eval₂Hom (algebraMap K M) x) := by
    intro v w e
    apply a
    simpa only [MvPolynomial.aeval_eq_eval₂Hom] using e
  apply Multiset.mem_toFinset.mpr
  have b := Polynomial.map_injective _ t
  have e : MvPolynomial.optionEquivLeft K (Fin m) p≠0 :=
    fun w => k ((MvPolynomial.optionEquivLeft K (Fin m)).injective (w.trans (map_zero _).symm))
  apply (mem_roots (fun w => e (b (w.trans (by simp))))).mpr
  change Polynomial.eval z _ = 0
  rw [Polynomial.eval_map]
  change put (K:=K) x z p=0
  rw [put_form,←MvPolynomial.aeval_eq_eval₂Hom]
  exact h

#print axioms put_form
#print axioms listed
end
end SigmaLime

/-! Move equations along a normalized embedding of the chosen tuple. -/

namespace SigmaLime
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence (Graph)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {I J : Type} {n m : ℕ}
variable [Algebra K M]

lemma independent (f : B →ₐ[K] M) (x : Fin m → B)
    (h : AlgebraicIndependent K (fun j => (x j:L))) :
    AlgebraicIndependent K (fun j => f (x j)) := by
  intro p q e
  rw [←MvPolynomial.comp_aeval_apply x f,←MvPolynomial.comp_aeval_apply x f] at e
  apply h
  have k : MvPolynomial.aeval x p=MvPolynomial.aeval x q := f.injective e
  exact (MvPolynomial.comp_aeval_apply x B.val p).symm.trans
    ((congrArg B.val k).trans (MvPolynomial.comp_aeval_apply x B.val q))


lemma include_point {x : Fin m → L} {z : L} {p : Rule m K} (a : AlgebraicIndependent K x)
    (k : p≠0) (h : MvPolynomial.aeval (append x z) p=0) :
    z∈(adjoin K (Set.range x)).acl := by
  by_contra g
  have n : Transcendental (adjoin K (Set.range x)) z := fun e => g (mem_acl.mpr e)
  have b : AlgebraicIndependent K (Sum.elim x (fun _ : Unit => z)) :=
    ai_sum_iff.mpr ⟨a,algebraicIndependent_unique_type_iff.mpr n⟩
  let i := fun w : Option (Fin m) => w.elim (Sum.inr ()) Sum.inl
  have d : Function.Injective i := by
    rintro (_|s) (_|t) <;> simp [i]
  have w : AlgebraicIndependent K (append x z) := by
    convert! b.comp i d using 1
    funext s
    cases s <;> rfl
  exact k (algebraicIndependent_iff.mp w p h)

lemma vanish (f : B →ₐ[K] M) (x : Fin m → B) (z : B) (p : Rule m K)
    (h : MvPolynomial.aeval (append (fun j => (x j:L)) (z:L)) p=0) :
    MvPolynomial.aeval (append (fun j => f (x j)) (f z)) p=0 := by
  have w : MvPolynomial.aeval (append x z) p=0 := by
    rw [←map_eq_zero B.val,MvPolynomial.comp_aeval_apply _ B.val]
    rw [show (fun j => B.val (append x z j))=append (fun j => (x j:L)) (z:L)
      by funext j;cases j <;> rfl]
    exact h
  have k := congrArg f w
  rw [map_zero,MvPolynomial.comp_aeval_apply _ f,show (fun j => f (append x z j))=
    append (fun j => f (x j)) (f z) by funext j;cases j <;> rfl] at k
  exact k

#print axioms independent
#print axioms include_point
#print axioms vanish
end
end SigmaLime

/-! Label a block by the images of its entries in the finite root list. -/

namespace SigmaLime
noncomputable section
open IntermediateField Polynomial Module Finset
open scoped Classical
open SigmaCorrespondence (Graph)
variable {L M : Type} [Field L] [Field M] {F K : Subfield L}
variable {B H : IntermediateField K L} {I J : Type} {n m : ℕ}

abbrev Label (J : Type) (p : Rule m K) := J → ↥(options (symbol m K) p)

def Realizes (z : J → L) {p : Rule m K} (t : Label J p) :=
  ∃ (B : IntermediateField K L) (f : B →ₐ[K] Omega m K),
    ∀ j,∃ b : B,(b:L)=z j ∧ f b=(t j).val

theorem classify {z : J → L} {s : Fin m → J} {p : Rule m K} (k : p≠0)
    (a : AlgebraicIndependent K (z ∘ s))
    (w : ∀ v : Option (Fin m) → J,MvPolynomial.aeval (z ∘ v) p=0) :
    ∃ t : Label J p,Realizes z t := by
  let B := (adjoin K (Set.range (z ∘ s))).acl
  have g (j) : MvPolynomial.aeval (append (z ∘ s) (z j)) p=0 := by
    rw [show append (z ∘ s) (z j)=z ∘ (fun i : Option (Fin m) => i.elim j s)
      by funext i;cases i <;> rfl]
    exact w _
  let y : J → B := fun j => ⟨z j,include_point a k (g j)⟩
  obtain ⟨f,d⟩ := embed (B:=B) (z ∘ s) a rfl
  have h : (fun j => f ((y ∘ s) j))=symbol m K := funext (fun j => d j _ rfl)
  have u := independent f (y ∘ s) a
  rw [h] at u
  have b (j) : f (y j)∈options (symbol m K) p := by
    have e := vanish f (y ∘ s) (y j) p (g j)
    rw [h] at e
    exact listed u k e
  exact ⟨fun j => ⟨_,b j⟩,B,f,fun j => ⟨y j,rfl,rfl⟩⟩

lemma relates {p : Rule m K} {t : Label J p} {x y : J → L}
    (a : Realizes x t) (b : Realizes y t) :
    ∃ G : Graph L,G.Fixes K ∧ ∀ j,G (x j) (y j) := by
  obtain ⟨B,f,k⟩ := a
  obtain ⟨H,g,w⟩ := b
  refine ⟨join f g,fixes f g,fun j => ?_⟩
  obtain ⟨c,e,v⟩ := k j
  obtain ⟨d,r,s⟩ := w j
  exact ⟨c,d,e,r,v.trans s.symm⟩

#print axioms classify
#print axioms relates
end
end SigmaLime

/-! A small table of starting states determines every fixed prime observation. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
abbrev Tables (l : Tendsto N u atTop) := (lookup l plain).toSubfield
local notation "K₀" => Tables l

abbrev Index (m : ℕ) := Fin m × Bool

def pair (a q : ℕ → ℕ) (b : Bool) : ℕ → ℕ := if b then a else q

def raw (m : ℕ) (τ a q : ℕ → ℕ) (t : Index m) (n : ℕ) : ℚ :=
  view τ (pair a q t.2) n t.1

def Rich (l : Tendsto N u atTop) (τ a q : ℕ → ℕ) (m i : ℕ) :=
  ∃ s : Fin 4 → Index m,AlgebraicIndependent (Tables l) (move u τ (raw m τ a q) i ∘ s)

lemma determined (e : Paths u N (view τ q) (view τ a))
    (s : Small u N plain (start (view τ q) (view τ a))) (j : Index m) :
    Small u N plain (raw m τ a q j) := by
  let X := start (view τ q) (view τ a)
  let good := fun n => SigmaSieve.Chain (N n) m (view τ a n) (view τ q n)
  choose! f w using fun v x (h : ∃ n,N n=v ∧ X n=x ∧ good n) => h
  apply (SigmaTables.tabulate u N s (fun v x => raw m τ a q j (f v x))).congr
  filter_upwards [e.run m] with n g
  obtain ⟨b,z,h⟩ := w (N n) (X n) ⟨n,rfl,rfl,g⟩
  unfold good at h
  rw [b] at h
  have d := SigmaSaving.propagate h g z j.1.isLt.le
  have y := SigmaPairTarget.unique_pair (g.1 _ j.1.isLt.le).2.1 (g.1 _ j.1.isLt.le).1
    (h.1 _ j.1.isLt.le).2.1 d
  rcases j with ⟨j,_|_⟩
  · exact congrArg Nat.cast y.1
  exact congrArg Nat.cast y.2

lemma escapes (e : Paths u N (view τ q) (view τ a)) (b : Rich l τ a q m 0) :
    ¬Small u N plain (start (view τ q) (view τ a)) := by
  intro s
  obtain ⟨f,d⟩ := b
  have h : (move u τ (raw m τ a q) 0 ∘ f) 0∈K₀ :=
    (SigmaLookup.read_mk (x:=raw m τ a q (f 0)) (N:=N) (u:=u) (c:=plain)).mpr
      (determined e s _)
  exact (d.transcendental 0) (isAlgebraic_algebraMap (⟨_,h⟩ : K₀))

#print axioms determined
#print axioms escapes
end
end SigmaLime

/-! Every window has an equation in five arguments and richness persists on larger windows. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
local notation "K₀" => Tables l

theorem five (e : Paths u N (view τ q) (view τ a)) (b : Rich l τ a q m 0)
    (s : Option (Fin 4) → Index r) :
    ¬AlgebraicIndependent (exactAt u N) (liftQ u ∘ raw r τ a q ∘ s) := by
  intro d
  let p : Fin 5 ≃ Option (Fin 4) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine SigmaElm.five e (escapes e b) r _ ?_ (d.comp p p.injective)
  intro j
  apply IntermediateField.le_acl
  apply IntermediateField.subset_adjoin
  change liftQ u (raw r τ a q (s (p j)))∈_
  rcases s (p j) with ⟨k,_|_⟩
  · exact .inl ⟨k.val,k.isLt,rfl⟩
  exact .inr ⟨k.val,k.isLt,rfl⟩

lemma Rich.extend (e : Rich l τ a q m i) (h : m≤ r) : Rich l τ a q r i := by
  obtain ⟨s,v⟩ := e
  exact ⟨fun j => ((s j).1.castLE h,(s j).2),v⟩

def sequence (τ a : ℕ → ℕ) (i n : ℕ) := view τ a n i

lemma read (u : Ultrafilter ℕ) (τ a q : ℕ → ℕ) (t : Index r) (i : ℕ) :
    move u τ (raw r τ a q) i t=
    SigmaBirch.col u (sequence τ (pair a q t.2)) (i+t.1) := by
  apply congrArg (liftQ u)
  funext n
  simp only [Function.comp_apply,raw,sequence,SigmaChord.add_view,add_comm]

#print axioms five
#print axioms Rich.extend
#print axioms read
end
end SigmaLime

/-! Richness at every shift would leave only finitely many affine tests up to equality. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
local notation "K₀" => Tables l

theorem patterns (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n) (w : (u : Filter ℕ)≤ F)
    (e : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Paths v N (view τ q) (view τ a))
    (d : ∀ v : Ultrafilter ℕ,∀ h : (v : Filter ℕ)≤ F,∀ i,Rich (e v h).top τ a q m i) :
    SigmaBirch.Types (constants (e u w).top) (SigmaBirch.col u (sequence τ a))
      (SigmaBirch.col u (sequence τ q)) := by
  apply SigmaBirch.types
  intro r
  let k := r+m
  let l := (e u w).top
  let z := move u τ (raw k τ a q)
  have t : ∃ p : Rule 4 (Tables l),p≠0 ∧ ∀ i (s : Option (Fin 4) → Index k),
      aeval (z i ∘ s) p=0 :=
    all_shifts (x:=raw k τ a q) b c w l (fun v h => five (e v h) (d v h 0))
  obtain ⟨p,y,f⟩ := t
  have g (i) : ∃ t : Label (Index k) p,Realizes (z i) t := by
    obtain ⟨s,h⟩ := (d u w i).extend (show m≤ k by unfold k;omega)
    exact classify y h (f i)
  choose tag ht using g
  refine ⟨Label (Index k) p,inferInstance,tag,?_⟩
  intro i j h
  obtain ⟨G,y,d⟩ := relates (ht i) (show Realizes (z j) (tag i) by rw [h];exact ht j)
  refine ⟨G,fun _ s => y _ s.2,?_⟩
  intro n g
  let t : Fin k := ⟨n,by unfold k;omega⟩
  have a₀ := d (t,true)
  have q₀ := d (t,false)
  unfold z at a₀ q₀
  rw [read,read] at a₀ q₀
  exact ⟨a₀,q₀⟩

#print axioms patterns
end
end SigmaLime

/-! At full quintic height a forward stable family has a sampled window of rank at most three. -/

namespace SigmaLime
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield SigmaVojta
open scoped Classical
open SigmaTables (plain)
open SigmaLookup (lookup on_label)
open SigmaLabels (exactField)
open SigmaCopies (sampleMap)
open MvPolynomial
variable {I J : Type} {u : Ultrafilter ℕ} {N τ : ℕ → ℕ} {l : Tendsto N u atTop}
variable {K : Subfield (U u)} {x : J → ℕ → ℚ}
variable {F : Filter ℕ}
open SigmaChord (view)
open SigmaCedar (Paths start)
open SigmaGenericPair (variableAt)
open SigmaTables (constants)
open SigmaLookup (Small)
variable {a q : ℕ → ℕ} {m r i j : ℕ}
local notation "K₀" => Tables l

theorem drop (b : SigmaChord.Stable τ F) (c : ∀ n,N (τ n)=N n)
    (e : ∀ v : Ultrafilter ℕ,(v : Filter ℕ)≤ F → Paths v N (view τ q) (view τ a))
    (m : ℕ) :
    ∃ v : Ultrafilter ℕ,∃ h : (v : Filter ℕ)≤ F,∃ i,¬Rich (e v h).top τ a q m i := by
  by_contra! z
  have := b.1
  let u := Ultrafilter.of F
  have w : (u : Filter ℕ)≤ F := Ultrafilter.of_le F
  have y : SigmaBirch.Run u N (sequence τ a) (sequence τ q) := (e u w).run
  exact SigmaBirch.obstruction y (e u w).top (patterns b c w e z)

#print axioms drop
end
end SigmaLime
