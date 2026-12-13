import Mathlib

/-! Rational interpolation with a simple pole. Four values determine the normalized coefficients. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type}

variable {x y : I → K} {a b c d : L}

lemma low_degree {R : Type} [Field R] {P Q : R[X]} {n : ℕ}
    (h : P.natDegree≤ n) (g : Q.natDegree≤ n) : (P+Q).natDegree≤ n :=
  (natDegree_add_le _ _).trans (max_le h g)

def quadratic {R : Type} [Field R] (a c d : R) : R[X] :=
  C a*X^2+C c*X+C d

lemma degree_quad {R : Type} [Field R] (a c d : R) : (quadratic a c d).natDegree≤2 :=
  low_degree (low_degree ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (by simp))) (by simp)

@[simp] lemma quad_eval {R : Type} [Field R] (a c d z : R) :
    eval z (quadratic a c d)=a*z^2+c*z+d := by simp [quadratic]

lemma quad_zero {R : Type} [Field R] {a c d : R} (h : quadratic a c d=0) :
    a=0 ∧ c=0 ∧ d=0 := by
  have f (i : ℕ) := congrArg (fun P => Polynomial.coeff P i) h
  refine ⟨?_,?_,?_⟩
  · simpa [quadratic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using f 2
  · simpa [quadratic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using f 1
  · simpa [quadratic,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C] using f 0

lemma scalar_of_dual (z : L) (h : ∀ f : L →ₗ[K] K,f 1=0 → f z=0) :
    ∃ c : K,algebraMap K L c=z := by
  have m : z∈Submodule.span K ({1} : Set L) := by
    by_contra ne
    obtain ⟨f,j,l⟩ := Submodule.exists_le_ker_of_notMem ne
    exact j (h f (l (Submodule.mem_span_singleton_self _)))
  obtain ⟨r,t⟩ := Submodule.mem_span_singleton.mp m
  exact ⟨r,by simpa [Algebra.smul_def] using t⟩

def Interp (x y : I → K) (a b c d : L) :=
  ∀ j,(algebraMap K L (y j))*(algebraMap K L (x j)+b)=
    a*(algebraMap K L (x j))^2+c*algebraMap K L (x j)+d

lemma Interp.transform (h : Interp x y a b c d) (f : L →ₗ[K] K) (z : f 1=0) (j : I) :
    y j*f b=f a*x j^2+f c*x j+f d := by
  have t : (y j*x j) • (1:L)+y j • b=x j^2 • a+x j • c+d := by
    simp only [Algebra.smul_def,map_mul,map_pow,mul_one]
    linear_combination h j
  have u := congrArg f t
  simp only [map_add,map_smul,smul_eq_mul,z,mul_zero,zero_add] at u
  linear_combination u

#print axioms degree_quad
#print axioms quad_zero
#print axioms scalar_of_dual
#print axioms Interp.transform
end
end SigmaRankOne

/-! Descending an interpolation through a field extension using linear functionals. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type} [Fintype I]
variable {x y : I → K} {a b c d : L}

lemma Interp.dual (h : Interp x y a b c d) (p : Function.Injective x)
    (sz : 3< Fintype.card I) (nz : eval (-b) (quadratic a c d)≠0)
    (f : L →ₗ[K] K) (z : f 1=0) : f a=0 ∧ f b=0 ∧ f c=0 ∧ f d=0 := by
  let e := algebraMap K L
  let P := quadratic a c d
  let R := quadratic (e (f a)) (e (f c)) (e (f d))
  have identity : P*C (e (f b))=R*(X+C b) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (e.injective.comp p)
    · intro i
      have v := congrArg e (h.transform f z i)
      simp only [map_mul,map_add,map_pow] at v
      simp only [P,R,Function.comp_apply,eval_mul,eval_C,eval_add,eval_X,quad_eval]
      have w := h i
      change e (y i)*(e (x i)+b)=a*e (x i)^2+c*e (x i)+d at w
      linear_combination (e (x i)+b)*v-e (f b)*w
    refine (max_le ?_ ?_).trans_lt sz
    · refine natDegree_mul_le.trans ?_
      have u : P.natDegree≤2 := degree_quad _ _ _
      rw [natDegree_C];omega
    · refine natDegree_mul_le.trans ?_
      have u : R.natDegree≤2 := degree_quad _ _ _
      rw [natDegree_add_C,natDegree_X];omega
  have pole := congrArg (eval (-b)) identity
  simp only [eval_mul,eval_C,eval_add,eval_X,neg_add_cancel,mul_zero] at pole
  have fb : f b=0 := e.injective (((mul_eq_zero.mp pole).resolve_left nz).trans (map_zero e).symm)
  rw [fb,map_zero,map_zero,mul_zero] at identity
  have nd : (X+C b : L[X])≠0 := by
    intro t
    have h : (X+C b : L[X]).natDegree=1 := by simp
    rw [t] at h
    simp at h
  obtain ⟨u,v,w⟩ := quad_zero (show R=0 from (mul_eq_zero.mp identity.symm).resolve_right nd)
  exact ⟨e.injective (u.trans (map_zero e).symm),fb,
    e.injective (v.trans (map_zero e).symm),e.injective (w.trans (map_zero e).symm)⟩

lemma Interp.descend (h : Interp x y a b c d) (p : Function.Injective x)
    (sz : 3< Fintype.card I) (nz : eval (-b) (quadratic a c d)≠0) :
    ∃ A B C D : K,algebraMap K L A=a ∧ algebraMap K L B=b ∧
      algebraMap K L C=c ∧ algebraMap K L D=d := by
  have l := h.dual p sz nz
  obtain ⟨A,u⟩ := scalar_of_dual (K:=K) a (fun f z => (l f z).1)
  obtain ⟨B,v⟩ := scalar_of_dual (K:=K) b (fun f z => (l f z).2.1)
  obtain ⟨C,w⟩ := scalar_of_dual (K:=K) c (fun f z => (l f z).2.2.1)
  obtain ⟨D,t⟩ := scalar_of_dual (K:=K) d (fun f z => (l f z).2.2.2)
  exact ⟨A,B,C,D,u,v,w,t⟩

#print axioms Interp.dual
#print axioms Interp.descend
end
end SigmaRankOne

/-! Two affine translates of squared products cannot give the same observations at a transcendental input. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type} [Fintype I]
variable {x y : I → K}
variable {r w U V : L}

lemma exception_one {R : Type} (z : I → R) (inj : Function.Injective z) (a : R) :
    #{i : I | z i=a} ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  exact inj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

lemma apart {R : Type} (f g : I → R) (p : Function.Injective f) (q : Function.Injective g)
    (a b : R) (sz : 2< Fintype.card I) : ∃ i,f i≠a ∧ g i≠b := by
  by_contra! no
  let A : Finset I := {i : I | f i=a}
  let B : Finset I := {i : I | g i=b}
  have sub : (univ : Finset I)⊆A∪B := by
    intro i _
    by_cases l : f i=a
    · exact mem_union_left B (mem_filter.mpr ⟨mem_univ _,l⟩)
    exact mem_union_right A (mem_filter.mpr ⟨mem_univ _,no i l⟩)
  have u := (card_le_card sub).trans (card_union_le A B)
  rw [card_univ] at u
  exact sz.not_ge (u.trans (Nat.add_le_add (exception_one f p a) (exception_one g q b)))

def Collision (x y : I → K) (r w U V : L) :=
  ∀ j,(r+algebraMap K L (x j))^2*(U+algebraMap K L (y j))=
    (w+algebraMap K L (x j))^2*(V+algebraMap K L (y j))

variable [CharZero L]

lemma Collision.ne (h : Collision x y r w U V) (p : Function.Injective x)
    (q : Function.Injective y) (sz : 3< Fintype.card I) (diff : r≠w) : U≠V := by
  rintro rfl
  let e := algebraMap K L
  obtain ⟨i,l,t⟩ := apart (e ∘ x) (e ∘ y) (e.injective.comp p) (e.injective.comp q)
    (-(r+w)/2) (-U) (by omega)
  have j : U+e (y i)≠0 := by intro v;apply t;change e (y i)= -U;linear_combination v
  have u := mul_right_cancel₀ j (h i)
  have a : (r-w)*(r+w+2*e (x i))=0 := by
    change (r+e (x i))^2=(w+e (x i))^2 at u
    linear_combination u
  have z := (mul_eq_zero.mp a).resolve_left (sub_ne_zero.mpr diff)
  apply l
  change e (x i)= -(r+w)/2
  linear_combination z/2

omit [CharZero L] in
lemma no_scalar_square {a b : L} (tr : Transcendental K r) (nz : a≠0)
    (sa : IsAlgebraic K a) (sb : IsAlgebraic K b)
    (hz : IsAlgebraic K (a*(r-b)^2)) : False := by
  have u := hz.mul sa.inv
  rw [← div_eq_mul_inv, mul_div_cancel_left₀ _ nz] at u
  have v := (IsAlgebraic.of_pow (by decide) u).add sb
  rw [sub_add_cancel] at v
  exact tr v

#print axioms apart
#print axioms Collision.ne
#print axioms no_scalar_square
end
end SigmaRankOne

/-! The normalized coefficients of a collision would force algebraicity of the first coordinate. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type} [Fintype I]
variable {x y : I → K}
variable {r w U V : L}
variable [CharZero L]

lemma Collision.separate (h : Collision x y r w U V) (p : Function.Injective x)
    (q : Function.Injective y) (sz : 3< Fintype.card I) (tr : Transcendental K r) :
    r=w := by
  by_contra diff
  have uv := h.ne p q sz diff
  let b := (r+w)/2
  let a := (V-U)/(2*(r-w))
  let c := (V*w-U*r)/(r-w)
  let d := (V*w^2-U*r^2)/(2*(r-w))
  have rw' := sub_ne_zero.mpr diff
  have nz : a≠0 := div_ne_zero (sub_ne_zero.mpr uv.symm) (mul_ne_zero two_ne_zero rw')
  have interp : Interp x y a b c d := by
    intro i
    dsimp only [a,b,c,d]
    field_simp
    linear_combination h i
  have residue : eval (-b) (quadratic a c d)=a*(r-b)^2 := by
    rw [quad_eval]
    dsimp only [a,b,c,d]
    field_simp
    ring
  have pole : eval (-b) (quadratic a c d)≠0 := by
    rw [residue]
    refine mul_ne_zero nz (pow_ne_zero _ (sub_ne_zero.mpr ?_))
    intro j
    apply diff
    dsimp [b] at j
    linear_combination 2*j
  obtain ⟨A,B,C',D,e,g,i,j⟩ := interp.descend p sz pole
  rw [quad_eval,←e,←g,←i,←j] at residue
  apply no_scalar_square tr _ (isAlgebraic_algebraMap A) (isAlgebraic_algebraMap B)
  · rw [←residue]
    exact (((isAlgebraic_algebraMap _).mul ((isAlgebraic_algebraMap _).neg.pow _)).add
      ((isAlgebraic_algebraMap _).mul (isAlgebraic_algebraMap _).neg)).add
        (isAlgebraic_algebraMap _)
  · rwa [e]

#print axioms Collision.separate
end
end SigmaRankOne

/-! A generator fixed by all embeddings of a finite simple extension descends in characteristic zero. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type} [Fintype I]
variable {x y : I → K}
variable [CharZero L] {r U : L}
open IntermediateField

omit [CharZero L] in
lemma Trans_map {B : Type} [Field B] [Algebra K B] (φ : L →ₐ[K] B) (tr : Transcendental K r) :
    Transcendental K (φ r) := fun h => tr ((isAlgebraic_algHom_iff φ φ.injective).mp h)

lemma via_embeddings (R : IntermediateField K L) (al : IsAlgebraic R r)
    (e : ∀ φ : R⟮r⟯ →ₐ[R] AlgebraicClosure L,φ ⟨r,mem_adjoin_simple_self R r⟩ =
      algebraMap L (AlgebraicClosure L) r) : r∈R := by
  let S := R⟮r⟯
  let := IntermediateField.adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp al)
  have small : Fintype.card (S →ₐ[R] AlgebraicClosure L) ≤ 1 := by
    apply Fintype.card_le_one_iff.mpr
    intro f g
    apply adjoin_algHom_ext R
    intro z hz
    obtain rfl := Set.mem_singleton_iff.mp hz
    exact (e f).trans (e g).symm
  rw [AlgHom.card] at small
  have bot : S = ⊥ := finrank_eq_one_iff.mp (le_antisymm small Module.finrank_pos)
  obtain ⟨b,h⟩ := IntermediateField.mem_bot.mp (adjoin_simple_eq_bot_iff.mp bot)
  exact h ▸ b.property

omit [CharZero L] in
lemma conjugate_values (R : IntermediateField K L) (S : IntermediateField R L)
    (φ : S →ₐ[R] AlgebraicClosure L) (ar : r ∈ S) (au : U ∈ S) (x y : K)
    (h : (r+algebraMap K L x)^2*(U+algebraMap K L y)∈R) :
    (algebraMap L (AlgebraicClosure L) r+algebraMap K (AlgebraicClosure L) x)^2*
      (algebraMap L (AlgebraicClosure L) U+algebraMap K (AlgebraicClosure L) y)=
      (φ ⟨r,ar⟩+algebraMap K (AlgebraicClosure L) x)^2*
      (φ ⟨U,au⟩+algebraMap K (AlgebraicClosure L) y) := by
  let e := algebraMap K R
  let v : R := ⟨_,h⟩
  have l : (⟨r,ar⟩+algebraMap R S (e x))^2*(⟨U,au⟩+algebraMap R S (e y))=
      algebraMap R S v := by
    apply S.val.injective
    simp only [map_mul,map_add,map_pow]
    rfl
  have t := congrArg φ l
  simp only [map_mul,map_add,map_pow,AlgHom.commutes] at t
  rw [IsScalarTower.algebraMap_apply K L,IsScalarTower.algebraMap_apply K L _ y]
  rw [IsScalarTower.algebraMap_eq R L] at t
  simp only [RingHom.comp_apply] at t
  change _=(φ ⟨r,ar⟩+algebraMap L _ (algebraMap R L (e x)))^2*
      (φ ⟨U,au⟩+algebraMap L _ (algebraMap R L (e y)))
  rw [t]
  simp only [v,IntermediateField.algebraMap_apply,map_mul,map_add,map_pow]

#print axioms Trans_map
#print axioms via_embeddings
#print axioms conjugate_values
end
end SigmaRankOne

/-! Four or more observations recover both unknowns in any intermediate field. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {I : Type} [Fintype I]
variable {x y : I → K}
variable [CharZero L] {r U : L}
open IntermediateField

omit [CharZero L] in
lemma first_ne (tr : Transcendental K r) (x : K) : r+algebraMap K L x≠0 := by
  intro h
  exact tr ((eq_neg_of_add_eq_zero_left h).symm ▸ (isAlgebraic_algebraMap x).neg)

def value (r U : L) (x y : K) := (r+algebraMap K L x)^2*(U+algebraMap K L y)

omit [CharZero L] in
lemma pull_second (R : IntermediateField K L) (a b : K) (tr : Transcendental K r)
    (m : value r U a b∈R) (hr : r∈R) : U∈R := by
  have hh := R.add_mem hr (R.algebraMap_mem a)
  have j := R.sub_mem (R.div_mem m (R.mul_mem hh hh)) (R.algebraMap_mem b)
  rw [←sq] at j
  have cancel : value r U a b/(r+algebraMap K L a)^2-algebraMap K L b=U :=
    (congrArg (fun z : L => z-algebraMap K L b)
      (mul_div_cancel_left₀ (U+algebraMap K L b) (pow_ne_zero 2 (first_ne tr a)))).trans
        (add_sub_cancel_right _ _)
  exact cancel ▸ (show value r U a b/(r+algebraMap K L a)^2-algebraMap K L b ∈ R from j)

omit [CharZero L] in
lemma algebraic_of_pair (R : IntermediateField K L) (a b c d : K)
    (ne : a≠c) (nz : value r U a b≠0)
    (m : value r U a b∈R) (n : value r U c d∈R) : IsAlgebraic R r := by
  let A := (algebraMap K R) a
  let B := (algebraMap K R) b
  let G := (algebraMap K R) c
  let D := (algebraMap K R) d
  let u : R := ⟨_,m⟩
  let v : R := ⟨_,n⟩
  let P : R[X] := C u*(X+C G)^2-C v*(X+C A)^2+C (D-B)*(X+C A)^2*(X+C G)^2
  refine ⟨P,?_,?_⟩
  · intro nul
    have ev := congrArg (eval (-A)) nul
    simp only [P,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X,neg_add_cancel,
      eval_zero] at ev
    have simp0 : (0:R)^2=0 := by ring
    rw [simp0,mul_zero,mul_zero,zero_mul,add_zero,sub_zero] at ev
    have gu : -A+G≠0 := by
      rw [neg_add_eq_sub]
      exact sub_ne_zero.mpr ((algebraMap K R).injective.ne ne.symm)
    exact mul_ne_zero (show u≠0 from fun z => nz (congrArg Subtype.val z)) (pow_ne_zero 2 gu) ev
  · simp only [P, map_add,map_sub,map_mul,map_pow,aeval_C,aeval_X]
    change value r U a b*(r+algebraMap K L c)^2-value r U c d*(r+algebraMap K L a)^2+
      (algebraMap K L d-algebraMap K L b)*(r+algebraMap K L a)^2*(r+algebraMap K L c)^2=0
    unfold value
    ring

lemma recover (R : IntermediateField K L) (tr : Transcendental K r)
    (p : Function.Injective x) (q : Function.Injective y) (sz : 3< Fintype.card I)
    (m : ∀ i,value r U (x i) (y i) ∈ R) : r∈R ∧ U∈R := by
  obtain ⟨j,_,_⟩ := apart x y p q 0 0 (by omega)
  let e := algebraMap K L
  obtain ⟨k,hk,ku⟩ := apart (e ∘ x) (e ∘ y) (e.injective.comp p)
    (e.injective.comp q) (e (x j)) (-U) (by omega)
  have nz : value r U (x k) (y k)≠0 :=
    mul_ne_zero (pow_ne_zero _ (first_ne tr _))
      (fun h => ku (eq_neg_of_add_eq_zero_right h))
  have al := algebraic_of_pair R (x k) (y k) (x j) (y j) (fun h => hk (congrArg e h)) nz (m k) (m j)
  let S := R⟮r⟯
  have hr : r∈S := mem_adjoin_simple_self R r
  have ms : value r U (x k) (y k) ∈ S := S.algebraMap_mem ⟨_,m k⟩
  have hu : U∈S := pull_second (S.restrictScalars K) _ _ tr ms hr
  have rR : r∈R := by
    apply via_embeddings R al
    intro φ
    symm
    have a : Collision x y (algebraMap L (AlgebraicClosure L) r) (φ ⟨r,hr⟩)
        (algebraMap L (AlgebraicClosure L) U) (φ ⟨U,hu⟩) :=
      fun i => conjugate_values R S φ hr hu _ _ (m i)
    exact a.separate p q sz (Trans_map (IsScalarTower.toAlgHom K L _) tr)
  exact ⟨rR,pull_second R _ _ tr (m k) rR⟩

#print axioms pull_second
#print axioms algebraic_of_pair
#print axioms recover
end
end SigmaRankOne

/-! Degree of a rational function from its field of values at a transcendental argument. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r u : L}
open IntermediateField

def ev (t : Transcendental K r) : RatFunc K →ₐ[K] L :=
  (K⟮r⟯).val.comp (RatFunc.algEquivOfTranscendental r t).toAlgHom

def height (f : RatFunc K) := max f.num.natDegree f.denom.natDegree

@[simp] lemma ev_X (t : Transcendental K r) : ev t RatFunc.X = r :=
  RatFunc.algEquivOfTranscendental_X r t

@[simp] lemma ev_P (t : Transcendental K r) (P : K[X]) :
    ev t (algebraMap K[X] (RatFunc K) P) = aeval r P := by
  change ((RatFunc.algEquivOfTranscendental r t (algebraMap K[X] (RatFunc K) P)):L) = aeval r P
  rw [RatFunc.algEquivOfTranscendental_algebraMap]
  exact aeval_algHom_apply (K⟮r⟯).val _ _ |>.symm

@[simp] lemma ev_C (t : Transcendental K r) (x : K) :
    ev t (RatFunc.C x) = algebraMap K L x := (ev t).commutes _

lemma ev_apply (t : Transcendental K r) (f : RatFunc K) :
    ev t f=aeval r f.num/aeval r f.denom :=
  RatFunc.algEquivOfTranscendental_apply r t f

lemma ev_mem (t : Transcendental K r) (f : RatFunc K) : ev t f∈K⟮r⟯ :=
  (RatFunc.algEquivOfTranscendental r t f).property

lemma ev_exists (t : Transcendental K r) (m : u∈K⟮r⟯) :
    ∃ f : RatFunc K,ev t f=u := by
  obtain ⟨f,hf⟩ := (RatFunc.algEquivOfTranscendental r t).surjective ⟨u,m⟩
  exact ⟨f,congrArg Subtype.val hf⟩

lemma ev_degree (t : Transcendental K r) (f : RatFunc K) :
    relfinrank (K⟮ev t f⟯) (K⟮r⟯) = height f := by
  have j := relfinrank_map_map (K⟮f⟯) (K⟮RatFunc.X⟯) (ev t)
  rw [adjoin_map,adjoin_map,Set.image_singleton,Set.image_singleton,ev_X,
    RatFunc.adjoin_X,relfinrank_top_right,RatFunc.finrank_eq_max_natDegree] at j
  exact j

lemma ev_trans (t : Transcendental K r) {f : RatFunc K} (p : 0< height f) :
    Transcendental K (ev t f) := by
  apply Trans_map (ev t)
  apply RatFunc.transcendental_of_ne_C
  intro e
  obtain ⟨u,v⟩ := (RatFunc.eq_C_iff _).mp e
  simp [height,u,v] at p

#print axioms ev_P
#print axioms ev_exists
#print axioms ev_degree
#print axioms ev_trans
end
end SigmaRankOne

/-! Fraction estimates and the degree-one consequence of simultaneous recovery. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r u : L}
open IntermediateField
variable {A B : K[X]} {f g : RatFunc K}

def frac (A B : K[X]) : RatFunc K := algebraMap K[X] (RatFunc K) A /
    algebraMap K[X] (RatFunc K) B

@[simp] lemma ev_frac (tr : Transcendental K r) (A B : K[X]) :
    ev tr (frac A B)=aeval r A/aeval r B := by simp [frac]

lemma height_le (nz : B≠0) :
    height (frac A B) ≤ max A.natDegree B.natDegree := by
  have h : (frac A B).denom ∣ B := (RatFunc.denom_dvd nz).mpr ⟨A,rfl⟩
  apply max_le_max _ (natDegree_le_of_dvd h nz)
  by_cases n : A=0
  · simp [frac,n]
  exact natDegree_le_of_dvd ((RatFunc.num_dvd n).mpr ⟨B,nz,rfl⟩) n

lemma height_ge (nz : B≠0) (p : A≠0) (cop : IsCoprime A B) :
    A.natDegree ≤ height (frac A B) := by
  have l : (frac A B).num*B=A*(frac A B).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff nz).mpr rfl
  have m : A ∣ (frac A B).num :=
    cop.dvd_of_dvd_mul_right (l.symm ▸ dvd_mul_right _ (frac A B).denom)
  apply le_trans _ (le_max_left _ _)
  apply natDegree_le_of_dvd m
  intro u
  rw [u,zero_mul] at l
  exact mul_ne_zero p (frac A B).denom_ne_zero l.symm

lemma fraction_exists (t : Transcendental K r) (j : B≠0)
    (h : u*aeval r B=aeval r A) : ev t (frac A B) = u := by
  rw [ev_frac]
  exact (div_eq_iff (show aeval r B≠0 from
    fun z => j ((transcendental_iff_injective.mp t) (z.trans (map_zero _).symm)))).mpr h.symm

lemma full_degree (tr : Transcendental K r) (tu : Transcendental K u)
    (sub : u∈K⟮r⟯) (same : ev tu f=ev tr g)
    (pos : 0< height f) (le : height g≤ height f) :
    relfinrank (K⟮u⟯) (K⟮r⟯)=1 := by
  have h := relfinrank_mul_relfinrank (adjoin_simple_le_iff.mpr (ev_mem tu f))
    (adjoin_simple_le_iff.mpr sub)
  rw [ev_degree,same,ev_degree] at h
  have u0 : 0< height g := by
    by_contra! neg
    have eq := Nat.eq_zero_of_le_zero neg
    obtain ⟨x,ex⟩ := (RatFunc.eq_C_iff g).mpr (Nat.max_eq_zero_iff.mp eq)
    rw [ex,ev_C] at same
    apply ev_trans tu pos
    rw [same]
    exact isAlgebraic_algebraMap _
  exact le_antisymm
    (Nat.le_of_mul_le_mul_left (by rw [h,mul_one]; exact le) pos)
    (Nat.pos_of_ne_zero (fun z => by rw [z,mul_zero] at h;omega))

lemma one_map (tr : Transcendental K r) (tu : Transcendental K u)
    (sub : u∈K⟮r⟯) (same : ev tu f=ev tr g)
    (pos : 0< height f) (le : height g≤ height f) :
    ∃ M : RatFunc K,ev tr M=u ∧ height M=1 := by
  obtain ⟨M,e⟩ := ev_exists tr sub
  refine ⟨M,e,?_⟩
  rw [←ev_degree tr,e]
  exact full_degree tr tu sub same pos le

#print axioms height_le
#print axioms height_ge
#print axioms fraction_exists
#print axioms full_degree
#print axioms one_map
end
end SigmaRankOne

/-! Choosing an observation with no cancellation at a pole or at infinity. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r u : L}
variable {I : Type} [Fintype I] {x y z : I → K}
variable {A B : K[X]} {f : RatFunc K}
open IntermediateField

lemma roots_bound (p : Function.Injective x) (nb : B≠0) :
    #{i : I | eval (-(x i)) B=0} ≤ B.natDegree := by
  let t := (fun i => -(x i))
  have m : Function.Injective t := fun _ _ h => p (neg_injective h)
  let S : Finset I := {i : I | eval (-(x i)) B=0}
  have sub : S.image t ⊆ B.roots.toFinset := by
    intro b hb
    obtain ⟨i,v,rfl⟩ := mem_image.mp hb
    exact Multiset.mem_toFinset.mpr ((mem_roots nb).mpr (mem_filter.mp v).2)
  have j := (card_le_card sub).trans (Multiset.toFinset_card_le _)
  rw [card_image_of_injective _ m] at j
  exact j.trans (card_roots' _)

lemma top_coeff_pair (A B : K[X]) (nb : B≠0) :
    A.coeff (max A.natDegree B.natDegree)≠0 ∨
    B.coeff (max A.natDegree B.natDegree)≠0 := by
  rcases le_or_gt A.natDegree B.natDegree with h|h
  · rw [max_eq_right h]
    exact Or.inr (leadingCoeff_ne_zero.mpr nb)
  rw [max_eq_left h.le]
  exact Or.inl (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt h))

lemma vanish_once {a b : K} (h : a≠0 ∨ b≠0) (p : Function.Injective y) :
    #{i : I | a+y i*b=0} ≤1 := by
  apply card_le_one.mpr
  intro i hi j hj
  have l := (mem_filter.mp hi).2
  have r := (mem_filter.mp hj).2
  by_cases e : b=0
  · rw [e,mul_zero,add_zero] at l
    exact (h.elim (fun u => u l) (fun u => u e)).elim
  exact p (mul_right_cancel₀ e (add_left_cancel (l.trans r.symm)))

lemma generic (p : Function.Injective x) (q : Function.Injective y)
    (sz : 3< Fintype.card I) (A B : K[X]) (nb : B≠0) (db : B.natDegree≤2) :
    ∃ i,eval (-(x i)) B≠0 ∧ A.coeff (max A.natDegree B.natDegree)+
      y i*B.coeff (max A.natDegree B.natDegree)≠0 := by
  let n := max A.natDegree B.natDegree
  let T : Finset I := {i : I | eval (-(x i)) B=0}
  let S : Finset I := {i : I | A.coeff n+y i*B.coeff n=0}
  by_contra! no
  have h : (univ : Finset I)⊆T∪S := by
    intro i _
    by_cases m : eval (-(x i)) B=0
    · exact mem_union_left S (mem_filter.mpr ⟨mem_univ _,m⟩)
    exact mem_union_right T (mem_filter.mpr ⟨mem_univ _,no i m⟩)
  have l := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((roots_bound p nb).trans db) (vanish_once (top_coeff_pair A B nb) q)))
  rw [card_univ] at l
  exact sz.not_ge l

lemma linear_coprime {x : K} (m : eval (-x) B≠0) : IsCoprime (X+C x) B := by
  rw [show X+C x=X-C (-x) by simp,(irreducible_X_sub_C _).coprime_iff_not_dvd,dvd_iff_isRoot]
  exact m

#print axioms roots_bound
#print axioms generic
#print axioms linear_coprime
end
end SigmaRankOne

/-! A generic translated observation has full degree. The update increases degree by at most two. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L] {r u : L}
variable {I : Type} [Fintype I] {x y z : I → K}
variable {A B : K[X]} {f : RatFunc K}
open IntermediateField

def input (h U : L) (x y z : K) :=
  ((h+algebraMap K L x)^2+algebraMap K L z*(h+algebraMap K L x)+(algebraMap K L z)^2)*
    (U+algebraMap K L y+algebraMap K L z)-(algebraMap K L z)^3

def outP (A B : K[X]) (x y : K) := (X+C x)^2*(A+C y*B)

def inP (A B : K[X]) (x y z : K) :=
  ((X+C x)^2+C z*(X+C x)+C (z^2))*(A+C (y+z)*B)-C (z^3)*B

lemma out_degree {x y : K} (co : IsCoprime A B) (nb : B≠0) (n : eval (-x) B≠0)
    (j : A.coeff (max A.natDegree B.natDegree)+y*B.coeff (max A.natDegree B.natDegree)≠0) :
    2+max A.natDegree B.natDegree ≤ height (frac (outP A B x y) B) := by
  have h : (A+C y*B).coeff (max A.natDegree B.natDegree)≠0 := by
    rwa [coeff_add,coeff_C_mul]
  have a : A+C y*B≠0 := fun z => h (by rw [z,coeff_zero])
  have d := natDegree_eq_of_le_of_coeff_ne_zero
    (low_degree (le_max_left _ _) ((natDegree_C_mul_le _ _).trans (le_max_right _ _))) h
  have u : X+C x≠0 := fun z => by
    have hh : (X+C x).natDegree=1 := by simp
    simp [z] at hh
  have l : IsCoprime (outP A B x y) B := by
    apply (linear_coprime n).pow_left.mul_left
    rw [mul_comm (C _)]
    exact co.add_mul_left_left _
  have v := height_ge nb (show outP A B x y≠0 from mul_ne_zero (pow_ne_zero 2 u) a) l
  unfold outP at v ⊢
  rwa [natDegree_mul (pow_ne_zero 2 u) a,natDegree_pow,natDegree_add_C,natDegree_X,mul_one,d] at v

lemma in_degree (A B : K[X]) (x y z : K) (nb : B≠0) :
    height (frac (inP A B x y z) B) ≤ 2+max A.natDegree B.natDegree := by
  have n : ((X+C x)^2+C z*(X+C x)+C (z^2)).natDegree≤2 := by
    rw [natDegree_add_C]
    exact low_degree (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have l : (A+C (y+z)*B).natDegree ≤ max A.natDegree B.natDegree :=
    low_degree (le_max_left _ _) ((natDegree_C_mul_le _ _).trans (le_max_right _ _))
  apply (height_le nb).trans
  refine max_le ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add n l)) ((natDegree_C_mul_le _ _).trans ?_))) ?_ <;> omega

lemma out_eval {x y : K} (tr : Transcendental K r) (nb : B≠0)
    (h : u*aeval r B=aeval r A) :
    ev tr (frac (outP A B x y) B)=value r u x y := by
  apply fraction_exists tr nb
  simp only [value,outP,map_mul,map_add,aeval_C,map_pow,aeval_X]
  linear_combination (r+algebraMap K L x)^2*h

lemma in_eval {x y z : K} (tr : Transcendental K r) (nb : B≠0)
    (h : u*aeval r B=aeval r A) :
    ev tr (frac (inP A B x y z) B)=input r u x y z := by
  apply fraction_exists tr nb
  simp only [input,inP,map_mul,map_add,aeval_C,map_pow,aeval_X,map_sub]
  linear_combination ((r+algebraMap K L x)^2+algebraMap K L z*(r+algebraMap K L x)+
    (algebraMap K L z)^2)*h

#print axioms out_degree
#print axioms in_degree
#print axioms out_eval
#print axioms in_eval
end
end SigmaRankOne

/-! Two successive normalized records and an uncancelled rational graph. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField

structure Samples (I K : Type) [Fintype I] [Field K] where
  x : I → K
  y : I → K
  z : I → K
  ix : Function.Injective x
  iy : Function.Injective y
  iz : Function.Injective z
  nz : ∀ i,z i≠0
  size : 5< Fintype.card I

structure Graph (K : Type) [Field K] where
  A : K[X]
  B : K[X]
  den : B≠0
  cop : IsCoprime A B
  da : A.natDegree≤2
  db : B.natDegree≤2

def Graph.atPoint (g : Graph K) (r v : L) := v*aeval r g.B=aeval r g.A

structure Link (s : Samples I K) (h U r V : L) : Prop where
  law : ∀ i,value r V (s.x i) (s.y i)=input h U (s.x i) (s.y i) (s.z i)
  step : h≠r
  next : U≠V
  skip : ∀ i,value h U (s.x i) (s.y i)≠input r V (s.x i) (s.y i) (s.z i)

variable {h U r V : L} {s : Samples I K} {g : Graph K}

lemma Samples.some_full (s : Samples I K) (g : Graph K) :
    ∃ i,2+max g.A.natDegree g.B.natDegree ≤
      height (frac (outP g.A g.B (s.x i) (s.y i)) g.B) := by
  obtain ⟨i,u,v⟩ := generic s.ix s.iy (by have := s.size;omega) g.A g.B g.den g.db
  exact ⟨i,out_degree g.cop g.den u v⟩

lemma input_mem (R : IntermediateField K L) (a b c : K) (m : h∈R) (n : U∈R) :
    input h U a b c ∈ R := by
  have t := R.add_mem m (R.algebraMap_mem a)
  have u := R.algebraMap_mem c
  unfold input
  rw [sq,sq,pow_succ,sq]
  exact R.sub_mem (R.mul_mem (R.add_mem (R.add_mem (R.mul_mem t t) (R.mul_mem u t))
    (R.mul_mem u u)) (R.add_mem (R.add_mem n (R.algebraMap_mem b)) u))
      (R.mul_mem (R.mul_mem u u) u)

lemma lagged (h a b c : K) (U : L) :
    input (algebraMap K L h) U a b c=algebraMap K L ((h+a)^2+c*(h+a)+c^2)*
      (U+algebraMap K L b+algebraMap K L c)-algebraMap K L (c^3) := by simp [input]

lemma lagged_mem (h a b c : K) (U : L)
    (t : Transcendental K (input (algebraMap K L h) U a b c)) :
    U∈K⟮input (algebraMap K L h) U a b c⟯ := by
  rw [lagged] at t ⊢
  let e := algebraMap K L
  let d := (h+a)^2+c*(h+a)+c^2
  have nz : e d≠0 := by
    intro v
    apply t
    rw [show algebraMap K L ((h+a)^2+c*(h+a)+c^2)=0 from v,zero_mul,zero_sub]
    exact (isAlgebraic_algebraMap _).neg
  let u := e d*(U+e b+e c)-e (c^3)
  let R := K⟮u⟯
  have mem := R.sub_mem (R.sub_mem (R.div_mem (R.add_mem (mem_adjoin_simple_self K u)
    (R.algebraMap_mem (c^3))) (R.algebraMap_mem d)) (R.algebraMap_mem c)) (R.algebraMap_mem b)
  change (u+e (c^3))/(e d)-e c-e b ∈ R at mem
  dsimp only [u] at mem
  rwa [sub_add_cancel,mul_div_cancel_left₀ _ nz,add_sub_cancel_right,add_sub_cancel_right] at mem

#print axioms Samples.some_full
#print axioms input_mem
#print axioms lagged_mem
end
end SigmaRankOne

/-! A constant predecessor is impossible. A transcendental one forces degree one. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable [CharZero L]

lemma Link.prev_mem (l : Link s h U r V) (tr : Transcendental K r) (R : IntermediateField K L)
    (m : h∈R) (n : U∈R) : r∈R := by
  apply (recover (r:=r) (U:=V) R tr s.ix s.iy (by have := s.size;omega) _).1
  intro i
  rw [l.law]
  exact input_mem R _ _ _ m n

lemma Link.no_scalar (l : Link s h U r V) (tr : Transcendental K r)
    (v : g.atPoint r V) (a : K) (ha : algebraMap K L a=h) : False := by
  subst h
  obtain ⟨i,p⟩ := s.some_full g
  let f := frac (outP g.A g.B (s.x i) (s.y i)) g.B
  have t : ev tr f=input (algebraMap K L a) U (s.x i) (s.y i) (s.z i) :=
    (out_eval tr g.den v).trans (l.law i)
  have w : Transcendental K (ev tr f) := ev_trans tr ((by omega : 0<2+max g.A.natDegree g.B.natDegree).trans_le p)
  have u : U∈K⟮ev tr f⟯ := by
    rw [t] at w ⊢
    exact lagged_mem _ _ _ _ _ w
  have mr := l.prev_mem tr (K⟮ev tr f⟯) (IntermediateField.algebraMap_mem _ _) u
  have z : height f=1 := (ev_degree tr f).symm.trans
    (relfinrank_eq_one_of_le (adjoin_simple_le_iff.mpr mr))
  exact (show 2+max g.A.natDegree g.B.natDegree≤1 from p.trans_eq z) |>.not_gt (by omega)

lemma Link.forced (l : Link s h U r V) (tr : Transcendental K r)
    (th : Transcendental K h) (v : g.atPoint r V) (u : g.atPoint h U) :
    (∃ M : RatFunc K,ev th M=r ∧ height M=1) ∧
    ∃ i,2+max g.A.natDegree g.B.natDegree ≤
      (inP g.A g.B (s.x i) (s.y i) (s.z i)).natDegree := by
  have uh : U∈K⟮h⟯ := by
    rw [←fraction_exists th g.den u]
    exact ev_mem _ _
  have sub := l.prev_mem tr (K⟮h⟯) (mem_adjoin_simple_self _ _) uh
  obtain ⟨i,p⟩ := s.some_full g
  let f := frac (outP g.A g.B (s.x i) (s.y i)) g.B
  let P := inP g.A g.B (s.x i) (s.y i) (s.z i)
  have t : ev tr f = ev th (frac P g.B) :=
    (out_eval tr g.den v).trans ((l.law i).trans (in_eval th g.den u).symm)
  have j : 0< height f := lt_of_lt_of_le (by omega : 0<2+max g.A.natDegree g.B.natDegree) p
  have d := (in_degree g.A g.B (s.x i) (s.y i) (s.z i) g.den).trans p
  refine ⟨one_map th tr sub t j d,i,?_⟩
  have e := relfinrank_mul_relfinrank (adjoin_simple_le_iff.mpr (ev_mem tr f))
    (adjoin_simple_le_iff.mpr sub)
  rw [full_degree th tr sub t j d,mul_one,ev_degree,t,ev_degree] at e
  have l := p.trans (e.le.trans (height_le g.den))
  change 2+max g.A.natDegree g.B.natDegree ≤ P.natDegree
  change 2+max g.A.natDegree g.B.natDegree ≤ max P.natDegree g.B.natDegree at l
  omega

#print axioms Link.no_scalar
#print axioms Link.forced
end
end SigmaRankOne

/-! A two-step return contradicts strict increase, including at exceptional later points. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}

lemma subst_at (th : Transcendental K h) {M : RatFunc K} (e : ev th M=r)
    (A B : K[X]) :
    ev th (aeval M A/aeval M B) = aeval r A/aeval r B := by
  rw [map_div₀,←aeval_algHom_apply,←aeval_algHom_apply,e]

lemma Link.no_swap (l : Link s h U r V) (tr : Transcendental K r)
    (th : Transcendental K h) (v : g.atPoint r V) (u : g.atPoint h U)
    (M : RatFunc K) (e : ev th M=r) (f : ev tr M=h) : False := by
  obtain ⟨i,_,_⟩ := apart s.x s.y s.ix s.iy 0 0 (by have := s.size;omega)
  let P := outP g.A g.B (s.x i) (s.y i)
  let Q := inP g.A g.B (s.x i) (s.y i) (s.z i)
  have j : aeval M P/aeval M g.B=frac Q g.B := by
    apply (show Function.Injective (ev th) from (ev th).injective)
    rw [subst_at th e,←ev_frac tr]
    exact (out_eval tr g.den v).trans ((l.law i).trans (in_eval th g.den u).symm)
  apply l.skip i
  have w := congrArg (ev tr) j
  rw [subst_at tr f,←ev_frac th] at w
  exact (out_eval th g.den u).symm.trans (w.trans (in_eval tr g.den v))

lemma Link.no_affine_swap (l : Link s h U r V) (tr : Transcendental K r)
    (th : Transcendental K h) (v : g.atPoint r V) (u : g.atPoint h U)
    (c : K) (e : r=algebraMap K L c-h) : False := by
  apply l.no_swap tr th v u (RatFunc.C c-RatFunc.X)
  · rw [map_sub,ev_X,ev_C,e]
  rw [map_sub,ev_X,ev_C,e]
  ring

lemma Link.no_inversion (l : Link s h U r V) (tr : Transcendental K r)
    (th : Transcendental K h) (v : g.atPoint r V) (u : g.atPoint h U)
    (a b : K) (e : (r-algebraMap K L a)*(h-algebraMap K L a)=algebraMap K L b) : False := by
  apply l.no_swap tr th v u (RatFunc.C a+RatFunc.C b/(RatFunc.X-RatFunc.C a))
  · rw [map_add,map_div₀,map_sub,ev_X,ev_C,ev_C,←e,mul_div_cancel_right₀,add_sub_cancel]
    exact sub_ne_zero.mpr (fun z => th (z.symm ▸ isAlgebraic_algebraMap a))
  rw [map_add,map_div₀,map_sub,ev_X,ev_C,ev_C,←e,mul_div_cancel_left₀,add_sub_cancel]
  exact sub_ne_zero.mpr (fun z => tr (z.symm ▸ isAlgebraic_algebraMap a))

#print axioms Link.no_swap
#print axioms Link.no_affine_swap
#print axioms Link.no_inversion
end
end SigmaRankOne

/-! Two presentations of a degree-one rational function. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}

lemma no_constant (th : Transcendental K h) (a : K) : h≠algebraMap K L a :=
  fun e => th (e.symm ▸ isAlgebraic_algebraMap a)

lemma poly_nonzero {R : K[X]} (th : Transcendental K h) (n : R≠0) :
    aeval h R ≠ 0 := fun z => n ((transcendental_iff_injective.mp th)
      (z.trans (map_zero _).symm))

lemma mobius (th : Transcendental K h) (tr : Transcendental K r)
    (M : RatFunc K) (e : ev th M=r) (b : height M=1) :
    (∃ a c : K,a≠0 ∧ r=algebraMap K L a*h+algebraMap K L c) ∨
    ∃ a t c : K,c≠0 ∧ (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c := by
  obtain ⟨a,k,p⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show M.num.natDegree≤1 from (le_max_left _ M.denom.natDegree).trans_eq b)
  obtain ⟨d,j,q⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show M.denom.natDegree≤1 from (le_max_right M.num.natDegree _).trans_eq b)
  have hden := poly_nonzero th M.denom_ne_zero
  rw [ev_apply] at e
  have g := (div_eq_iff hden).mp e
  let F := algebraMap K L
  rw [p,q] at g
  rw [q] at hden
  simp only [map_mul,map_add,aeval_X,aeval_C] at g hden
  change F a*h+F k=r*(F d*h+F j) at g
  by_cases n : d=0
  · left
    subst d
    rw [map_zero,zero_mul,zero_add] at hden g
    have eq : r=F (a/j)*h+F (k/j) := by
      rw [map_div₀,map_div₀]
      have hj : F j≠0 := hden
      field_simp
      linear_combination -g
    refine ⟨a/j,k/j,?_,eq⟩
    intro z
    rw [z,map_zero,zero_mul,zero_add] at eq
    exact no_constant tr _ eq
  right
  have nd : F d≠0 := (_root_.map_ne_zero F).mpr n
  have l : (r-F (a/d))*(h-F (-j/d))=F ((k*d-a*j)/d^2) := by
    simp only [map_div₀,map_sub,map_neg,map_mul,map_pow]
    field_simp
    linear_combination -F d*g
  refine ⟨a/d,-j/d,(k*d-a*j)/d^2,?_,l⟩
  intro z
  rw [z,map_zero] at l
  exact mul_ne_zero (sub_ne_zero.mpr (no_constant tr _))
    (sub_ne_zero.mpr (no_constant th _)) l

lemma short_poly {P : K[X]} (d : P.natDegree≤2) :
    P=quadratic (P.coeff 2) (P.coeff 1) (P.coeff 0) := by
  have u := P.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at u
  unfold quadratic
  linear_combination u

#print axioms mobius
#print axioms short_poly
end
end SigmaRankOne

/-! Clear the denominator when a degree-one map carries infinity to a finite point. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {a t c : K} {P : K[X]}

def hat (P : K[X]) (a t c : K) :=
  C (eval a P)*(X-C t)^2+C ((2*P.coeff 2*a+P.coeff 1)*c)*(X-C t)+C (P.coeff 2*c^2)

lemma hat_quad (P : K[X]) (a t c : K) : (hat P a t c).natDegree≤2 := by
  unfold hat
  rw [natDegree_add_C]
  exact low_degree ((natDegree_C_mul_le _ _).trans (by simp))
    ((natDegree_C_mul_le _ _).trans (by simp))

lemma hat_lead (P : K[X]) (a t c : K) : (hat P a t c).coeff 2=eval a P := by
  have e : (X-C t)^2=X^2-(C (2*t))*X+C (t^2) := by
    simp only [map_mul,map_ofNat,map_pow]
    ring
  simp only [hat,e,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
  simp

lemma hat_at (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c)
    (d : P.natDegree≤2) :
    aeval h (hat P a t c)=(h-algebraMap K L t)^2*aeval r P := by
  have v : eval a P=P.coeff 2*a^2+P.coeff 1*a+P.coeff 0 :=
    (congrArg (eval a) (short_poly d)).trans (quad_eval _ _ _ _)
  have w : aeval r P=algebraMap K L (P.coeff 2)*r^2+
      algebraMap K L (P.coeff 1)*r+algebraMap K L (P.coeff 0) := by
    exact (congrArg (aeval r) (short_poly d)).trans (by simp [quadratic])
  simp only [hat,v,w,map_add,map_mul,map_sub,map_pow,aeval_X,aeval_C,map_ofNat,←e]
  ring

lemma hat_nonzero (g : Graph K) (tr : Transcendental K r)
    (th : Transcendental K h)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c) :
    hat g.B a t c ≠ 0 := by
  intro z
  have w := hat_at e g.db
  rw [z,map_zero] at w
  exact mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr (no_constant th t)))
    (poly_nonzero tr g.den) w.symm

#print axioms hat_quad
#print axioms hat_lead
#print axioms hat_at
#print axioms hat_nonzero
end
end SigmaRankOne

/-! Clearing all denominators and lifting the equations to polynomial identities. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {a t c : K} {P : K[X]}

def poleNumer (g : Graph K) (a t c x : K) (y : K) :=
  (C (a+x)*(X-C t)+C c)^2*(hat g.A a t c+C y*hat g.B a t c)

lemma poleNumer_bound (g : Graph K) (a t c x y : K) :
    (poleNumer g a t c x y).natDegree≤4 := by
  have j : (C (a+x)*(X-C t)+C c).natDegree≤1 := by
    rw [natDegree_add_C]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  refine natDegree_mul_le.trans (Nat.add_le_add (show _≤2 from ?_)
    (low_degree (hat_quad _ _ _ _) ((natDegree_C_mul_le _ _).trans (hat_quad _ _ _ _))))
  rw [natDegree_pow]
  omega

lemma poleNumer_at (g : Graph K) (x y : K)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c) :
    aeval h (poleNumer g a t c x y)=(h-algebraMap K L t)^4*aeval r (outP g.A g.B x y) := by
  simp only [poleNumer,map_mul,map_add,map_pow,map_sub,aeval_C,aeval_X,hat_at e g.da,
    hat_at e g.db,outP,←e]
  ring

lemma cross_at (v : g.atPoint r V) (u : g.atPoint h U) (l : Link s h U r V) (i : I) :
    aeval r (outP g.A g.B (s.x i) (s.y i))*aeval h g.B =
    aeval r g.B*aeval h (inP g.A g.B (s.x i) (s.y i) (s.z i)) := by
  have w : aeval r (outP g.A g.B (s.x i) (s.y i))=
      value r V (s.x i) (s.y i)*aeval r g.B := by
    simp only [outP,value,map_mul,map_add,map_pow,aeval_C,aeval_X,←show V*aeval r g.B=aeval r g.A from v]
    ring
  have b : aeval h (inP g.A g.B (s.x i) (s.y i) (s.z i))=
      input h U (s.x i) (s.y i) (s.z i)*aeval h g.B := by
    simp only [inP,input,map_mul,map_add,map_sub,map_pow,aeval_C,aeval_X,←show U*aeval h g.B=aeval h g.A from u]
    ring
  rw [b,w,l.law]
  ring

lemma pole_cross (v : g.atPoint r V) (u : g.atPoint h U) (l : Link s h U r V)
    (th : Transcendental K h)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c) (i : I) :
    poleNumer g a t c (s.x i) (s.y i)*g.B =
      ((X-C t)^2*hat g.B a t c)*inP g.A g.B (s.x i) (s.y i) (s.z i) := by
  apply (transcendental_iff_injective.mp th)
  simp only [map_mul,map_pow,map_sub,aeval_C,aeval_X,poleNumer_at g _ _ e,hat_at e g.db]
  linear_combination (h-algebraMap K L t)^4 * cross_at v u l i

#print axioms poleNumer_bound
#print axioms poleNumer_at
#print axioms cross_at
#print axioms pole_cross
end
end SigmaRankOne

/-! At a non-affine transform the substituted denominator must be constant. The pole is a two-cycle with infinity. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {a t c : K} {P : K[X]}

lemma hat_constant (v : g.atPoint r V) (u : g.atPoint h U) (l : Link s h U r V)
    (th : Transcendental K h) (tr : Transcendental K r)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c)
    (i : I) (d : 2+max g.A.natDegree g.B.natDegree ≤
      (inP g.A g.B (s.x i) (s.y i) (s.z i)).natDegree) :
    (hat g.B a t c).natDegree=0 := by
  have h1 : X-C t≠0 := (irreducible_X_sub_C _).ne_zero
  have h2 := hat_nonzero g tr th e
  have h3 := ne_zero_of_natDegree_gt (show 0<
      (inP g.A g.B (s.x i) (s.y i) (s.z i)).natDegree from by omega)
  have b := (natDegree_mul_le.trans
    (Nat.add_le_add_right (poleNumer_bound g a t c (s.x i) (s.y i)) g.B.natDegree) :
    (poleNumer g a t c (s.x i) (s.y i)*g.B).natDegree≤4+g.B.natDegree)
  rw [pole_cross v u l th e i,natDegree_mul (mul_ne_zero (pow_ne_zero 2 h1) h2) h3,
    natDegree_mul (pow_ne_zero 2 h1) h2,natDegree_pow,natDegree_X_sub_C] at b
  omega

lemma pole_obstruction (v : g.atPoint r V) (u : g.atPoint h U) (l : Link s h U r V)
    (th : Transcendental K h) (tr : Transcendental K r)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c)
    (i : I) (d : (hat g.B a t c).natDegree=0) :
    (a+s.x i)^2+s.z i*(a+s.x i)+(s.z i)^2=0 := by
  by_contra nz
  have nt : a≠t := fun z => by subst t;exact l.no_inversion tr th v u _ _ e
  have n := hat_nonzero g tr th e
  have z : eval a g.B=0 :=
    (hat_lead g.B a t c).symm.trans (coeff_eq_zero_of_natDegree_lt (by omega))
  have na : eval a g.A≠0 := by
    intro za
    obtain ⟨f,b,k⟩ := g.cop
    have w := congrArg (eval a) k
    simp [za,z] at w
  have nh : eval a (hat g.B a t c)≠0 := by
    rw [eq_C_of_natDegree_eq_zero d,eval_C]
    intro w
    apply n
    exact (eq_C_of_natDegree_eq_zero d).trans (by rw [w,map_zero])
  have p := congrArg (eval a) (pole_cross v u l th e i)
  simp only [inP,eval_add,eval_C,eval_X,eval_sub,eval_mul,eval_pow,z,mul_zero,add_zero,sub_zero] at p
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr nt)) nh) (mul_ne_zero nz na) p.symm

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma impossible_pole [CharZero L] (v : g.atPoint r V) (u : g.atPoint h U)
    (l : Link s h U r V) (th : Transcendental K h) (tr : Transcendental K r)
    (e : (r-algebraMap K L a)*(h-algebraMap K L t)=algebraMap K L c) : False := by
  obtain ⟨i,d⟩ := (l.forced tr th v u).2
  have z := pole_obstruction v u l th tr e i (hat_constant v u l th tr e i d)
  nlinarith [sq_pos_of_ne_zero (s.nz i),sq_nonneg (2*(a+s.x i)+s.z i)]

#print axioms hat_constant
#print axioms pole_obstruction
#print axioms impossible_pole
end
end SigmaRankOne

/-! Keep two specified coefficients with a common degree bound. Reflection makes the product rule uniform, even at degree zero. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K : Type} [Field K] {P Q : K[X]} {a b c d : K} {m n : ℕ}

structure Front (P : K[X]) (n : ℕ) (a b : K) : Prop where
  deg : P.natDegree≤ n
  top : (reflect n P).coeff 0=a
  nxt : (reflect n P).coeff 1=b

lemma Front.add (p : Front P n a b) (q : Front Q n c d) :
    Front (P+Q) n (a+c) (b+d) := by
  refine ⟨low_degree p.deg q.deg,?_,?_⟩ <;>
    simp only [reflect_add,coeff_add,p.top,p.nxt,q.top,q.nxt]

lemma Front.scale (p : Front P n a b) (u : K) :
    Front (C u*P) n (u*a) (u*b) := by
  refine ⟨(natDegree_C_mul_le _ _).trans p.deg,?_,?_⟩ <;>
    simp only [reflect_C_mul,coeff_C_mul,p.top,p.nxt]

lemma low_zero (h : P.natDegree+2≤ n) : Front P n 0 0 := by
  refine ⟨by omega,?_,?_⟩
  · rw [coeff_reflect,revAt_zero,coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [coeff_reflect,revAt_le (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

lemma Front.drop (p : Front P n a b) (h : Q.natDegree+2≤ n) :
    Front (P-Q) n a b := by
  have q := low_zero h
  refine ⟨(natDegree_sub_le _ _).trans (max_le p.deg q.deg),?_,?_⟩
  · rw [reflect_sub,coeff_sub,p.top,q.top,sub_zero]
  rw [reflect_sub,coeff_sub,p.nxt,q.nxt,sub_zero]

lemma coeff1 (P Q : K[X]) : (P*Q).coeff 1=P.coeff 0*Q.coeff 1+P.coeff 1*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => P.coeff i * Q.coeff j)]
  simp [sum_range_succ]

lemma Front.mul (p : Front P m a b) (q : Front Q n c d) :
    Front (P*Q) (m+n) (a*c) (a*d+b*c) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.deg q.deg),?_,?_⟩
  · rw [reflect_mul _ _ p.deg q.deg,coeff_zero_eq_eval_zero,eval_mul,←coeff_zero_eq_eval_zero,←coeff_zero_eq_eval_zero,p.top,q.top]
  rw [reflect_mul _ _ p.deg q.deg,coeff1,p.top,p.nxt,q.top,q.nxt]

lemma Front.unique (p : Front P n a b) (q : Front Q n c d) (e : P=Q) :
    a=c ∧ b=d := by
  subst Q
  exact ⟨p.top.symm.trans q.top,p.nxt.symm.trans q.nxt⟩

#print axioms Front.add
#print axioms Front.scale
#print axioms low_zero
#print axioms Front.drop
#print axioms Front.mul
#print axioms Front.unique
end
end SigmaRankOne

/-! Effect of an affine change of variable on the first two coefficients. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K : Type} [Field K] {P Q : K[X]} {a b c d : K} {m n : ℕ}

lemma Front.base (P : K[X]) (n : ℕ) (h : P.natDegree≤ n) :
    Front P n (P.coeff n) ((reflect n P).coeff 1) :=
  ⟨h,by rw [coeff_reflect,revAt_zero],rfl⟩

lemma front_line (a b : K) : Front (C a*X+C b) 1 a b := by
  refine ⟨natDegree_linear_le,?_,?_⟩ <;>
    simp

lemma front_square (a b : K) : Front ((C a*X+C b)^2) 2 (a^2) (2*a*b) := by
  rw [sq,sq,show 2*a*b=a*b+b*a by ring]
  exact (front_line _ _).mul (front_line _ _)

lemma front_reduce (a b : K) : Front (C a*X+C b) 2 0 a := by
  refine ⟨natDegree_linear_le.trans (by decide),?_,?_⟩ <;>
    simp [coeff_reflect,coeff_C_mul,coeff_X]

lemma Front.compose (p : Front P n a b) (small : n≤2) (w j : K) (nw : w≠0) :
    Front (P.comp (C w*X+C j)) n (w^n*a)
      (w^n*(b+n*j*a)/w) := by
  obtain ⟨d,t,u⟩ := p
  rw [coeff_reflect,revAt_zero] at t
  rw [coeff_reflect] at u
  subst a b
  interval_cases n
  · have f : P=C (P.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have h : P.coeff (revAt 0 1)=0 := coeff_eq_zero_of_natDegree_lt (by
      rw [revAt_eq_self_of_lt (by decide)];omega)
    rw [h,show P.comp _=C (P.coeff 0) from (congrArg (fun Q : K[X] => Q.comp (C w*X+C j)) f).trans C_comp]
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_add,zero_div]
    refine ⟨by simp,?_,?_⟩
    · simp
    rw [coeff_reflect,revAt_eq_self_of_lt (by decide)]
    simp
  · have f := eq_X_add_C_of_natDegree_le_one d
    rw [show P.comp _=_ from congrArg (fun Q => Q.comp (C w*X+C j)) f,add_comp,mul_comp,
      X_comp,C_comp,C_comp,revAt_le (by decide)]
    simp only [Nat.reduceSub,pow_one,Nat.cast_one,one_mul,mul_div_cancel_left₀ _ nw]
    rw [show C (P.coeff 1)*(C w*X+C j)+C (P.coeff 0)=
      C (w*P.coeff 1)*X+C (P.coeff 0+j*P.coeff 1) by simp only [map_mul,map_add];ring]
    exact front_line _ _
  · have f := short_poly d
    rw [show P.comp _=_ from congrArg (fun Q => Q.comp (C w*X+C j)) f,revAt_le (by decide)]
    simp only [quadratic,add_comp,mul_comp,pow_comp,C_comp,X_comp]
    have l := (((front_square w j).scale (P.coeff 2)).add
      ((front_reduce w j).scale (P.coeff 1))).add
        (low_zero (P:=C (P.coeff 0)) (by simp))
    convert l using 1
    · ring
    · push_cast
      field_simp
      ring

#print axioms front_line
#print axioms front_square
#print axioms front_reduce
#print axioms Front.compose
end
end SigmaRankOne

/-! The two leading terms of the output and the updated input under an affine change. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K : Type} [Field K] {P Q : K[X]} {a b c d : K} {m n : ℕ}
variable {D E w j x y z : K}

lemma front_factor (x z : K) :
    Front ((X+C x)^2+C z*(X+C x)+C (z^2)) 2 1 (2*x+z) := by
  have e := ((front_square 1 x).add ((front_reduce 1 x).scale z)).add
    (low_zero (P:=C (z^2)) (by simp))
  simpa using e

lemma front_output (a1 : Front (P+C y*Q) m a b) (k : m≤2) (w j x : K) (nw : w≠0) :
    Front ((outP P Q x y).comp (C w*X+C j)) (2+m)
      (w^2*(w^m*a))
      (w^2*(w^m*(b+m*j*a)/w)+2*w*(j+x)*(w^m*a)) := by
  unfold outP
  rw [mul_comp,pow_comp,add_comp,X_comp,C_comp,add_assoc,←map_add]
  exact (front_square _ _).mul (a1.compose k _ _ nw)

lemma front_input (c1 : Front (P+C (y+z)*Q) m c d) (le : Q.natDegree≤ m) (x : K) :
    Front (inP P Q x y z) (2+m) c (d+(2*x+z)*c) := by
  have v := (front_factor x z).mul c1
  have u := (natDegree_C_mul_le (z^3) Q).trans le
  simp only [one_mul] at v
  exact v.drop (by omega)

lemma front_match (p : Front (P+C y*Q) m a b) (k : m≤2)
    (q : Front Q n D E) (s : Front (P+C (y+z)*Q) m c d)
    (nm : n≤ m) (nw : w≠0)
    (h : ((outP P Q x y).comp (C w*X+C j))*Q=
      Q.comp (C w*X+C j)*inP P Q x y z) :
    w^2*(w^m*a)*D=w^n*D*c ∧
    w^2*(w^m*a)*E+(w^2*(w^m*(b+m*j*a)/w)+2*w*(j+x)*(w^m*a))*D=
      (w^n*D)*(d+(2*x+z)*c)+(w^n*(E+n*j*D)/w)*c := by
  have l := (front_output p k w j x nw).mul q
  have r := (q.compose (nm.trans k) w j nw).mul (front_input s (q.deg.trans nm) x)
  rw [Nat.add_comm n (2+m)] at r
  exact l.unique r h

#print axioms front_factor
#print axioms front_output
#print axioms front_input
#print axioms front_match
end
end SigmaRankOne

/-! After clearing denominators only the excess degree remains in the leading constraints. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K : Type} [Field K] {P Q : K[X]} {a b c d : K} {m n : ℕ}
variable {D E w j x y z : K}

def Leading (m : ℕ) (w j x z D E a b c d : K) :=
  w^(m+2)*a=c ∧
  w^(m+1)*((b+(((m:K)+2)*j+2*x)*a)*D-a*E)=
    (d+(2*x+z)*c)*D-c*E

lemma leading_of_front (p : Front (P+C y*Q) (n+m) a b) (k : n+m≤2)
    (q : Front Q n D E) (s : Front (P+C (y+z)*Q) (n+m) c d) (nD : D≠0)
    (nw : w≠0)
    (h : ((outP P Q x y).comp (C w*X+C j))*Q=
      Q.comp (C w*X+C j)*inP P Q x y z) :
    Leading m w j x z D E a b c d := by
  obtain ⟨l,r⟩ := front_match p k q s (by omega) nw h
  rw [pow_add] at l r
  push_cast at r
  have e : w^(m+2)*a=c := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n nw) nD)
    rw [pow_add]
    linear_combination l
  refine ⟨e,?_⟩
  have s1 : w*(w^2*(w^n*w^m*a)*E)+(w^2*(w^n*w^m*(b+((n:K)+m)*j*a))+
      w*2*w*(j+x)*(w^n*w^m*a))*D=
      w*((w^n*D)*(d+(2*x+z)*c))+(w^n*(E+n*j*D))*c := by
    linear_combination (norm:= (field_simp; ring)) w*r
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero n nw) nw)
  rw [pow_add,pow_one]
  rw [pow_add] at e
  linear_combination s1 - w^n*((n:K)*j*D+(w+1)*E)*e

#print axioms leading_of_front
end
end SigmaRankOne

/-! An affine branch inherits the leading identities for each sample. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {w j : K} {a b D E : K} {n m : ℕ}

structure Affine (s : Samples I K) (g : Graph K) (h U r V : L) (w j : K) : Prop
    extends Link s h U r V where
  th : Transcendental K h
  tr : Transcendental K r
  u : g.atPoint h U
  v : g.atPoint r V
  step_eq : r=algebraMap K L w*h+algebraMap K L j
  nw : w≠0

lemma affine_case [LinearOrder K] [IsStrictOrderedRing K] [CharZero L]
    (l : Link s h U r V) (th : Transcendental K h) (tr : Transcendental K r)
    (v : g.atPoint r V) (u : g.atPoint h U) :
    ∃ w j,Affine s g h U r V w j := by
  obtain ⟨M,e,b⟩ := (l.forced tr th v u).1
  rcases mobius th tr M e b with ⟨w,j,n,f⟩|⟨a,t,c,_,f⟩
  · exact ⟨w,j,l,th,tr,u,v,f,n⟩
  exact (impossible_pole v u l th tr f).elim

lemma Affine.identity (p : Affine s g h U r V w j) (i : I) :
    (outP g.A g.B (s.x i) (s.y i)).comp (C w*X+C j)*g.B=
    g.B.comp (C w*X+C j)*inP g.A g.B (s.x i) (s.y i) (s.z i) := by
  apply transcendental_iff_injective.mp p.th
  rw [map_mul,map_mul,aeval_comp,aeval_comp,map_add,map_mul,aeval_C,aeval_X,aeval_C,←p.step_eq]
  exact cross_at p.v p.u p.toLink i

lemma Affine.minus (p : Affine s g h U r V w j) : w≠ -1 := by
  intro e
  apply p.toLink.no_affine_swap p.tr p.th p.v p.u j
  rw [p.step_eq,e,map_neg,map_one]
  ring

lemma Affine.translation (p : Affine s g h U r V w j) (e : w=1) : j≠0 := by
  intro z
  apply p.step
  rw [p.step_eq,e,z,map_zero,map_one,one_mul,add_zero]

lemma Affine.compare (p : Affine s g h U r V w j)
    (k : n+m≤2) (f : Front g.A (n+m) a b)
    (q : Front g.B n D E) (nD : D≠0)
    {d e : K} (t : Front g.B (n+m) d e) (i : I) :
    Leading m w j (s.x i) (s.z i) D E (a+s.y i*d) (b+s.y i*e)
      (a+(s.y i+s.z i)*d) (b+(s.y i+s.z i)*e) :=
  leading_of_front (f.add (t.scale _)) k q (f.add (t.scale _)) nD p.nw (p.identity i)

lemma two_shifts (s : Samples I K) : ∃ i j,s.z i≠s.z j := by
  have sz := s.size
  obtain ⟨i,_,_⟩ := apart s.x s.y s.ix s.iy 0 0 (by omega)
  obtain ⟨j,d⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  exact ⟨j,i,s.iz.ne d⟩

#print axioms affine_case
#print axioms Affine.identity
#print axioms Affine.minus
#print axioms Affine.translation
#print axioms Affine.compare
#print axioms two_shifts
end
end SigmaRankOne

/-! A pole at infinity would force a common translation detectable at two distinct scales. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {w j : K} {a b D E : K} {n m : ℕ}
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma Affine.no_growth (p : Affine s g h U r V w j)
    (k : n+m≤2) (f : Front g.A (n+m) a b) (na : a≠0)
    (q : Front g.B n D E) (nD : D≠0) (pos : 0< m) : False := by
  let e := (reflect (n+m) g.B).coeff 1
  have t : Front g.B (n+m) 0 e := by
    have d := q.deg
    have v := Front.base g.B (n+m) (by omega)
    rwa [coeff_eq_zero_of_natDegree_lt (show g.B.natDegree< n+m by omega)] at v
  obtain ⟨i,l,neq⟩ := two_shifts s
  have id : ∀ i,Leading m w j (s.x i) (s.z i) D E a (b+s.y i*e)
      a (b+(s.y i+s.z i)*e) := fun i => by
    simpa only [mul_zero,add_zero] using p.compare k f q nD t i
  have root : w^(m+2)=1 := mul_right_cancel₀ na ((id i).1.trans (one_mul a).symm)
  have one := ((pow_eq_one_iff_of_ne_zero (by omega : m+2 ≠0)).mp root).resolve_right
    (fun v => p.minus v.1)
  have d (i : I) : ((m:K)+2)*j*a=s.z i*(e+a) := by
    have u := (id i).2
    rw [one,one_pow] at u
    apply mul_right_cancel₀ nD
    linear_combination u
  have z := mul_left_cancel₀ (sub_ne_zero.mpr neq)
    (show (s.z i-s.z l)*(e+a)=(s.z i-s.z l)*0 by linear_combination d l-d i)
  have nz := mul_ne_zero (mul_ne_zero (show (m:K)+2≠0 by positivity) (p.translation one)) na
  exact nz (by rw [d i,z,mul_zero])

lemma Affine.proper (p : Affine s g h U r V w j) : g.A.natDegree≤ g.B.natDegree := by
  by_contra! bad
  let m := g.A.natDegree-g.B.natDegree
  have eq : g.A.natDegree=g.B.natDegree+m := by omega
  have mpos : 0< m := by omega
  let f := Front.base g.A g.A.natDegree le_rfl
  have k := g.da
  have n : g.A.coeff g.A.natDegree≠0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt bad)
  rw [eq] at f k n
  exact p.no_growth k f n (Front.base _ _ le_rfl) (leadingCoeff_ne_zero.mpr g.den) mpos

#print axioms Affine.no_growth
#print axioms Affine.proper
end
end SigmaRankOne

/-! The bounded-at-infinity case constrains the shifts to a line and a quadratic relation. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {w j : K} {a b D E : K} {n m : ℕ}
variable {x y z : K}

lemma normal_equations (nD : D≠0)
    (l : Leading 0 w j x z D E (a+y*D) (b+y*E) (a+(y+z)*D) (b+(y+z)*E)) :
    (w^2-1)*(a/D+y)=z ∧
    w*((b*D-a*E)/D^2+2*(j+x)*(a/D+y))=
      (b*D-a*E)/D^2+(2*x+z)*(a/D+y+z) := by
  obtain ⟨l,r⟩ := l
  norm_num at l r
  constructor
  · apply mul_right_cancel₀ nD
    linear_combination (norm:=(field_simp;ring)) l
  apply mul_right_cancel₀ (pow_ne_zero 2 nD)
  linear_combination (norm:=(field_simp;ring)) r

structure Constraints (s : Samples I K) (w j B u : K) : Prop where
  top : ∀ i,(w^2-1)*(B+s.y i)=s.z i
  second : ∀ i,w*(u+2*(j+s.x i)*(B+s.y i))=
    u+(2*s.x i+s.z i)*(B+s.y i+s.z i)

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma Affine.constraints (p : Affine s g h U r V w j) :
    ∃ B u : K,Constraints s w j B u := by
  let n := g.B.natDegree
  let D := g.B.coeff n
  let E := (reflect n g.B).coeff 1
  let a := g.A.coeff n
  let b := (reflect n g.A).coeff 1
  have nD : D≠0 := leadingCoeff_ne_zero.mpr g.den
  have q := Front.base g.B n le_rfl
  have t := Front.base g.A n p.proper
  have eq := fun i => normal_equations nD (p.compare (n:=n) (m:=0) g.db t q nD q i)
  exact ⟨a/D,(b*D-a*E)/D^2,fun i => (eq i).1,fun i => (eq i).2⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma Constraints.nonunit {B u : K} (p : Constraints s w j B u) : w^2-1≠0 := by
  obtain ⟨i,_,_⟩ := two_shifts s
  intro z
  exact s.nz i (by rw [←p.top,z,zero_mul])

structure Fit (s : Samples I K) (w j A B C R T : K) : Prop where
  center : (1-w)*R=j
  slope : 2*A=w*(2*A+1)
  scale : w^2*C=C+1
  y : ∀ i,B+s.y i=C*s.z i
  x : ∀ i,(s.x i+R)*s.z i=A*(s.z i)^2+T

lemma Constraints.fit {B u : K} (p : Constraints s w j B u) (nw : w≠0) :
    ∃ A C R T : K,Fit s w j A B C R T := by
  let C := 1/(w^2-1)
  have one : 1-w≠0 := sub_ne_zero.mpr fun e => p.nonunit (by rw [←e,one_pow,sub_self])
  have sc : w^2*C=C+1 := by
    have H : (w^2-1)*C=1 := mul_one_div_cancel p.nonunit
    linear_combination H
  have nc : C≠0 := one_div_ne_zero p.nonunit
  have y (i : I) : B+s.y i=C*s.z i := by
    rw [←p.top]
    dsimp only [C]
    rw [←mul_assoc,one_div_mul_cancel p.nonunit,one_mul]
  refine ⟨w/(2*(1-w)),C,j/(1-w),u/(2*w*C),?_,?_,sc,y,?_⟩
  · exact mul_div_cancel₀ _ one
  · field_simp
    ring
  intro i
  have l := p.second i
  rw [y i,←add_one_mul,←sc] at l
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero nw) nc) one)
  linear_combination (norm:=(field_simp;ring)) l

#print axioms normal_equations
#print axioms Affine.constraints
#print axioms Constraints.fit
end
end SigmaRankOne

/-! A degree-five interpolation with an optional common scaling factor. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I] {s : Samples I K}

def Test (q r U V c z f : L) : Prop :=
  r^2*(V+c*z)=(q^2+z*f*q+(z*f)^2)*(U+(c+1)*z)-z^3*f^2

lemma test_zero {P Q W : L[X]} {U V c : L} (z : I → L) (inj : Function.Injective z)
    (sz : 5< Fintype.card I) (p : P.natDegree≤2) (q : Q.natDegree≤2) (w : W.natDegree≤1)
    (test : ∀ i,Test (eval (z i) P) (eval (z i) Q) U V c (z i) (eval (z i) W)) :
    Test (eval 0 P) (eval 0 Q) U V c 0 (eval 0 W) := by
  have a : (X*W).natDegree≤2 := natDegree_mul_le.trans (Nat.add_le_add (by simp) w)
  have b : (P^2+X*W*P+(X*W)^2).natDegree≤4 := by
    refine low_degree (low_degree ?_ (natDegree_mul_le.trans (Nat.add_le_add a p))) ?_ <;>
      rw [natDegree_pow] <;> omega
  have d (x y : L) : (C x+C y*X).natDegree≤1 :=
    low_degree (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have l : Q^2*(C V+C c*X)=
      (P^2+X*W*P+(X*W)^2)*(C U+C (c+1)*X)-X^3*W^2 := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ inj
    · intro i
      simpa only [Test,eval_add,eval_X,eval_C,eval_mul,eval_pow,eval_sub] using test i
    apply lt_of_le_of_lt _ sz
    apply max_le
    · exact natDegree_mul_le.trans (Nat.add_le_add
        (show (Q^2).natDegree≤4 by rw [natDegree_pow];omega) (d _ _))
    refine (natDegree_sub_le _ _).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add b (d _ _))) (natDegree_mul_le.trans ?_))
    rw [natDegree_pow,natDegree_pow,natDegree_X]
    omega
  have u := congrArg (eval 0) l
  simpa only [Test,eval_add,eval_X,eval_C,eval_mul,eval_pow,eval_sub] using u

lemma test_scale {q r U V c z : L} (l : Test q r U V c z 1) :
    Test (q*z) (r*z) U V c z z := by
  unfold Test at l ⊢
  linear_combination z^2*l

lemma test_vanish {q r U V c f : L} (h : Test q r U V c 0 f) :
    r^2*V=q^2*U := by simpa [Test] using h

#print axioms test_zero
#print axioms test_scale
#print axioms test_vanish
end
end SigmaRankOne

/-! Interpolate the scaled identities at zero, then cancel the eliminated constant and interpolate again. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {L I : Type} [Field L] [Fintype I] {q r z : I → L}
variable {W A T H U V C' : L}

structure Family (z q r : I → L) (W A T H U V C' : L) : Prop where
  big : 5< Fintype.card I
  inj : Function.Injective z
  nz : ∀ i,z i≠0
  base : H≠0
  next : U≠V
  slope : 2*A=W*(2*A+1)
  scale : W^2*C'=C'+1
  left : ∀ i,q i*z i=(H+A*z i)*z i+T
  right : ∀ i,r i*z i=(W*H+A*z i)*z i+T
  row : ∀ i,Test (q i) (r i) U V C' (z i) 1

def arc (a b t : L) (F : L[X]) := (C a+C b*X)*F+C t

lemma arc_bound (a b t : L) (F : L[X]) (f : F.natDegree≤1) :
    (arc a b t F).natDegree≤2 := by
  unfold arc
  rw [natDegree_add_C]
  exact natDegree_mul_le.trans (Nat.add_le_add
    (low_degree (by simp) ((natDegree_C_mul_le _ _).trans (by simp))) f)

lemma Family.at_zero (m : Family z q r W A T H U V C')
    (F : L[X]) (f : F.natDegree≤1)
    (e : ∀ i,Test ((H+A*z i)*eval (z i) F+T) ((W*H+A*z i)*eval (z i) F+T)
      U V C' (z i) (eval (z i) F)) :
    (W*H*eval 0 F+T)^2*V=(H*eval 0 F+T)^2*U := by
  have v := test_zero (U:=U) (V:=V) (c:=C') z m.inj m.big (arc_bound H A T F f)
    (arc_bound (W*H) A T F f) f (by simpa only [arc,eval_add,eval_mul,eval_C,eval_X] using e)
  simpa [arc] using test_vanish v

lemma Family.eliminate (m : Family z q r W A T H U V C') : T=0 := by
  have e := m.at_zero X (by simp) (by
    intro i
    rw [eval_X,←m.left,←m.right]
    exact test_scale (m.row i))
  simp only [eval_X,mul_zero,zero_add] at e
  by_contra ne
  exact m.next (mul_left_cancel₀ (pow_ne_zero 2 ne) e.symm)

lemma Family.line (m : Family z q r W A T H U V C') (i : I) :
    q i=H+A*z i ∧ r i=W*H+A*z i := by
  have a := m.left i
  have b := m.right i
  rw [m.eliminate,add_zero] at a b
  exact ⟨mul_right_cancel₀ (m.nz i) a,mul_right_cancel₀ (m.nz i) b⟩

lemma Family.ratio (m : Family z q r W A T H U V C') : W^2*V=U := by
  have e := m.at_zero 1 (by simp) (by
    intro i
    rw [eval_one,mul_one,mul_one,m.eliminate,add_zero,add_zero,
      ←(m.line i).1,←(m.line i).2]
    exact m.row i)
  rw [eval_one,mul_one,mul_one,m.eliminate,add_zero,add_zero] at e
  apply mul_left_cancel₀ (pow_ne_zero 2 m.base)
  linear_combination e

#print axioms Family.at_zero
#print axioms Family.eliminate
#print axioms Family.line
#print axioms Family.ratio
end
end SigmaRankOne

/-! The translated linear family cannot satisfy even a single step at the two prescribed scales after interpolation. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {L I : Type} [Field L] [Fintype I] {q r z : I → L}
variable {W A T H U V C' : L}

lemma Family.final_equation (m : Family z q r W A T H U V C') (i : I) :
    3*(U+(C'+1)*z i)=4*z i := by
  have l : 2*r i=W*(2*q i+z i) := by
    rw [(m.line i).1,(m.line i).2]
    linear_combination z i*m.slope
  have v : W^2*(V+C'*z i)=U+(C'+1)*z i := by
    linear_combination m.ratio+z i*m.scale
  have row := m.row i
  unfold Test at row
  apply mul_left_cancel₀ (pow_ne_zero 2 (m.nz i))
  linear_combination -4*row+(2*r i+W*(2*q i+z i))*(V+C'*z i)*l+(2*q i+z i)^2*v

lemma Family.impossible [CharZero L] (m : Family z q r W A T H U V C') : False := by
  have sz := m.big
  obtain ⟨i,_,_⟩ := apart z z m.inj m.inj 0 0 (by omega)
  obtain ⟨j,d⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  have diff := sub_ne_zero.mpr (m.inj.ne d)
  have u : U=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (3:L)≠0 by norm_num) diff)
    linear_combination z j*m.final_equation i-z i*m.final_equation j
  have nw : W≠0 := by
    intro e
    have sc := m.scale
    rw [e,zero_pow (by decide),zero_mul] at sc
    have v := m.final_equation i
    rw [←sc,u,zero_mul,zero_add,mul_zero] at v
    exact mul_ne_zero (show (4:L)≠0 by norm_num) (m.nz i) v.symm
  have v := (mul_eq_zero.mp (m.ratio.trans u)).resolve_left (pow_ne_zero 2 nw)
  exact m.next (u.trans v.symm)

#print axioms Family.final_equation
#print axioms Family.impossible
end
end SigmaRankOne

/-! No paired transitions on any rational graph of numerator and denominator degree at most two. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {w j A B C' R T : K}

lemma Affine.family (p : Affine s g h U r V w j) (f : Fit s w j A B C' R T) :
    Family (algebraMap K L ∘ s.z)
      (fun i => h+algebraMap K L (s.x i)) (fun i => r+algebraMap K L (s.x i))
      (algebraMap K L w) (algebraMap K L A) (algebraMap K L T) (h-algebraMap K L R)
      (U-algebraMap K L B) (V-algebraMap K L B) (algebraMap K L C') := by
  let e := algebraMap K L
  have fx (i : I) := congrArg e (f.x i)
  have fy (i : I) := congrArg e (f.y i)
  have center := congrArg e f.center
  have slope := congrArg e f.slope
  have scale := congrArg e f.scale
  simp only [map_add,map_mul,map_sub,map_pow,map_one,map_ofNat] at center slope scale fx fy
  refine ⟨s.size,e.injective.comp s.iz,fun i => (_root_.map_ne_zero e).mpr (s.nz i),
    sub_ne_zero.mpr (no_constant p.th _),fun z => p.next (sub_left_inj.mp z),
    slope,scale,?_,?_,?_⟩
  · intro i
    dsimp only [Function.comp_apply]
    dsimp only [e] at fx
    linear_combination fx i
  · intro i
    dsimp only [Function.comp_apply]
    rw [p.step_eq]
    dsimp only [e] at fx center
    linear_combination fx i-algebraMap K L (s.z i)*center
  intro i
  unfold Test
  dsimp only [Function.comp_apply]
  dsimp only [e] at fy
  rw [←fy,add_one_mul,←fy,mul_one,one_pow,mul_one]
  have l := p.law i
  unfold value input at l
  linear_combination l

variable [LinearOrder K] [IsStrictOrderedRing K] [CharZero L]

theorem no_link (l : Link s h U r V) (th : Transcendental K h)
    (tr : Transcendental K r) (v : g.atPoint r V) (u : g.atPoint h U) : False := by
  obtain ⟨w,j,p⟩ := affine_case l th tr v u
  obtain ⟨B,b,c⟩ := p.constraints
  obtain ⟨A,C',R,T,f⟩ := c.fit p.nw
  exact (p.family f).impossible

#print axioms Affine.family
#print axioms no_link
end
end SigmaRankOne

/-! The exceptional dependence from rank_defect gives the same reduced rational function at every transcendental point. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {I : Type} [Fintype I]
open IntermediateField
variable {h U r V : L} {s : Samples I K} {g : Graph K}
variable {a b c d e : K}

def Dependent (a b c d e : K) (h U : L) :=
  let f := algebraMap K L
  f a*h+f b*U+f c*h^2+f d*h*U+f e*h^2*U=0

lemma reduced (P Q : K[X]) (dP : P.natDegree≤2) (dQ : Q.natDegree≤2) (nz : Q≠0) :
    ∃ g : Graph K,∀ t v : L,Transcendental K t → v*aeval t Q=aeval t P → g.atPoint t v := by
  let f := frac P Q
  have bd : height f≤2 := (height_le nz).trans (max_le dP dQ)
  let g : Graph K := ⟨f.num,f.denom,f.denom_ne_zero,f.isCoprime_num_denom,
    (le_max_left _ _).trans bd,(le_max_right _ _).trans bd⟩
  refine ⟨g,?_⟩
  intro t v th h
  have eq : ev th f=v := fraction_exists th nz h
  rw [ev_apply] at eq
  exact ((div_eq_iff (poly_nonzero th f.denom_ne_zero)).mp eq).symm

lemma common_graph (n : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0))
    (tr : Transcendental K r) (v : Dependent a b c d e r V) :
    ∃ g : Graph K,∀ t z : L,Transcendental K t → Dependent a b c d e t z → g.atPoint t z := by
  let P := quadratic (-c) (-a) 0
  let Q := quadratic e d b
  have rel (t z : L) (j : Dependent a b c d e t z) : z*aeval t Q=aeval t P := by
    unfold Dependent at j
    dsimp only at j
    simp only [P,Q,quadratic,map_add,map_mul,map_pow,aeval_C,aeval_X,map_neg,map_zero]
    linear_combination j
  have nz : Q≠0 := by
    intro nul
    have m := rel _ _ v
    rw [nul,map_zero,mul_zero] at m
    have zero : P=0 := transcendental_iff_injective.mp tr (m.symm.trans (map_zero _).symm)
    obtain ⟨nc,na,_⟩ := quad_zero zero
    obtain ⟨ne,nd,nb⟩ := quad_zero nul
    exact n ⟨neg_eq_zero.mp na,nb,neg_eq_zero.mp nc,nd,ne⟩
  obtain ⟨g,u⟩ := reduced (L:=L) P Q (degree_quad _ _ _) (degree_quad _ _ _) nz
  exact ⟨g,fun t z q j => u t z q (rel _ _ j)⟩

lemma obstruction [LinearOrder K] [IsStrictOrderedRing K] [CharZero L]
    (n : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0)) (l : Link s h U r V)
    (v : Dependent a b c d e r V) (u : Dependent a b c d e h U)
    (tr : Transcendental K r)
    (split : Transcendental K h ∨ ∃ t,algebraMap K L t=h) : False := by
  obtain ⟨g,p⟩ := common_graph n tr v
  rcases split with th|⟨t,f⟩
  · exact no_link l th tr (p _ _ tr v) (p _ _ th u)
  exact l.no_scalar tr (p _ _ tr v) _ f

#print axioms reduced
#print axioms common_graph
#print axioms obstruction
end
end SigmaRankOne

/-! Ultrapowers along an ultrafilter extending the tails of the natural numbers. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

open Filter
variable {K : Type} [Field K]

abbrev tailU := Ultrafilter.of (atTop : Filter ℕ)

abbrev Ult (K : Type) := Germ (tailU : Filter ℕ) K

def lift (f : ℕ → K) : Ult K := (f : Germ (tailU : Filter ℕ) K)

scoped instance algUlt : Algebra K (Ult K) :=
  ((Germ.coeRingHom (tailU : Filter ℕ)).comp (Pi.constRingHom ℕ K)).toAlgebra

lemma ult_scalar (x : K) : algebraMap K (Ult K) x=lift (fun _ => x) := rfl

omit [Field K] in
lemma lift_eq {f g : ℕ → K} : lift f=lift g ↔ ∀ᶠ i in (tailU : Filter ℕ),f i=g i :=
  Germ.coe_eq

omit [Field K] in
lemma lift_ne {f g : ℕ → K} (d : ∀ᶠ i in (tailU : Filter ℕ),f i≠g i) :
    lift f≠lift g := fun h => (Ultrafilter.eventually_not.mp d) (lift_eq.mp h)

lemma tails (n : ℕ) : ∀ᶠ m in (tailU : Filter ℕ),n≤ m :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

lemma lift_eval (f : ℕ → K) (P : K[X]) :
    aeval (lift f) P=lift (fun i => eval (f i) P) := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C,eval_C,ult_scalar]
  | add p q ih jh =>
    simp only [map_add,eval_add,ih,jh]
    rfl
  | monomial n a _ =>
    simp only [map_mul,aeval_C,map_pow,aeval_X,eval_mul,eval_C,eval_pow,eval_X,ult_scalar]
    rfl

lemma lift_split (f : ℕ → K) :
    Transcendental K (lift f) ∨ ∃ t,algebraMap K (Ult K) t=lift f := by
  by_cases sc : ∃ t,algebraMap K (Ult K) t=lift f
  · exact Or.inr sc
  left
  rintro ⟨P,nz,h⟩
  rw [lift_eval] at h
  have u : ∀ᶠ i in (tailU : Filter ℕ),eval (f i) P=0 :=
    lift_eq.mp (show lift (fun i => eval (f i) P)=lift (fun _ => 0) from h)
  have v : ∀ᶠ i in (tailU : Filter ℕ),∀ c∈P.roots.toFinset,c≠f i := by
    apply (eventually_all_finset _).mpr
    intro c _
    exact Ultrafilter.eventually_not.mpr
      (fun e => sc ⟨c,(ult_scalar c).trans (lift_eq.mpr e)⟩)
  obtain ⟨i,r,j⟩ := (u.and v).exists
  exact j _ (Multiset.mem_toFinset.mpr ((mem_roots nz).mpr r)) rfl

lemma lift_trans {f : ℕ → K} (inj : Function.Injective f) : Transcendental K (lift f) := by
  apply (lift_split f).resolve_right
  rintro ⟨a,v⟩
  rw [ult_scalar,lift_eq] at v
  obtain ⟨i,u⟩ := v.exists
  obtain ⟨j,l,g⟩ := (v.and (tails (i+1))).exists
  have x := inj (u.symm.trans l)
  omega

#print axioms lift_ne
#print axioms lift_eval
#print axioms lift_split
#print axioms lift_trans
end
end SigmaRankOne

/-! Passing to a generic pair of adjacent records over the field of observation parameters. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

open Filter
variable {K : Type} [Field K]
variable {I : Type} [Fintype I] {s : Samples I K}
variable {a b c d e : K}
variable {h r U V : ℕ → K}

lemma lift_value (h U : ℕ → K) (x y : K) :
    value (lift h) (lift U) x y=lift (fun i => value (h i) (U i) x y) := by
  simp only [value,Algebra.algebraMap_self_apply,ult_scalar]
  rfl

lemma lift_input (h U : ℕ → K) (x y z : K) :
    input (lift h) (lift U) x y z=lift (fun i => input (h i) (U i) x y z) := by
  simp only [input,Algebra.algebraMap_self_apply,ult_scalar]
  rfl

lemma lift_link (m : ∀ i,Link s (h i) (U i) (r i) (V i)) :
    Link s (lift h) (lift U) (lift r) (lift V) := by
  refine ⟨?_,lift_ne (Eventually.of_forall fun i => (m i).step),
    lift_ne (Eventually.of_forall fun i => (m i).next),?_⟩
  · intro j
    rw [lift_value,lift_input,lift_eq]
    exact Eventually.of_forall fun i => (m i).law j
  intro j
  rw [lift_value,lift_input]
  exact lift_ne (Eventually.of_forall fun i => (m i).skip j)

lemma lift_dep (m : ∀ i,Dependent a b c d e (h i) (U i)) :
    Dependent a b c d e (lift h) (lift U) := by
  have z : lift (fun i => a*h i+b*U i+c*h i^2+d*h i*U i+e*h i^2*U i)=
      lift (fun _ => (0:K)) := by
    apply lift_eq.mpr
    exact Eventually.of_forall (fun i => by simpa [Dependent] using m i)
  simp only [Dependent,ult_scalar]
  exact z

variable [LinearOrder K] [IsStrictOrderedRing K]

lemma finite_values (n : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0))
    (l : ∀ i,Link s (h i) (U i) (r i) (V i))
    (u : ∀ i,Dependent a b c d e (h i) (U i))
    (v : ∀ i,Dependent a b c d e (r i) (V i)) :
    (Set.range r).Finite := by
  by_contra inf
  let F := Set.Infinite.natEmbedding (Set.range r) inf
  choose g eq using fun i => (F i).property
  have inj : Function.Injective (r ∘ g) :=
    fun _ _ j => F.injective (Subtype.ext ((eq _).symm.trans (j.trans (eq _))))
  exact obstruction n (lift_link (h:=h ∘ g) (U:=U ∘ g) (r:=r ∘ g) (V:=V ∘ g)
    (fun i => l (g i))) (lift_dep (fun i => v (g i))) (lift_dep (fun i => u (g i)))
      (lift_trans inj) (lift_split _)

theorem no_infinite (n : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0))
    (l : ∀ i,Link s (h i) (U i) (h (i+1)) (U (i+1)))
    (u : ∀ i,Dependent a b c d e (h i) (U i))
    (inj : Function.Injective fun i => (h (i+1),h (i+2),h (i+3))) : False := by
  have m : (Set.range fun i => h (i+1)).Finite :=
    finite_values (r:=fun i => h (i+1)) (V:=fun i => U (i+1)) n l u (fun i => u (i+1))
  let T := Set.range (fun i => h (i+1))
  let X : ℕ → T := fun i => ⟨h (i+1),i,rfl⟩
  let Y := fun i => (X i,X (i+1),X (i+2))
  have iy : Function.Injective Y := by
    intro i j eq
    exact inj (congrArg (fun z : T × T × T => (z.1.val,z.2.1.val,z.2.2.val)) eq)
  let : Finite T := m.to_subtype
  exact ((Set.infinite_range_iff iy).mpr inferInstance) (Set.toFinite _)

#print axioms lift_link
#print axioms lift_dep
#print axioms finite_values
#print axioms no_infinite
end
end SigmaRankOne

/-! An abstract finite obstruction for arbitrary ordered-field data. The first ultrapower records increasing lengths. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

open Filter
variable {K : Type} [Field K]
variable {I : Type} [Fintype I]

structure Pattern (I K : Type) [Fintype I] [Field K] (k : ℕ) where
  s : Samples I K
  a : K
  b : K
  c : K
  d : K
  e : K
  h : ℕ → K
  u : ℕ → K
  nz : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0)
  dep : ∀ i,i≤ k → Dependent a b c d e (h i) (u i)
  links : ∀ i,i+2≤ k → Link s (h i) (u i) (h (i+1)) (u (i+1))
  triples : ∀ i j,i+3≤ k → j+3≤ k →
    (h (i+1),h (i+2),h (i+3))=(h (j+1),h (j+2),h (j+3)) → i=j

variable (A : ∀ k,Pattern I K k)

omit [Field K] [Fintype I] in
lemma inj_ult {f : ℕ → I → K} (j : ∀ k,Function.Injective (f k)) :
    Function.Injective fun i => lift (fun k => f k i) := by
  intro a b h
  obtain ⟨k,e⟩ := (lift_eq.mp h).exists
  exact j k e

def data : Samples I (Ult K) where
  x i := lift (fun k => (A k).s.x i)
  y i := lift (fun k => (A k).s.y i)
  z i := lift (fun k => (A k).s.z i)
  ix := inj_ult (f:=fun k => (A k).s.x) (fun k => (A k).s.ix)
  iy := inj_ult (f:=fun k => (A k).s.y) (fun k => (A k).s.iy)
  iz := inj_ult (f:=fun k => (A k).s.z) (fun k => (A k).s.iz)
  nz i := lift_ne (g:=fun _ => (0:K)) (Eventually.of_forall fun k => (A k).s.nz i)
  size := (A 0).s.size

def col (i : ℕ) := lift (fun k => (A k).h i)
def aux (i : ℕ) := lift (fun k => (A k).u i)

lemma col_triples : Function.Injective fun i =>
    (col A (i+1),col A (i+2),col A (i+3)) := by
  intro i j e
  simp only [Prod.mk.injEq,col,lift_eq] at e
  obtain ⟨k,mi,mj,h,l,t⟩ :=
    ((tails (i+3)).and ((tails (j+3)).and (e.1.and (e.2.1.and e.2.2)))).exists
  exact (A k).triples _ _ mi mj (by rw [h,l,t])

lemma nonzero_ult :
    ¬(lift (fun k => (A k).a)=0 ∧ lift (fun k => (A k).b)=0 ∧
      lift (fun k => (A k).c)=0 ∧ lift (fun k => (A k).d)=0 ∧ lift (fun k => (A k).e)=0) := by
  have zero {f : ℕ → K} (h : lift f=0) : ∀ᶠ k in (tailU : Filter ℕ),f k=0 :=
    lift_eq.mp (show lift f=lift (fun _ => 0) from h)
  rintro ⟨a,b,c,d,e⟩
  obtain ⟨k,m⟩ := ((zero a).and ((zero b).and ((zero c).and ((zero d).and (zero e))))).exists
  exact (A k).nz m

#print axioms inj_ult
#print axioms col_triples
#print axioms nonzero_ult
end
end SigmaRankOne

/-! A uniform upper bound on the length of every such pattern, irrespective of its entries. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

open Filter
variable {K : Type} [Field K]
variable {I : Type} [Fintype I]
variable (A : ∀ k,Pattern I K k)

lemma col_dep (i : ℕ) :
    Dependent (lift (fun k => (A k).a)) (lift (fun k => (A k).b))
      (lift (fun k => (A k).c)) (lift (fun k => (A k).d)) (lift (fun k => (A k).e))
      (col A i) (aux A i) := by
  change lift (fun k => (A k).a*(A k).h i+(A k).b*(A k).u i+(A k).c*(A k).h i^2+
      (A k).d*(A k).h i*(A k).u i+(A k).e*(A k).h i^2*(A k).u i)=lift (fun _ => (0:K))
  exact lift_eq.mpr ((tails i).mono fun k v => (A k).dep i v)

lemma col_link (i : ℕ) :
    Link (data A) (col A i) (aux A i) (col A (i+1)) (aux A (i+1)) := by
  have l : ∀ᶠ k in (tailU : Filter ℕ),
      Link (A k).s ((A k).h i) ((A k).u i) ((A k).h (i+1)) ((A k).u (i+1)) :=
    (tails (i+2)).mono fun k p => (A k).links _ p
  refine ⟨?_,lift_ne (l.mono fun _ p => p.step),lift_ne (l.mono fun _ p => p.next),?_⟩
  · intro j
    change lift (fun k => value ((A k).h (i+1)) ((A k).u (i+1)) ((A k).s.x j) ((A k).s.y j))=
      lift (fun k => input ((A k).h i) ((A k).u i) ((A k).s.x j) ((A k).s.y j) ((A k).s.z j))
    exact lift_eq.mpr (l.mono fun _ p => p.law j)
  intro j
  change lift (fun k => value ((A k).h i) ((A k).u i) ((A k).s.x j) ((A k).s.y j))≠
    lift (fun k => input ((A k).h (i+1)) ((A k).u (i+1))
      ((A k).s.x j) ((A k).s.y j) ((A k).s.z j))
  exact lift_ne (l.mono fun _ p => p.skip j)

theorem uniform (I K : Type) [Fintype I] [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∃ k : ℕ,0< k ∧ IsEmpty (Pattern I K k) := by
  by_contra! all
  have B (k : ℕ) : Nonempty (Pattern I K k) := by
    let m : Pattern I K (k+1) := Classical.choice (all (k+1) (by omega))
    exact ⟨⟨m.s,m.a,m.b,m.c,m.d,m.e,m.h,m.u,m.nz,
      fun i h => m.dep i (by omega),fun i h => m.links i (by omega),
      fun i j h l => m.triples i j (by omega) (by omega)⟩⟩
  let T := fun k => Classical.choice (B k)
  exact no_infinite (nonzero_ult T) (col_link T) (col_dep T) (col_triples T)

#print axioms col_dep
#print axioms col_link
#print axioms uniform
end
end SigmaRankOne

/-! A chain segment determines an exact congruence for the initial cofactor. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {x y z a b c d e f n k i j : ℕ}

def tri (x : ℕ) := x^2+x+1

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*tri x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (tri x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (tri x) y).mpr d
  simp only [tri,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (tri x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

#print axioms disjoint
#print axioms recover
#print axioms recover_unique
end
end SigmaShape

/-! Functions acting by multiplication on a space containing one can distinguish at most its dimension in points. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}

def Acts (W : Submodule ℚ (E → ℚ)) (d : E → ℚ) := ∀ f∈W,d*f∈W

def Separates (W : Submodule ℚ (E → ℚ)) :=
  ∀ i j : E,i≠j → ∃ d,Acts W d ∧ d i≠d j

lemma isolated (one : (1 : E → ℚ)∈W) (s : Separates W)
    (i : E) (T : Finset E) : ∃ f∈W,f i=1 ∧ ∀ j∈T,j≠i → f j=0 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1,one,rfl,by simp⟩
  | @insert j T _ ih =>
    obtain ⟨f,m,h,v⟩ := ih
    by_cases e : i=j
    · refine ⟨f,m,h,?_⟩
      intro k l u
      exact v k ((mem_insert.mp l).resolve_left (fun h => u (h.trans e.symm))) u
    obtain ⟨d,t,ne⟩ := s i j e
    refine ⟨(d i-d j)⁻¹ • (d*f-d j • f),W.smul_mem _
      (W.sub_mem (t f m) (W.smul_mem _ m)),?_,?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,h,mul_one]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
    intro k l u
    rcases mem_insert.mp l with rfl|v'
    · simp
    · simp [v k v' u]

theorem separates_bound [Fintype E] (one : (1 : E → ℚ)∈W) (s : Separates W) :
    Fintype.card E≤ Module.finrank ℚ W := by
  choose f m h v using fun i => isolated one s i univ
  let u : E → W := fun i => ⟨f i,m i⟩
  have li : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c z i
    have w := congrArg (fun x : W => x.val i) z
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,u,Submodule.coe_zero,Pi.zero_apply] at w
    rw [sum_eq_single i] at w
    · simpa only [h,mul_one] using w
    · intro j _ e
      rw [v j i (mem_univ _) (Ne.symm e),mul_zero]
    · simp
  exact li.fintype_card_le_finrank

#print axioms isolated
#print axioms separates_bound
end
end SigmaPencil

/-! Restricting a polynomial identity to common solutions makes each certified coordinate act on the chosen space. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}

def Drops (W H : Submodule ℚ (E → ℚ)) (d : E → ℚ) :=
  ∀ f∈W,d*f∈W⊔H

abbrev pull (x : J → E) : (E → ℚ) →ₗ[ℚ] (J → ℚ) := LinearMap.funLeft ℚ ℚ x

lemma Drops.gives {x : J → E} (v : H.map (pull x) ≤ W.map (pull x))
    {d : E → ℚ} (g : Drops W H d) : Acts (W.map (pull x)) (pull x d) := by
  intro f m
  obtain ⟨t,e,rfl⟩ := Submodule.mem_map.mp m
  have w := Submodule.mem_map_of_mem (f:=pull x) (g t e)
  rw [Submodule.map_sup,sup_eq_left.mpr v] at w
  exact w

lemma bound_samples [Fintype J] [Module.Finite ℚ W]
    (one : (1 : E → ℚ)∈W) {x : J → E} (v : H.map (pull x) ≤ W.map (pull x))
    {a b : E → ℚ} (ha : Drops W H a) (hb : Drops W H b)
    (g : Function.Injective fun j => (a (x j),b (x j))) :
    Fintype.card J≤ Module.finrank ℚ W := by
  have u : (1 : J → ℚ)∈W.map (pull x) :=
    Submodule.mem_map_of_mem (f:=pull x) one
  refine (separates_bound u ?_).trans (Submodule.finrank_map_le _ _)
  intro i j h
  by_cases e : a (x i)=a (x j)
  · exact ⟨pull x b,hb.gives v,fun f => h (g (Prod.ext e f))⟩
  exact ⟨pull x a,ha.gives v,e⟩

lemma bound_range {A : Type} (P : E → Prop) (f : E → A)
    (g : ∀ (J : Type) [Fintype J] (x : J → E), (∀ j,P (x j)) →
        Function.Injective (fun j => f (x j)) → Fintype.card J≤ k) :
    ∃ S : Finset A,S.card≤ k ∧ ∀ x,P x → f x∈S := by
  let T := f '' {x | P x}
  have h (U : Finset A) (s : ↑U⊆T) : U.card≤ k := by
    have e (i : U) : ∃ x,P x ∧ f x=i.val := s i.property
    choose x p q using e
    have u := g U x p (by
      intro i j z
      exact Subtype.ext ((q i).symm.trans (z.trans (q j))))
    simpa using u
  have fin : T.Finite := by
    by_contra z
    obtain ⟨U,t,e⟩ := Set.Infinite.exists_subset_card_eq z (k+1)
    have := h U t
    omega
  refine ⟨fin.toFinset,h _ (by rw [fin.coe_toFinset]),fun x p => ?_⟩
  exact fin.mem_toFinset.mpr ⟨x,p,rfl⟩

lemma span_size {I : Type} [Fintype I] (c : I → E → ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range c))≤ Fintype.card I := by
  refine (finrank_span_le_card (Set.range c)).trans ?_
  rw [Set.toFinset_range]
  simpa using card_image_le (f:=c) (s:=univ)

#print axioms Drops.gives
#print axioms bound_samples
#print axioms bound_range
#print axioms span_size
end
end SigmaPencil

/-! The top degree part of each prime-chain transition becomes a quadratic function on solutions. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ}

def lead (Q A : ℕ → E → ℚ) (i : ℕ) :=
  A (i+1)*Q (i+1)^2-A i*Q i^2

def gain (Q A : ℕ → E → ℚ) (i : ℕ) := (Q i+1)*(Q i+A i)

def cubics (Q A : ℕ → E → ℚ) (k : ℕ) :=
  Submodule.span ℚ (Set.range (fun i : Fin k => lead Q A i))

def Sol (Q A : ℕ → E → ℚ) (k : ℕ) (x : E) := ∀ i< k,
  A (i+1) x*Q (i+1) x^2+1=(A i x+1)*(Q i x^2+Q i x+1)

lemma Sol.gain_eq {x : E} (s : Sol Q A k x) {i : ℕ} (hi : i< k) :
    lead Q A i x=gain Q A i x := by
  simp only [lead,gain,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.one_apply]
  linarith only [s i hi]

lemma fold_cubics {x : J → E} (g : ∀ i< k,gain Q A i∈W)
    (s : ∀ j,Sol Q A k (x j)) : (cubics Q A k).map (pull x)≤ W.map (pull x) := by
  rw [cubics,Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  have l : pull x (lead Q A i)=pull x (gain Q A i) := by
    funext j
    exact (s j).gain_eq i.isLt
  rw [l]
  exact Submodule.mem_map_of_mem (g i.val i.isLt)

theorem finite_answers [Module.Finite ℚ W] (one : (1 : E → ℚ)∈W)
    (g : ∀ i< k,gain Q A i∈W)
    {a b : E → ℚ} (ha : Drops W (cubics Q A k) a) (hb : Drops W (cubics Q A k) b) :
    ∃ S : Finset (ℚ × ℚ),S.card≤ Module.finrank ℚ W ∧
      ∀ x,Sol Q A k x → (a x,b x)∈S := by
  refine bound_range (Sol Q A k) (fun x => (a x,b x)) ?_
  intro J _ x s v
  exact bound_samples one (fold_cubics g s) ha hb v

lemma drops_span {I : Type} (p : I → E → ℚ) {d : E → ℚ}
    (h : ∀ i,d*p i∈Submodule.span ℚ (Set.range p)⊔H) :
    Drops (Submodule.span ℚ (Set.range p)) H d := by
  let L := LinearMap.mulLeft ℚ d
  have e : Submodule.span ℚ (Set.range p) ≤
      (Submodule.span ℚ (Set.range p)⊔H).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  intro f m
  exact e m

lemma drops_zero : Drops W H 0 := by
  intro f _
  rw [zero_mul]
  exact Submodule.zero_mem _

#print axioms Sol.gain_eq
#print axioms fold_cubics
#print axioms finite_answers
#print axioms drops_span
end
end SigmaPencil

/-! Certifying a product of linear coordinates by a span of cubic functions. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {B C : Type} {D : B → E → ℚ} {L : C → E → ℚ}

def extra (D : B → E → ℚ) : Option B → E → ℚ
  | none => 1
  | some i => D i

def tensor (D : B → E → ℚ) (L : C → E → ℚ) (p : Option B × Option C) :=
  extra D p.1*extra L p.2

def quad (D : B → E → ℚ) (L : C → E → ℚ) :=
  Submodule.span ℚ (Set.range (tensor D L))

lemma quad_mem (i : Option B) (j : Option C) :
    extra D i*extra L j∈quad D L :=
  Submodule.subset_span ⟨(i,j),rfl⟩

lemma quad_one : (1 : E → ℚ)∈quad D L := by
  simpa only [extra,one_mul] using quad_mem (D:=D) (L:=L) none none

lemma quad_left (i : B) : D i∈quad D L := by
  simpa only [extra,mul_one] using quad_mem (D:=D) (L:=L) (some i) none

lemma quad_right (i : C) : L i∈quad D L := by
  simpa only [extra,one_mul] using quad_mem (D:=D) (L:=L) none (some i)

lemma quad_both (i : B) (j : C) : D i*L j∈quad D L :=
  quad_mem (some i) (some j)

lemma quad_gain {p a : E → ℚ} (h : ∃ i,D i=p) (g : ∃ j,L j=p) (z : ∃ j,L j=a) :
    (p+1)*(p+a)∈quad D L := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,t⟩ := g
  obtain ⟨l,rfl⟩ := z
  rw [add_mul,mul_add,one_mul]
  have u := quad_both (D:=D) (L:=L) i j
  rw [t] at u
  exact (quad D L).add_mem ((quad D L).add_mem u (quad_both i l))
    ((quad D L).add_mem (quad_left i) (quad_right l))

lemma quad_drop {d : E → ℚ} (h : ∃ i,D i=d) (g : ∃ j,L j=d)
    (c : ∀ i j,d*D i*L j∈H) : Drops (quad D L) H d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,t⟩ := g
  apply drops_span
  rintro ⟨_|u,_|v⟩
  · simp only [tensor,extra,mul_one]
    exact Submodule.mem_sup_left (quad_left i)
  · simp only [tensor,extra,one_mul]
    exact Submodule.mem_sup_left (quad_both i v)
  · simp only [tensor,extra,mul_one]
    have m := quad_both (D:=D) (L:=L) u j
    rw [t,mul_comm] at m
    exact Submodule.mem_sup_left m
  · simp only [tensor,extra,←mul_assoc]
    exact Submodule.mem_sup_right (c u v)

lemma quad_bound [Fintype B] [Fintype C] :
    Module.finrank ℚ (quad D L)≤(Fintype.card B+1)*(Fintype.card C+1) := by
  have t := span_size (tensor D L)
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_option] at t
  exact t

#print axioms quad_gain
#print axioms quad_drop
#print axioms quad_bound
end
end SigmaPencil

/-! A test involving only the linear coordinates and homogeneous cubic identities. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {B C : Type} {D : B → E → ℚ} {L : C → E → ℚ}
variable {Q A : ℕ → E → ℚ}

def Test (D : B → E → ℚ) (L : C → E → ℚ)
    (Q A : ℕ → E → ℚ) (k : ℕ) (d : E → ℚ) : Prop :=
  (∃ i,D i=d) ∧ (∃ j,L j=d) ∧ ∀ i j,d*D i*L j∈cubics Q A k

def Includes (D : B → E → ℚ) (L : C → E → ℚ)
    (Q A : ℕ → E → ℚ) (k : ℕ) : Prop :=
  ∀ i< k,(∃ j,D j=Q i) ∧ (∃ j,L j=Q i) ∧ (∃ j,L j=A i)

theorem screen [Fintype B] [Fintype C] (w : Includes D L Q A k)
    {a b : E → ℚ} (s : Test D L Q A k a) (t : Test D L Q A k b) :
    ∃ S : Finset (ℚ × ℚ),S.card≤(Fintype.card B+1)*(Fintype.card C+1) ∧
      ∀ x,Sol Q A k x → (a x,b x)∈S := by
  let _ : Module.Finite ℚ (quad D L) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (tensor D L))
  have g (i : ℕ) (p : i< k) : gain Q A i ∈ quad D L := by
    obtain ⟨e,f,z⟩ := w i p
    exact quad_gain e f z
  obtain ⟨S,h,u⟩ := finite_answers quad_one g (quad_drop s.1 s.2.1 s.2.2)
    (quad_drop t.1 t.2.1 t.2.2)
  exact ⟨S,h.trans quad_bound,u⟩

abbrev Plane (k : ℕ) := Submodule ℚ (Fin k × Bool → ℚ)

def diff (k : ℕ) (q a : ℕ → ℚ) : Fin k × Bool → ℚ := fun j =>
  if j.2 then a (j.1.val+1)-a j.1 else q (j.1.val+1)-q j.1

abbrev Input (V : Plane k) :=
  {x : (ℕ → ℚ) × (ℕ → ℚ) // diff k x.1 x.2∈V}

def base (V : Plane k) (i : ℕ) (x : Input V) := x.val.1 i
def cofactor (V : Plane k) (i : ℕ) (x : Input V) := x.val.2 i
def gap (V : Plane k) (i : Fin k × Bool) (x : Input V) := diff k x.val.1 x.val.2 i

abbrev First (k : ℕ) := Fin k ⊕ (Fin k × Bool)
abbrev Second (k : ℕ) := Fin k ⊕ First k

def first (V : Plane k) : First k → Input V → ℚ
  | .inl i => base V i
  | .inr j => gap V j

def second (V : Plane k) : Second k → Input V → ℚ
  | .inl i => cofactor V i
  | .inr j => first V j

lemma covers (V : Plane k) : Includes (first V) (second V) (base V) (cofactor V) k := by
  intro i hi
  exact ⟨⟨.inl ⟨i,hi⟩,rfl⟩,⟨.inr (.inl ⟨i,hi⟩),rfl⟩,⟨.inl ⟨i,hi⟩,rfl⟩⟩

#print axioms screen
#print axioms covers
end
end SigmaPencil

/-! A constant-size set of signed gap pairs for every dimension satisfying the cubic test. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {V : Plane k} {p : Fin k}

def Pass (V : Plane k) (p : Fin k) :=
  ∀ (b : Bool) (i : First k) (j : Second k),
    gap V (p,b)*first V i*second V j ∈ cubics (base V) (cofactor V) k

lemma Pass.test (h : Pass V p) (b : Bool) :
    Test (first V) (second V) (base V) (cofactor V) k (gap V (p,b)) :=
  ⟨⟨.inr (p,b),rfl⟩,⟨.inr (.inr (p,b)),rfl⟩,h b⟩

def budget (k : ℕ) := (3*k+1)*(4*k+1)

theorem Pass.rational (h : Pass V p) :
    ∃ S : Finset (ℚ × ℚ),S.card≤ budget k ∧
      ∀ q a : ℕ → ℚ,
        (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
        diff k q a∈V → (q (p.val+1)-q p.val,a (p.val+1)-a p.val)∈S := by
  obtain ⟨S,z,w⟩ := screen (covers V) (h.test false) (h.test true)
  refine ⟨S,?_,?_⟩
  · apply z.trans
    simp only [First,Second,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin,budget]
    exact le_of_eq (by ring)
  intro q a t m
  exact w ⟨(q,a),m⟩ t

def delta (k : ℕ) (q a : ℕ → ℕ) : Fin k × Bool → ℚ := fun j =>
  ((if j.2 then (a (j.1.val+1):ℤ)-a j.1 else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)

def step (q a : ℕ → ℕ) (i : ℕ) := ((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)

lemma diff_delta (k : ℕ) (q a : ℕ → ℕ) :
    diff k (fun i => (q i:ℚ)) (fun i => (a i:ℚ))=delta k q a := by
  funext i
  rcases i with ⟨i,_|_⟩ <;> simp [diff,delta]

theorem Pass.integer (h : Pass V p) :
    ∃ S : Finset (ℤ × ℤ),S.card≤ budget k ∧
      ∀ q a : ℕ → ℕ,
        (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
        delta k q a∈V → step q a p.val∈S := by
  obtain ⟨S,z,w⟩ := h.rational
  let f : ℚ × ℚ → ℤ × ℤ := fun x => (⌊x.1⌋,⌊x.2⌋)
  refine ⟨S.image f,card_image_le.trans z,?_⟩
  intro q a t m
  rw [←diff_delta] at m
  have u := w _ _ (fun i hi => by exact_mod_cast t i hi) m
  refine mem_image.mpr ⟨_,u,?_⟩
  simp only [f,step,←Int.cast_natCast (R:=ℚ),←Int.cast_sub,Int.floor_intCast]

theorem Pass.hit (h : Pass V p) {d : ℕ} (dp : 0< d) (hn : budget k^(d+1)≤ n) :
    ∃ S : Finset (ℤ × ℤ),S.card^(d+1)≤ n^d ∧
      ∀ q a : ℕ → ℕ,
      (∀ i< k+1,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      delta k q a∈V → ∃ i< k, step q a i∈S := by
  obtain ⟨S,t,g⟩ := h.integer
  exact ⟨S,(Nat.pow_le_pow_left t _).trans (hn.trans (Nat.le_self_pow dp.ne' _)),
    fun q a u m => ⟨p,p.isLt,g q a (fun i h' => u i (by omega)) m⟩⟩

#print axioms Pass.rational
#print axioms Pass.integer
#print axioms Pass.hit
end
end SigmaPencil

/-! One-dimensional signed difference vectors are governed by five functions of the cumulative changes. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

def Full (k : ℕ) (u v : ℕ → ℚ) :=
  ∀ a b c d e : ℚ,
  (∀ i≤ k,a*u i+b*v i+c*u i^2+d*u i*v i+e*u i^2*v i=0) →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0

structure Param (k : ℕ) (Q A : ℕ → E → ℚ) (u v : ℕ → ℚ) (t : E → ℚ) : Prop where
  q : ∀ i≤ k,Q i=Q 0+u i • t
  a : ∀ i≤ k,A i=A 0+v i • t

lemma telescope {i : ℕ} (hi : i≤ k) :
    A i*Q i^2-A 0*Q 0^2 ∈ cubics Q A k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : lead Q A i∈cubics Q A k :=
      Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    have r := (cubics Q A k).add_mem h (ih (by omega))
    rwa [lead,sub_add_sub_cancel] at r

lemma Param.expand (w : Param k Q A u v t) {i : ℕ} (hi : i≤ k) :
    A i*Q i^2-A 0*Q 0^2 =
      (2*u i) • (A 0*Q 0*t)+v i • (Q 0^2*t)+u i^2 • (A 0*t^2)+
        (2*u i*v i) • (Q 0*t^2)+(u i^2*v i) • t^3 := by
  rw [w.q i hi,w.a i hi]
  funext x
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,Pi.pow_apply]
  ring

lemma Param.kill (w : Param k Q A u v t) (p : Full k u v)
    (f : (E → ℚ) →ₗ[ℚ] ℚ) (z : cubics Q A k≤ f.ker) :
    f (A 0*Q 0*t)=0 ∧ f (Q 0^2*t)=0 ∧ f (A 0*t^2)=0 ∧
      f (Q 0*t^2)=0 ∧ f (t^3)=0 := by
  have h := p (2*f (A 0*Q 0*t)) (f (Q 0^2*t)) (f (A 0*t^2))
    (2*f (Q 0*t^2)) (f (t^3)) (by
      intro i hi
      have h := LinearMap.mem_ker.mp (z (telescope hi))
      rw [w.expand hi] at h
      simp only [map_add,map_smul,smul_eq_mul] at h
      linarith only [h])
  simpa using h

lemma Param.spans (w : Param k Q A u v t) (p : Full k u v) :
    A 0*Q 0*t∈cubics Q A k ∧ Q 0^2*t∈cubics Q A k ∧
    A 0*t^2∈cubics Q A k ∧ Q 0*t^2∈cubics Q A k ∧ t^3∈cubics Q A k := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals
    by_contra h
    obtain ⟨f,n,z⟩ := Submodule.exists_le_ker_of_notMem h
    have m := w.kill p f z
    tauto

#print axioms telescope
#print axioms Param.expand
#print axioms Param.kill
#print axioms Param.spans
end
end SigmaPencil

/-! A nine-element list for the scalar parameter of a line with independent time profiles. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

def terms (x y t : E → ℚ) : Fin 9 → E → ℚ :=
  ![1,t,x,y,t^2,x*t,y*t,x^2,y*x]

def small (x y t : E → ℚ) := Submodule.span ℚ (Set.range (terms x y t))

lemma inside (x y t : E → ℚ) (i : Fin 9) : terms x y t i ∈ small x y t :=
  Submodule.subset_span (Set.mem_range_self _)

lemma Param.reduce (w : Param k Q A u v t) (p : Full k u v) :
    Drops (small (Q 0) (A 0) t) (cubics Q A k) t := by
  obtain ⟨m,n,s,r,h⟩ := w.spans p
  apply drops_span
  have j := inside (Q 0) (A 0) t
  intro i
  fin_cases i
  · change t*1∈_
    rw [mul_one]
    exact Submodule.mem_sup_left (j 1)
  · change t*t∈_
    rw [←sq]
    exact Submodule.mem_sup_left (j 4)
  · change t*Q 0∈_
    rw [mul_comm]
    exact Submodule.mem_sup_left (j 5)
  · change t*A 0∈_
    rw [mul_comm]
    exact Submodule.mem_sup_left (j 6)
  · change t*t^2∈_
    rw [mul_comm,←pow_succ]
    exact Submodule.mem_sup_right h
  · change t*(Q 0*t)∈_
    rw [mul_left_comm,←sq]
    exact Submodule.mem_sup_right r
  · change t*(A 0*t)∈_
    rw [mul_left_comm,←sq]
    exact Submodule.mem_sup_right s
  · change t*Q 0^2∈_
    rw [mul_comm]
    exact Submodule.mem_sup_right n
  · change t*(A 0*Q 0)∈_
    rw [mul_comm]
    exact Submodule.mem_sup_right m

lemma Param.gains (w : Param k Q A u v t) (i : ℕ) (p : i< k) :
    gain Q A i∈small (Q 0) (A 0) t := by
  let x := Q 0
  let y := A 0
  let W := small x y t
  have e : gain Q A i=x^2+y*x+(2*u i+v i) • (x*t)+u i • (y*t)+
      (u i*(u i+v i)) • t^2+x+y+(u i+v i) • t := by
    rw [gain,w.q i p.le,w.a i p.le]
    funext j
    simp only [x,y,Pi.mul_apply,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul]
    ring
  rw [e]
  have m := inside x y t
  exact W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem (W.add_mem
    (m 7) (m 8)) (W.smul_mem _ (m 5))) (W.smul_mem _ (m 6))) (W.smul_mem _ (m 4)))
    (m 2)) (m 3)) (W.smul_mem _ (m 1))

theorem Param.nine (w : Param k Q A u v t) (p : Full k u v) :
    ∃ S : Finset ℚ, S.card≤9 ∧ ∀ x,Sol Q A k x → t x∈S := by
  let _ : Module.Finite ℚ (small (Q 0) (A 0) t) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range (terms (Q 0) (A 0) t))
  have one : (1 : E → ℚ)∈small (Q 0) (A 0) t := inside (Q 0) (A 0) t 0
  obtain ⟨S,d,v⟩ := finite_answers one w.gains (w.reduce p) (w.reduce p)
  have b := span_size (terms (Q 0) (A 0) t)
  rw [Fintype.card_fin] at b
  exact ⟨S.image Prod.fst,card_image_le.trans (d.trans b),
    fun x h => mem_image.mpr ⟨_,v x h,rfl⟩⟩

#print axioms Param.reduce
#print axioms Param.gains
#print axioms Param.nine
end
end SigmaPencil

/-! Application to a fixed line of gap vectors with no constraints on the two initial values. -/

namespace SigmaPencil
noncomputable section
open Finset
open scoped Classical

variable {J E : Type} {W H : Submodule ℚ (E → ℚ)} {k n r : ℕ}
variable {Q A : ℕ → E → ℚ} {u v : ℕ → ℚ} {t : E → ℚ}

abbrev Point := ℚ × ℚ × ℚ

def left (u : ℕ → ℚ) (i : ℕ) (x : Point) := x.2.1 + u i*x.1
def right (v : ℕ → ℚ) (i : ℕ) (x : Point) := x.2.2 + v i*x.1

def Fits (k : ℕ) (u v : ℕ → ℚ) (w : ℚ) :=
  ∃ q a : ℕ → ℚ, (∀ i≤ k,q i=q 0+u i*w ∧ a i=a 0+v i*w) ∧
    (∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

theorem nine (h : Full k u v) (zu : u 0=0) (zv : v 0=0) :
    ∃ S : Finset ℚ,S.card≤9 ∧ ∀ w,Fits k u v w → w∈S := by
  have m : Param k (left u) (right v) u v Prod.fst := by
    constructor
    · intro i _
      funext x
      simp [left,zu]
    · intro i _
      funext x
      simp [right,zv]
  obtain ⟨S,p,r⟩ := m.nine h
  refine ⟨S,p,?_⟩
  rintro w ⟨q,a,f,g⟩
  refine r (w,q 0,a 0) ?_
  intro i z
  change (a 0+v (i+1)*w)*(q 0+u (i+1)*w)^2+1=
    (a 0+v i*w+1)*((q 0+u i*w)^2+(q 0+u i*w)+1)
  rw [←(f (i+1) z).1,←(f (i+1) z).2,←(f i z.le).1,←(f i z.le).2]
  exact g i z

lemma rank_defect {J : Type} [Fintype J] (m : 9< Fintype.card J)
    (w : J → ℚ) (d : Function.Injective w) (zu : u 0=0) (zv : v 0=0)
    (h : ∀ j,Fits k u v (w j)) :
    ∃ a b c d e : ℚ, (∀ i≤ k,a*u i+b*v i+c*u i^2+d*u i*v i+e*u i^2*v i=0) ∧
      ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0) := by
  have t : ¬Full k u v := by
    intro z
    obtain ⟨S,p,g⟩ := nine z zu zv
    have l : univ.image w⊆S := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact g _ (h j)
    have sz := (card_le_card l).trans p
    rw [card_image_of_injective _ d,card_univ] at sz
    exact m.not_ge sz
  unfold Full at t
  simp only [not_forall] at t
  obtain ⟨a,b,c,p,e,j,l⟩ := t
  exact ⟨a,b,c,p,e,j,l⟩

#print axioms nine
#print axioms rank_defect
end
end SigmaPencil

/-! Consecutive prime bases and consecutive prime cofactors are distinct in the quintic box. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j a b x y d h : ℕ}

structure Point (n a x : ℕ) : Prop where
  pa : a.Prime
  px : x.Prime
  ne : a≠x
  modx : x%3=2
  na : n< a
  nx : n< x
  size : a*x^2≤ n^5

lemma Point.small (p : Point n a x) : x< n^2 := by
  by_contra! v
  have u : n^5=n*(n^2)^2 := by ring
  have h := p.size
  rw [u] at h
  exact (Nat.mul_lt_mul_of_lt_of_le p.na (Nat.pow_le_pow_left v 2)
    (show 0< x^2 from pow_pos p.px.pos _)).not_ge h

lemma up (p : Point n a x) (r : SigmaShape.Link x y a b) : a*x^2< b*y^2 := by
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : 0<(x+1)*(x+a) := Nat.mul_pos (by omega) (by have := p.px.pos;omega)
  nlinarith only [r,e]

lemma Point.base (p : Point n a x) (r : SigmaShape.Link x y a b) : x≠y := by
  rintro rfl
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : a+x*((a+1)*(x+1))=x*(b*x) := by linarith only [r]
  have d : x∣a := (Nat.dvd_add_iff_left (dvd_mul_right x ((a+1)*(x+1)))).mpr
    (e.symm ▸ dvd_mul_right _ _)
  exact p.ne ((Nat.prime_dvd_prime_iff_eq p.px p.pa).mp d).symm

lemma impossible_gap (px : 1<x) (sh : 2<h) (sm : d^2<x+1)
    (eq : 2*x*h+h^2=x*(d+1)+1) : False := by
  have hd : h≤d := by
    by_contra! w
    have j := Nat.mul_le_mul_left x (show d+1≤h from by omega)
    nlinarith
  have small := (Nat.pow_le_pow_left hd 2).trans_lt sm
  have gt : 1<h^2 := by nlinarith
  have e : x*(d+1)=x*(2*h)+(h^2-1) := by
    rw [show x*(2*h)=2*x*h by ring]
    omega
  have z : x∣h^2-1 := (Nat.dvd_add_iff_right (dvd_mul_right x (2*h))).mpr
    (e ▸ dvd_mul_right _ (d+1))
  have := Nat.le_of_dvd (by omega) z
  omega

lemma Point.cofactor (p : Point n a x) (t : Point n b y) (r : SigmaShape.Link x y a b) :
    a≠b := by
  rintro rfl
  have g := up p r
  have xy : x< y := by
    by_contra! v
    exact g.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2))
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le xy.le
  have sh : 2< h := by have := t.modx;have := p.modx;omega
  unfold SigmaShape.Link SigmaShape.tri at r
  have e : (x+a)*(x+1)+a*x^2=a*(x+h)^2 := by linarith only [r]
  have j : a∣(x+a)*(x+1) := (Nat.dvd_add_iff_left (dvd_mul_right a (x^2))).mpr
    (e.symm ▸ dvd_mul_right _ ((x+h)^2))
  have m : ¬a∣x+a := by
    intro z
    exact p.ne ((Nat.prime_dvd_prime_iff_eq p.pa p.px).mp
      ((Nat.dvd_add_iff_left (dvd_refl a)).mpr z))
  obtain ⟨d,eq⟩ := (p.pa.dvd_mul.mp j).resolve_left m
  have lt : a*d< a*a := by
    rw [←eq,←sq]
    exact lt_of_le_of_lt p.small (Nat.pow_lt_pow_left p.na (by decide))
  have hd : 0< d := Nat.pos_of_ne_zero fun q => by rw [q,mul_zero] at eq;omega
  have sm : d^2< x+1 := by
    rw [sq,eq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_mul_lt_mul_left lt) hd
  apply impossible_gap p.px.one_lt sh sm
  apply Nat.eq_of_mul_eq_mul_left p.pa.pos
  nlinarith only [e,congrArg (fun z : ℕ => x*z) eq]

#print axioms Point.small
#print axioms up
#print axioms Point.base
#print axioms impossible_gap
#print axioms Point.cofactor
end
end SigmaRankOne

/-! Separate times in a chain by looking only at three consecutive prime bases. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}

structure Chain (n k : ℕ) where
  q : ℕ → ℕ
  a : ℕ → ℕ
  box : ∀ i≤ k,Point n (a i) (q i)
  step : ∀ i< k,SigmaShape.Link (q i) (q (i+1)) (a i) (a (i+1))

def Chain.val (s : Chain n k) (i : ℕ) := s.a i*s.q i^2

lemma Chain.inc (s : Chain n k) (h : i< j) (l : j≤ k) : s.val i< s.val j := by
  change i+1≤j at h
  induction j,h using Nat.le_induction with
  | base => exact up (s.box i (by omega)) (s.step i l)
  | succ t _ ih =>
    exact (ih (by omega)).trans (up (s.box t (by omega)) (s.step t l))

lemma Chain.distinct (s : Chain n k) (p : i≤ k) (t : j≤ k) (e : s.val i=s.val j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact ((s.inc h t).ne e).elim
  · exact h
  · exact ((s.inc h p).ne e.symm).elim

lemma Chain.triple (s : Chain n k) (d : i+2≤ k) (b : j+2≤ k)
    (x : s.q i=s.q j) (y : s.q (i+1)=s.q (j+1)) (z : s.q (i+2)=s.q (j+2)) : i=j := by
  have l := s.box i (by omega)
  have m := s.box (i+1) (by omega)
  have t := s.box (i+2) d
  have h := s.step j (by omega)
  have g := s.step (j+1) (by omega)
  have a := (s.box j (by omega)).size
  rw [←x,←y] at h
  rw [←y,←z] at g
  rw [←x] at a
  have r := SigmaShape.recover_unique l.nx m.nx t.nx m.px m.modx t.px t.modx l.size a
    (s.step i (by omega)) (s.step (i+1) (by omega)) h g
  apply s.distinct (by omega) (by omega)
  simp only [Chain.val,r,x]

lemma Chain.change (s : Chain n k) (p : i< k) :
    s.q i≠s.q (i+1) ∧ s.a i≠s.a (i+1) :=
  ⟨(s.box _ p.le).base (s.step _ p),
    (s.box _ p.le).cofactor (s.box _ p) (s.step _ p)⟩

def diff (s : Chain n k) (i : ℕ) : ℤ × ℤ :=
  ((s.q (i+1):ℤ)-s.q i,(s.a (i+1):ℤ)-s.a i)

def record (s : Chain n k) : Fin k × Bool → ℚ := fun j =>
  ((if j.2 then (diff s j.1).2 else (diff s j.1).1 : ℤ):ℚ)

lemma record_ne (s : Chain n k) (p : 0< k) : record s≠0 := by
  intro h
  have l := congrFun h (⟨0,p⟩,false)
  change (((s.q 1:ℤ)-s.q 0:ℤ):ℚ)=0 at l
  have e : (s.q 1:ℤ)-s.q 0=0 := by exact_mod_cast l
  exact (s.change p).1 (Int.ofNat_inj.mp (sub_eq_zero.mp e).symm)

#print axioms Chain.inc
#print axioms Chain.triple
#print axioms Chain.change
#print axioms record_ne
end
end SigmaRankOne

/-! Parametrize all chains on the same line by their multiplier and two initial primes. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}
variable {p : Fin k × Bool → ℚ} {s : Chain n k} {t : ℚ}

def walk (p : Fin k × Bool → ℚ) (b : Bool) (i : ℕ) :=
  ∑ j ∈ range i,if h : j< k then p (⟨j,h⟩,b) else 0

@[simp] lemma walk_zero (p : Fin k × Bool → ℚ) (b : Bool) : walk p b 0=0 := by
  simp [walk]

lemma walk_add (p : Fin k × Bool → ℚ) (b : Bool) (h : i< k) :
    walk p b (i+1)=walk p b i+p (⟨i,h⟩,b) := by simp [walk,sum_range_succ,h]

lemma walk_sum (m : record s=t • p) (h : i≤ k) :
    (s.q i:ℚ)=s.q 0+walk p false i*t ∧
    (s.a i:ℚ)=s.a 0+walk p true i*t := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a := congrFun m (⟨i,h⟩,true)
    have q := congrFun m (⟨i,h⟩,false)
    simp [record,diff] at a q
    rw [walk_add _ _ h,walk_add _ _ h]
    obtain ⟨j,r⟩ := ih (by omega)
    constructor <;> linarith

lemma walk_nz (m : record s=t • p) (hk : 0< k) : t≠0 := by
  intro z
  exact record_ne s hk (m.trans (by simp [z]))

lemma walk_fit (m : record s=t • p) :
    SigmaPencil.Fits k (walk p false) (walk p true) t := by
  refine ⟨fun i => s.q i,fun i => s.a i,fun i h => walk_sum m h,?_⟩
  intro i h
  have l := s.step i h
  unfold SigmaShape.Link SigmaShape.tri at l
  dsimp only
  exact_mod_cast l

lemma walk_triples (m : record s=t • p) (l : i+3≤ k) (r : j+3≤ k)
    (e : (walk p false (i+1),walk p false (i+2),walk p false (i+3))=
      (walk p false (j+1),walk p false (j+2),walk p false (j+3))) : i=j := by
  have imp (a b : ℕ) (ha : a≤ k) (hb : b≤ k) (eq : walk p false a=walk p false b) :
      s.q a=s.q b := by
    have h := (walk_sum m ha).1
    rw [eq,←(walk_sum m hb).1] at h
    exact_mod_cast h
  simp only [Prod.mk.injEq] at e
  exact Nat.succ.inj (s.triple (i:=i+1) (j:=j+1) l r
    (imp _ _ (by omega) (by omega) e.1)
    (imp _ _ (by omega) (by omega) e.2.1)
    (imp _ _ l r e.2.2))

#print axioms walk_sum
#print axioms walk_nz
#print axioms walk_fit
#print axioms walk_triples
end
end SigmaRankOne

/-! Prime cancellation makes the two normalized coordinate lists separately injective. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}
variable {p : Fin k × Bool → ℚ} {s : Chain n k} {t : ℚ}
variable {I : Type}

lemma prime_ratio {u v : ℚ} {a b c d : ℕ} (pa : a.Prime) (pb : b.Prime)
    (pc : c.Prime) (ab : a≠b) (nu : u≠0) (nv : v≠0)
    (e : (a:ℚ)/u=c/v) (f : (b:ℚ)/u=d/v) : u=v := by
  have x := (div_eq_div_iff nu nv).mp e
  have y := (div_eq_div_iff nu nv).mp f
  have z : (a:ℚ)*d=b*c := by
    apply mul_right_cancel₀ nu
    linear_combination b*x-a*y
  have l : a*d=b*c := by exact_mod_cast z
  have dvd : a∣b*c := l ▸ dvd_mul_right _ _
  have ac := (Nat.prime_dvd_prime_iff_eq pa pc).mp ((pa.dvd_mul.mp dvd).resolve_left
    (fun t => ab ((Nat.prime_dvd_prime_iff_eq pa pb).mp t)))
  rw [←ac] at x
  exact mul_left_cancel₀ (show (a:ℚ)≠0 by exact_mod_cast pa.ne_zero) x.symm

structure Ten (p : Fin k × Bool → ℚ) where
  n : Fin 10 → ℕ
  S : ∀ i : Fin 10,Chain (n i) k
  t : Fin 10 → ℚ
  inj : Function.Injective t
  on_line : ∀ i,record (S i)=t i • p
  length : 0< k

lemma Ten.nz (r : Ten p) (i : Fin 10) : r.t i≠0 :=
  walk_nz (r.on_line i) r.length

def Ten.config (r : Ten p) : Samples (Fin 10) ℚ where
  x i := (r.S i).q 0/r.t i
  y i := (r.S i).a 0/r.t i
  z i := (r.t i)⁻¹
  iz := inv_injective.comp r.inj
  nz i := inv_ne_zero (r.nz i)
  size := by decide
  ix := by
    intro i j l
    apply r.inj
    dsimp only at l
    apply prime_ratio (d:=(r.S j).q 1) ((r.S i).box 0 (by omega)).px ((r.S i).box 1 r.length).px
      ((r.S j).box 0 (by omega)).px ((r.S i).change r.length).1 (r.nz i) (r.nz j) l
    rw [(walk_sum (r.on_line i) r.length).1,(walk_sum (r.on_line j) r.length).1,
      add_div,add_div,mul_div_cancel_right₀ _ (r.nz i),mul_div_cancel_right₀ _ (r.nz j),l]
  iy := by
    intro i j l
    apply r.inj
    dsimp only at l
    apply prime_ratio (d:=(r.S j).a 1) ((r.S i).box 0 (by omega)).pa ((r.S i).box 1 r.length).pa
      ((r.S j).box 0 (by omega)).pa ((r.S i).change r.length).2 (r.nz i) (r.nz j) l
    rw [(walk_sum (r.on_line i) r.length).2,(walk_sum (r.on_line j) r.length).2,
      add_div,add_div,mul_div_cancel_right₀ _ (r.nz i),mul_div_cancel_right₀ _ (r.nz j),l]

lemma Ten.normalize (r : Ten p) (j : Fin 10) (h : i≤ k) :
    walk p false i+r.config.x j=(r.S j).q i*r.config.z j ∧
    walk p true i+r.config.y j=(r.S j).a i*r.config.z j := by
  obtain ⟨u,v⟩ := walk_sum (r.on_line j) h
  dsimp only [config]
  rw [u,v,add_mul,add_mul,mul_inv_cancel_right₀ (r.nz j),mul_inv_cancel_right₀ (r.nz j)]
  simp [div_eq_mul_inv,add_comm]

#print axioms prime_ratio
#print axioms Ten.nz
#print axioms Ten.normalize
end
end SigmaRankOne

/-! The recurrence and its strict two-step increase give exactly the required normalized observations. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}
variable {p : Fin k × Bool → ℚ} {s : Chain n k} {t : ℚ}

lemma Ten.value_eq (r : Ten p) (j : Fin 10) (h : i≤ k) :
    value (walk p false i) (walk p true i) (r.config.x j) (r.config.y j)=
    ((r.S j).val i:ℚ)*(r.config.z j)^3 := by
  obtain ⟨l,b⟩ := r.normalize j h
  simp only [value,Algebra.algebraMap_self_apply,l,b,Chain.val,Nat.cast_mul,Nat.cast_pow]
  ring

lemma Ten.input_eq (r : Ten p) (j : Fin 10) (h : i< k) :
    input (walk p false i) (walk p true i) (r.config.x j) (r.config.y j) (r.config.z j)=
    ((r.S j).val (i+1):ℚ)*(r.config.z j)^3 := by
  obtain ⟨l,b⟩ := r.normalize j h.le
  simp only [input,Algebra.algebraMap_self_apply,l,b]
  have st : ((r.S j).val (i+1):ℚ)+1=((r.S j).a i+1)*(((r.S j).q i:ℚ)^2+(r.S j).q i+1) := by
    have v := (r.S j).step i h
    unfold SigmaShape.Link SigmaShape.tri at v
    unfold Chain.val
    exact_mod_cast v
  linear_combination -(r.config.z j)^3*st

lemma Ten.change (r : Ten p) (h : i< k) :
    walk p false i≠walk p false (i+1) ∧ walk p true i≠walk p true (i+1) := by
  obtain ⟨m,n⟩ := (r.S 0).change h
  obtain ⟨u,v⟩ := walk_sum (r.on_line 0) h.le
  obtain ⟨a,b⟩ := walk_sum (r.on_line 0) h
  constructor
  · intro z
    rw [z,←a] at u
    exact m (by exact_mod_cast u)
  intro z
  rw [z,←b] at v
  exact n (by exact_mod_cast v)

lemma Ten.link (r : Ten p) (h : i+2≤ k) :
    Link r.config (walk p false i) (walk p true i) (walk p false (i+1)) (walk p true (i+1)) := by
  obtain ⟨u,v⟩ := r.change (i:=i) (by omega)
  refine ⟨?_,u,v,?_⟩
  · intro j
    exact (r.value_eq j (by omega)).trans (r.input_eq j (by omega)).symm
  intro j e
  rw [r.value_eq j (by omega),r.input_eq j h] at e
  have eq := mul_right_cancel₀ (pow_ne_zero 3 (r.config.nz j)) e
  have d := (r.S j).inc (i:=i) (by omega) h
  exact d.ne (by exact_mod_cast eq)

lemma Ten.pattern (r : Ten p) : Nonempty (Pattern (Fin 10) ℚ k) := by
  obtain ⟨a,b,c,d,e,h,n⟩ := SigmaPencil.rank_defect (k:=k) (by decide : 9< Fintype.card (Fin 10))
    r.t r.inj (walk_zero p false) (walk_zero p true) (fun j => walk_fit (r.on_line j))
  exact ⟨⟨r.config,a,b,c,d,e,walk p false,walk p true,n,
    fun i m => h i m,fun _ g => r.link g,
    fun _ _ g f => walk_triples (r.on_line 0) g f⟩⟩

#print axioms Ten.value_eq
#print axioms Ten.input_eq
#print axioms Ten.change
#print axioms Ten.link
#print axioms Ten.pattern
end
end SigmaRankOne

/-! At most nine complete difference records per rational line, simultaneously over all box parameters. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}
abbrev Vector (k : ℕ) := Fin k × Bool → ℚ
abbrev Space (k : ℕ) := Submodule ℚ (Vector k)

lemma nine_of_no_ten {α : Type} (T : Set α) (no : (Fin 10 ↪ T) → False) :
    ∃ S : Finset α,S.card≤9 ∧ ∀ x∈T,x∈S := by
  have fin : T.Finite := by
    by_contra inf
    exact no (Fin.valEmbedding.trans (Set.Infinite.natEmbedding T inf))
  let := fin.fintype
  refine ⟨fin.toFinset,?_,fun _ m => fin.mem_toFinset.mpr m⟩
  rw [fin.card_toFinset]
  by_contra! w
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 10)≤ Fintype.card T by rw [Fintype.card_fin];omega)
  exact no f

lemma multipliers (p : Vector k) (hk : 0< k) (empty : IsEmpty (Pattern (Fin 10) ℚ k)) :
    ∃ S : Finset ℚ,S.card≤9 ∧ ∀ n,∀ s : Chain n k,∀ t : ℚ,record s=t • p → t∈S := by
  let T := {t : ℚ | ∃ n,∃ s : Chain n k,record s=t • p}
  have no (f : Fin 10 ↪ T) : False := by
    choose n s h using fun i => ((f i).property :
      ∃ n,∃ s : Chain n k,record s=(f i).val • p)
    let r : Ten p := ⟨n,s,fun i => (f i).val,fun _ _ e => f.injective (Subtype.ext e),h,hk⟩
    exact empty.false (Classical.choice r.pattern)
  obtain ⟨S,d,h⟩ := nine_of_no_ten T no
  exact ⟨S,d,fun n s t m => h t ⟨n,s,m⟩⟩

theorem nine_vectors :
    ∃ k : ℕ,0< k ∧ ∀ V : Space k,Module.finrank ℚ V≤1 →
      ∃ S : Finset (Vector k),S.card≤9 ∧
      ∀ n,∀ s : Chain n k,record s∈V → record s∈S := by
  obtain ⟨k,hk,e⟩ := uniform (Fin 10) ℚ
  refine ⟨k,hk,?_⟩
  intro V d
  obtain ⟨p,hp⟩ := finrank_le_one_iff.mp d
  obtain ⟨T,b,j⟩ := multipliers p.val hk e
  refine ⟨T.image (fun t => t • p.val),card_image_le.trans b,?_⟩
  intro n s m
  obtain ⟨t,r⟩ := hp ⟨record s,m⟩
  have u : record s=t • p.val := (congrArg Subtype.val r).symm
  exact mem_image.mpr ⟨t,j _ _ _ u,u.symm⟩

def first (hk : 0< k) (p : Vector k) : ℤ × ℤ :=
  ((p (⟨0,hk⟩,false)).num,(p (⟨0,hk⟩,true)).num)

lemma first_eq (hk : 0< k) (s : Chain n k) : first hk (record s)=diff s 0 := by
  simp only [first,record,Bool.false_eq_true,ite_false,ite_true,Rat.num_intCast]

theorem nine_pairs :
    ∃ k : ℕ,0< k ∧ ∀ V : Space k,Module.finrank ℚ V≤1 →
      ∃ S : Finset (ℤ × ℤ),S.card≤9 ∧
      ∀ n,∀ s : Chain n k,record s∈V → diff s 0∈S := by
  obtain ⟨k,hk,t⟩ := nine_vectors
  refine ⟨k,hk,?_⟩
  intro V d
  obtain ⟨S,b,u⟩ := t V d
  exact ⟨S.image (first hk),card_image_le.trans b,
    fun _ s m => mem_image.mpr ⟨_,u _ s m,first_eq hk s⟩⟩

#print axioms multipliers
#print axioms nine_vectors
#print axioms nine_pairs
end
end SigmaRankOne

/-! The cases R = 1, 2 of the single-space estimate with no short-relation assumption. -/

namespace SigmaRankOne
noncomputable section
open Finset Polynomial
open scoped Classical IntermediateField

variable {n k i j : ℕ}

theorem line_hit :
    ∃ k : ℕ,0< k ∧ ∀ V : Submodule ℚ (Fin k × Bool → ℚ),
      Module.finrank ℚ V≤1 →
      ∃ S : Finset (ℤ × ℤ),S.card≤9 ∧ ∀ N : ℕ,
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
        (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V →
        ((q 1:ℤ)-q 0, (a 1:ℤ)-a 0) ∈ S := by
  obtain ⟨k,hk,u⟩ := nine_pairs
  refine ⟨k,hk,?_⟩
  intro V d
  obtain ⟨S,m,e⟩ := u V d
  refine ⟨S,m,?_⟩
  intro N a q box step mem
  let b : ∀ i≤ k,Point N (a i) (q i) := by
    intro i t
    obtain ⟨pa,pq,h,_,u,v,w,z⟩ := box i (by omega)
    exact ⟨pa,pq,h,u,v,w,z⟩
  let s : Chain N k := ⟨q,a,b,fun i t => step i (by omega)⟩
  exact e N s mem

theorem rank_one (d : ℕ) (dp : 0< d) :
    ∃ k T : ℕ, 0 < k ∧ ∀ N ≥ T, ∀ V : Submodule ℚ (Fin k × Bool → ℚ),
      Module.finrank ℚ V < 2 →
      ∃ S : Finset (ℤ × ℤ), S.card^(d+1) ≤ N^d ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < k+1, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
        (fun j : Fin k × Bool => ((if j.2 then (a (j.1.val+1):ℤ)-a j.1
          else (q (j.1.val+1):ℤ)-q j.1 : ℤ):ℚ)) ∈ V →
        ∃ i < k, ((q (i+1):ℤ)-q i, (a (i+1):ℤ)-a i) ∈ S := by
  obtain ⟨k,hk,h⟩ := line_hit
  refine ⟨k,81,hk,?_⟩
  intro N hn V v
  obtain ⟨S,b,e⟩ := h V (by omega)
  refine ⟨S,?_,fun a q l r u => ⟨0,hk,e _ a q l r u⟩⟩
  calc
    _ ≤ 9^(d+1) := Nat.pow_le_pow_left b _
    _ ≤ 9^(2*d) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 81^d := by rw [pow_mul,show (9:ℕ)^2=81 by decide]
    _ ≤ N^d := Nat.pow_le_pow_left hn _

#print axioms line_hit
#print axioms rank_one
end
end SigmaRankOne
