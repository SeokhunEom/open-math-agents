import SigmaRankAll
import SigmaArcAll

/-! The standalone version of SigmaArcAll contains the sections of SigmaLinearAll
used in its determinant estimates. To combine the two results in one environment
we include just the remaining sections through cover, verbatim from SigmaLinearAll. -/

/-! A spare variable allows any number of parameters up to the dimension bound. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def raise (Q : Family d) : Family (d+1) := Q.map (rename Fin.succ).toRingHom

def pad (w : Fin d → ℤ) : Fin (d+1) → ℤ := Fin.cases 0 w

lemma padded (Q : Family d) (w : Fin d → ℤ) : spec (raise Q) (pad w)=spec Q w := by
  have e : (eval (pad w)).comp (rename Fin.succ).toRingHom=eval w := by
    apply RingHom.ext
    intro f
    exact eval_rename Fin.succ (pad w) f
  rw [spec,raise,Polynomial.map_map,e]
  rfl

def ByRoots (A : Finset (Family d)) (x : I → ℤ) :=
  ∃ w : Fin d → ℤ, (∀ i,w i=0 ∨ ∃ j,w i=x j) ∧ ∀ j,∃ P∈A,Simple P w (x j)

lemma enlarge {A : Finset (Family d)} {x : I → ℤ} (h : ByRoots A x) :
    ByRoots (A.image raise) x := by
  obtain ⟨w,u,f⟩ := h
  refine ⟨pad w,?_,?_⟩
  · intro i
    refine Fin.cases (Or.inl rfl) (fun j => u j) i
  intro j
  obtain ⟨Q,qa,e⟩ := f j
  exact ⟨raise Q,mem_image_of_mem _ qa,by simpa only [Simple,value,slope,padded] using e⟩

lemma mono {A B : Finset (Family d)} {x : I → ℤ} (h : ByRoots A x) (l : A⊆B) :
    ByRoots B x := by
  obtain ⟨w,u,f⟩ := h
  refine ⟨w,u,?_⟩
  intro j
  obtain ⟨Q,g,s⟩ := f j
  exact ⟨Q,l g,s⟩

lemma split_first (P : Param (d+1)) (w : Fin d → ℤ) (x : ℤ) :
    value (finSuccEquiv ℤ d P) w x=eval (Fin.cases x w) P := by
  have e := eval_polynomial_eval_finSuccEquiv (x:=w) P (C x)
  rw [←Polynomial.eval_map_apply,eval_C] at e
  exact e

#print axioms padded
#print axioms enlarge
#print axioms mono
#print axioms split_first
end
end SigmaLinear

/-! A universal relation on all ordered tuples supplies a finite list of one-variable equations. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def SameZero (P : Param d) (x : I → ℤ) := ∀ e : Fin d → I,eval (x ∘ e) P=0

theorem charts (P : Param d) (hp : P≠0) :
    ∃ A : Finset (Family d), ∀ x : I → ℤ, SameZero P x → ByRoots A x := by
  induction d with
  | zero =>
    refine ⟨∅,?_⟩
    intro x z
    have t := z Fin.elim0
    have c := eq_C_of_isEmpty P
    rw [c,eval_C] at t
    exact (hp (c.trans (by rw [t,map_zero]))).elim
  | succ d ih =>
    let Q := finSuccEquiv ℤ d P
    have hq : Q≠0 := fun h => hp ((finSuccEquiv ℤ d).injective (h.trans (map_zero _).symm))
    obtain ⟨A,ha⟩ := ih Q.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hq)
    obtain ⟨B,hb⟩ := derivatives Q
    refine ⟨(A∪B).image raise,?_⟩
    intro x z
    apply enlarge
    by_cases bad : SameZero Q.leadingCoeff x
    · exact mono (ha x bad) subset_union_left
    unfold SameZero at bad
    push Not at bad
    obtain ⟨e,h⟩ := bad
    have live : spec Q (x ∘ e)≠0 := by
      intro y
      have c := congrArg (fun f : Polynomial ℤ => f.coeff Q.natDegree) y
      simp only [spec,Polynomial.coeff_map,Polynomial.coeff_zero] at c
      exact h c
    refine ⟨x ∘ e,fun i => Or.inr ⟨e i,rfl⟩,?_⟩
    intro j
    have v : value Q (x ∘ e) (x j)=0 := by
      rw [show Q=finSuccEquiv ℤ d P from rfl,split_first]
      have eq : (fun i : Fin (d+1) => Fin.cases (x j) (x ∘ e) i)=x ∘ Fin.cases j e := by
        ext i
        cases i using Fin.cases <;> rfl
      rw [eq]
      exact z _
    obtain ⟨R,t,u⟩ := hb _ _ live v
    exact ⟨R,mem_union_right _ t,u⟩

#print axioms charts
end
end SigmaLinear

/-! Clear a common denominator before reducing the relation modulo primes. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

theorem integral (P : MvPolynomial (Fin d) ℚ) (h : P≠0) :
    ∃ Q : Param d, Q≠0 ∧ ∀ x : Fin d → ℤ, eval (fun i => (x i:ℚ)) P=0 → eval x Q=0 := by
  let M := (nonZeroDivisors ℤ).map (C : ℤ →+* Param d)
  let : Algebra (Param d) (MvPolynomial (Fin d) ℚ) := algebraMvPolynomial
  let : IsLocalization M (MvPolynomial (Fin d) ℚ) :=
    MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  obtain ⟨⟨Q,c⟩,e⟩ := IsLocalization.surj M P
  refine ⟨Q,?_,?_⟩
  · intro v
    have u := (IsLocalization.map_units (MvPolynomial (Fin d) ℚ) c).ne_zero
    apply mul_ne_zero h u
    exact e.trans (by rw [v,map_zero])
  intro x z
  change P*_=MvPolynomial.map (algebraMap ℤ ℚ) Q at e
  have a := congrArg (eval (fun i => (x i:ℚ))) e
  rw [map_mul,z,zero_mul] at a
  have e' : (algebraMap ℤ ℚ) (eval x Q)=0 :=
    (map_eval (algebraMap ℤ ℚ) x Q).trans a.symm
  change (eval x Q:ℚ)=0 at e'
  exact_mod_cast e'

#print axioms integral
end
end SigmaLinear

/-! A finite code for evaluations of arbitrary multivariate polynomials on the zero residue class. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def code (p t : ℕ) (F : Param d) : (Fin d → Fin t) → ZMod (p^t) :=
  fun u => (F.coeff (Finsupp.equivFunOnFinite.symm (fun j => (u j:ℕ))):ℤ)

lemma coeff_low (F : Param d) (e : Fin d →₀ ℕ) (l : ∀ i,e i< t)
    (c : code p t F=0) : (p:ℤ)^t∣F.coeff e := by
  let z : Fin d → Fin t := fun i => ⟨_,l i⟩
  have a := congrFun c z
  have b : Finsupp.equivFunOnFinite.symm (fun j => (z j:ℕ))=e := by
    ext j
    rw [Finsupp.equivFunOnFinite_symm_apply_apply]
  simp only [code,Pi.zero_apply,b] at a
  simpa only [Nat.cast_pow] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp a

lemma zero_code (F : Param d) (c : code p t F=0) (w : Fin d → ℤ)
    (a : ∀ i,(p:ℤ)∣w i) : (p:ℤ)^t∣eval w F := by
  rw [F.as_sum,map_sum]
  apply dvd_sum
  intro e _
  rw [eval_monomial,Finsupp.prod_pow]
  by_cases l : ∀ i,e i< t
  · exact dvd_mul_of_dvd_left (coeff_low F e l c) _
  push Not at l
  obtain ⟨i,l⟩ := l
  exact dvd_mul_of_dvd_right (dvd_trans ((pow_dvd_pow _ l).trans (pow_dvd_pow_of_dvd (a i) _))
    (dvd_prod_of_mem (fun i => w i^e i) (mem_univ i))) _

lemma match_code {F G : Param d} (c : code p t F=code p t G) (w : Fin d → ℤ)
    (a : ∀ i,(p:ℤ)∣w i) : (p:ℤ)^t∣eval w F-eval w G := by
  rw [←map_sub]
  refine zero_code _ ?_ _ a
  ext u
  have b := congrFun c u
  simp only [code,coeff_sub,Int.cast_sub,Pi.zero_apply,sub_eq_zero] at b ⊢
  exact b

#print axioms coeff_low
#print axioms zero_code
#print axioms match_code
end
end SigmaLinear

/-! Recenter the polynomial and make a single code for a linear combination of coordinates. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def shift (F : Param d) (v : Fin d → ℤ) : Param d :=
  eval₂ C (fun i => X i+C (v i)) F

lemma shift_eval (F : Param d) (v w : Fin d → ℤ) :
    eval (w-v) (shift F v)=eval w F := by
  have e : (eval (w-v)).comp C=RingHom.id ℤ := by ext;simp
  have h : (fun j => eval (w-v) (X j+C (v j)))=w := by ext;simp
  rw [shift,eval_eval₂,e,h]
  rfl

def Approx (p t : ℕ) (F : I → Param d) (x : I → ℤ) :=
  ∃ w : Fin d → ℤ, (∀ i,(p:ℤ) ∣ w i) ∧ ∀ i,(p:ℤ)^t ∣ eval w (F i)-x i

def dot (b : Fin r → Fin p) (z : Fin r → ℤ) : ℤ := ∑ i,((b i:ℕ):ℤ)*z i
def linear (F : I → Param d) (e : Fin r → I) (b : Fin r → Fin p) :=
  ∑ i,C ((b i:ℕ):ℤ)*F (e i)

lemma linear_close (F : I → Param d) (e : Fin r → I) (b : Fin r → Fin p)
    {x : I → ℤ} {w : Fin d → ℤ} (g : ∀ i,(p:ℤ)^t∣eval w (F i)-x i) :
    (p:ℤ)^t∣eval w (linear F e b)-dot b (x ∘ e) := by
  simp only [linear,dot,map_sum,map_mul,eval_C,←sum_sub_distrib,Function.comp_apply,←mul_sub]
  exact dvd_sum (fun i _ => dvd_mul_of_dvd_right (g (e i)) _)

lemma collide {F : I → Param d} {e : Fin r → I} {b a : Fin r → Fin p}
    {x : I → ℤ} (h : Approx p t F x)
    (c : code p t (linear F e b)=code p t (linear F e a)) :
    (p:ℤ)^t∣dot b (x ∘ e)-dot a (x ∘ e) := by
  obtain ⟨w,j,k⟩ := h
  have h1 := linear_close F e b k
  have h2 := linear_close F e a k
  have g := match_code c w j
  convert dvd_sub g (dvd_sub h1 h2) using 1
  ring

#print axioms shift_eval
#print axioms linear_close
#print axioms collide
end
end SigmaLinear

/-! Pigeonhole on coefficient vectors gives an exact integer relation, uniform throughout the class. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

lemma dot_bound (b : Fin r → Fin p) {x : Fin r → ℤ} (h : Box m x) :
    |dot b x|≤ (r:ℤ)*p*m := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin r,(p:ℤ)*m := by
      refine sum_le_sum ?_
      intro i _
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ)≤(b i:ℕ))]
      exact mul_le_mul (by exact_mod_cast (b i).isLt.le) (h i) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

lemma exact_dot {x : Fin r → ℤ} {b a : Fin r → Fin p} (h : Box m x)
    (s : 2*r*p*m< p^t) (v : (p:ℤ)^t∣dot b x-dot a x) :
    dot b x=dot a x := by
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs v
  have y : |dot b x-dot a x|< |(p:ℤ)^t| := by
    rw [abs_of_nonneg (by positivity : (0:ℤ)≤(p:ℤ)^t)]
    have e : 2*(r:ℤ)*p*m<(p:ℤ)^t := by exact_mod_cast s
    apply (abs_sub ..).trans_lt
    linarith only [dot_bound b h,dot_bound a h,e]
  rwa [←Int.natCast_natAbs,←Int.natCast_natAbs,Int.ofNat_lt] at y

theorem short (F : I → Param d) (e : Fin r → I) (g : 1< p) (l : t*t^d< r)
    (s : 2*r*p*m< p^t) :
    ∃ a b : Fin r → Fin p,a≠b ∧ ∀ x : I → ℤ, Box m x → Approx p t F x →
      dot a (x ∘ e)=dot b (x ∘ e) := by
  let _ : NeZero p := ⟨by omega⟩
  have size : Fintype.card ((Fin d → Fin t) → ZMod (p^t))< Fintype.card (Fin r → Fin p) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,←pow_mul]
    exact Nat.pow_lt_pow_right g l
  obtain ⟨a,b,ne,c⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a => code p t (linear F e a)) size
  exact ⟨a,b,ne,fun _ h y => exact_dot (fun i => h (e i)) s (collide y c)⟩

#print axioms dot_bound
#print axioms exact_dot
#print axioms short
end
end SigmaLinear

/-! A family admitting simultaneous short relations has bounded row rank over the rationals. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

variable {J : Type}

lemma columns (X : J → I → ℤ) (e : Fin r → I) {a b : Fin r → Fin p} (ne : a≠b)
    (h : ∀ j,dot a (X j ∘ e)=dot b (X j ∘ e)) :
    ¬LinearIndependent ℚ (fun i : Fin r => fun j => (X j (e i):ℚ)) := by
  intro g
  have z : ∑ i, (((a i:ℕ):ℚ)-((b i:ℕ):ℚ)) • (fun j => (X j (e i):ℚ))=0 := by
    ext j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,sum_sub_distrib]
    have q := h j
    simp only [dot,Function.comp_apply] at q
    exact sub_eq_zero.mpr (by exact_mod_cast q)
  apply ne
  ext i
  have u := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp g _ z i)
  exact_mod_cast u

lemma span_bound [Fintype I] (v : I → J → ℚ)
    (h : ∀ e : Fin r → I,¬LinearIndependent ℚ (v ∘ e)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range v))< r := by
  obtain ⟨b,sub,s,li⟩ := exists_linearIndependent ℚ (Set.range v)
  have := (Set.finite_range v).subset sub
  let _ : Fintype b := this.fintype
  rw [←s,←Subtype.range_val (s:=b),finrank_span_eq_card li]
  by_contra! big
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α:=Fin r) (β:=b) (by simpa only [Fintype.card_fin] using big)
  choose e he using fun i => sub (u i).property
  apply h e
  rw [show v ∘ e=(Subtype.val : b → _) ∘ u by ext i;rw [Function.comp_apply,he];rfl]
  exact li.comp _ u.injective

theorem rank [Fintype I] [Finite J] (X : J → I → ℤ) (F : I → Param d)
    (g : 1< p) (l : t*t^d< r) (s : 2*r*p*m< p^t)
    (w : ∀ j, Box m (X j) ∧ Approx p t F (X j)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j i => (X j i:ℚ))))< r := by
  let A : Matrix J I ℚ := Matrix.of (fun j i => (X j i:ℚ))
  change Module.finrank ℚ (Submodule.span ℚ (Set.range A.row))< r
  rw [←A.rank_eq_finrank_span_row,A.rank_eq_finrank_span_cols]
  apply span_bound
  intro e
  obtain ⟨a,b,ne,v⟩ := short F e g l s
  exact columns X e ne fun j => v _ (w j).1 (w j).2

#print axioms columns
#print axioms span_bound
#print axioms rank
end
end SigmaLinear

/-! Associate one low-dimensional rational subspace to each approximation class. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

abbrev Plane (I : Type) := Submodule ℚ (I → ℚ)
def rational (x : I → ℤ) : I → ℚ := fun i => (x i:ℚ)

def Relations (V : Plane I) (r p : ℕ) :=
  ∀ e : Fin r → I,∃ a b : Fin r → Fin p,a≠b ∧
    ∀ v∈V, ∑ i,(((a i:ℕ):ℚ)-((b i:ℕ):ℚ))*v (e i)=0

def rows (m p t : ℕ) (F : I → Param d) :=
  {x : I → ℤ | Box m x ∧ Approx p t F x}
def span (m p t : ℕ) (F : I → Param d) : Plane I :=
  Submodule.span ℚ (rational '' rows m p t F)

lemma in_span {x : I → ℤ} {F : I → Param d}
    (h : Box m x) (a : Approx p t F x) : rational x∈span m p t F :=
  Submodule.subset_span ⟨x,⟨h,a⟩,rfl⟩

lemma plane_dim [Fintype I] (F : I → Param d)
    (g : 1< p) (l : t*t^d< r) (s : 2*r*p*m< p^t) :
    Module.finrank ℚ (span m p t F)< r := by
  have f : (rows m p t F).Finite := by
    apply (Set.Finite.pi' (fun _ : I => Set.finite_Icc (-(m:ℤ)) (m:ℤ))).subset
    exact fun _ h i => abs_le.mp (h.1 i)
  let _ : Fintype (rows m p t F) := f.fintype
  have u := rank (fun x : rows m p t F => x.val) F g l s (fun x => x.property)
  have e : Set.range (fun x : rows m p t F => rational x.val)=rational '' rows m p t F := by
    ext v
    exact ⟨fun ⟨x,ne⟩ => ⟨_,x.property,ne⟩,fun ⟨x,y,ne⟩ => ⟨⟨x,y⟩,ne⟩⟩
  rw [span,←e]
  exact u

lemma relations (F : I → Param d) (g : 1< p) (l : t*t^d< r) (s : 2*r*p*m< p^t) :
    Relations (span m p t F) r p := by
  intro e
  obtain ⟨a,b,ne,h⟩ := short F e g l s
  refine ⟨a,b,ne,?_⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v h' =>
    obtain ⟨x,hx,rfl⟩ := h'
    have q := h x hx.1 hx.2
    simp only [dot,Function.comp_apply] at q
    simp only [rational,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (by exact_mod_cast q)
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply,mul_add,sum_add_distrib,a,b,add_zero]
  | smul c x _ a =>
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,←mul_sum,a,mul_zero]

#print axioms in_span
#print axioms plane_dim
#print axioms relations
end
end SigmaLinear

/-! For a fixed parameter residue, each simple root class needs just one polynomial. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Live (Q : Family d) (w : Fin d → ℤ) (x : ℤ) (p : ℕ) :=
  value Q w x=0 ∧ ¬(p:ℤ) ∣ slope Q w x

def Goes (u : Fin d → ZMod p) (w : Fin d → ℤ) := ∀ i,(w i:ZMod p)=u i

def center (u : Fin d → ZMod p) : Fin d → ℤ := fun i =>
  Classical.choose (ZMod.intCast_surjective (u i))

lemma reduced_center (u : Fin d → ZMod p) {w : Fin d → ℤ} (a : Goes u w)
    (i : Fin d) : (p:ℤ) ∣ (w-center u) i := by
  rw [Pi.sub_apply,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,a i,center,
    Classical.choose_spec (ZMod.intCast_surjective (u i)),sub_self]

lemma bank [Fact p.Prime] (u : Fin d → ZMod p) (Q : Family d) (t : ℕ) :
    ∃ A : Finset (Param d), A.card≤ Q.natDegree ∧
      ∀ w x, Goes u w → Live Q w x p → ∃ F∈A,(p:ℤ)^(t+1) ∣ eval (w-center u) F-x := by
  have a (v : ZMod p) : ∃ F : Param d, (residue Q u).derivative.eval v≠0 →
      ∀ w (x : ℤ), Goes u w → (x:ZMod p)=v → value Q w x=0 →
        (p:ℤ)^(t+1) ∣ eval (w-center u) F-x := by
    by_cases e : (residue Q u).derivative.eval v=0
    · exact ⟨0,fun n => False.elim (n e)⟩
    obtain ⟨F,h⟩ := lift Q u v e t
    exact ⟨shift F (center u),fun _ w x c m l => by rw [shift_eval];exact h w x c m l⟩
  choose f hf using a
  let S := (residue Q u).roots.toFinset
  refine ⟨S.image f,card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)),?_⟩
  intro w x c j
  obtain ⟨h,g⟩ := reduce_pair (x:=x) Q c rfl
  have v : (residue Q u).derivative.eval (x:ZMod p)≠0 :=
    g ▸ mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp j.2
  have nz : residue Q u≠0 := by
    intro y
    apply v
    rw [y,map_zero,Polynomial.eval_zero]
  have b : (x:ZMod p) ∈ S := Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots nz).mpr (show (residue Q u).eval (x:ZMod p)=0 by rw [←h,j.1,Int.cast_zero]))
  exact ⟨f x,mem_image_of_mem f b,hf _ v _ _ c rfl j.1⟩

#print axioms reduced_center
#print axioms bank
end
end SigmaLinear

/-! The number of classes costs one power of the modulus per parameter. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def degreeSum (A : Finset (Family d)) : ℕ := ∑ Q∈A,Q.natDegree
def GoodAt (A : Finset (Family d)) (p : ℕ) (x : I → ℤ) :=
  ∃ w, ∀ i,∃ Q∈A,Live Q w (x i) p

lemma bank_all [Fact p.Prime] (u : Fin d → ZMod p) (A : Finset (Family d)) (t : ℕ) :
    ∃ B : Finset (Param d),B.card≤ degreeSum A ∧
    ∀ w x,Goes u w → (∃ Q∈A,Live Q w x p) →
      ∃ F∈B,(p:ℤ)^(t+1)∣eval (w-center u) F-x := by
  choose b le v using fun Q => bank u Q t
  refine ⟨A.biUnion b,card_biUnion_le.trans (sum_le_sum fun Q _ => le Q),?_⟩
  rintro w x c ⟨Q,h,e⟩
  obtain ⟨F,g,f⟩ := v Q _ _ c e
  exact ⟨F,mem_biUnion.mpr ⟨Q,h,g⟩,f⟩

theorem cells [Fintype I] [Fact p.Prime] (A : Finset (Family d)) (t : ℕ) :
    ∃ S : Finset (I → Param d), S.card≤ p^d*(degreeSum A)^Fintype.card I ∧
    ∀ x : I → ℤ, GoodAt A p x → ∃ F∈S, Approx p (t+1) F x := by
  choose b le h using fun u : Fin d → ZMod p => bank_all u A t
  let s := fun u => Fintype.piFinset (fun _ : I => b u)
  refine ⟨univ.biUnion s,card_biUnion_le.trans ?_,?_⟩
  · have y (u) : (s u).card≤(degreeSum A)^Fintype.card I := by
      simp only [s,Fintype.card_piFinset,prod_const,card_univ]
      exact Nat.pow_le_pow_left (le u) _
    apply (sum_le_sum (fun u _ => y u)).trans
    simp only [sum_const,card_univ,smul_eq_mul,Fintype.card_fun,Fintype.card_fin,ZMod.card,le_refl]
  rintro x ⟨w,a⟩
  let u := fun i => (w i:ZMod p)
  have g : Goes u w := fun _ => rfl
  choose F l f using fun i => h u w (x i) g (a i)
  exact ⟨F,mem_biUnion.mpr ⟨u,mem_univ _,Fintype.mem_piFinset.mpr l⟩,
    w-center u,reduced_center u g,f⟩

#print axioms bank_all
#print axioms cells
end
end SigmaLinear

/-! A prime avoiding every selected derivative gives simultaneous simple roots in one reduction. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

theorem choose_batch [Fintype I] (A : Finset (Family d)) (h : ℕ) (hp : 0< h) :
    ∃ k, ∀ {b : ℕ} {s : Finset ℕ}, 1< b → Batch s b k →
    ∀ x : I → ℤ,Box (b^h) x → ByRoots A x → ∃ p∈s,GoodAt A p x := by
  obtain ⟨l,hc⟩ := slope_cost A
  refine ⟨h*l*Fintype.card I+1,?_⟩
  intro b s g y x c e
  obtain ⟨w,a,v⟩ := e
  choose Q q f using v
  let z := fun i => (slope (Q i) w (x i)).natAbs
  have pos : 0<∏ i,z i := prod_pos fun i _ => Int.natAbs_pos.mpr (f i).2
  have box : Box (b^h) w := by
    intro i
    rcases a i with u|⟨j,e⟩
    · rw [u,abs_zero];positivity
    · rw [e];exact c j
  have qg := g.trans_le (Nat.le_self_pow hp.ne' b)
  have cost : (∏ i,z i)≤ b^(h*l*Fintype.card I) := by
    rw [pow_mul,pow_mul,←card_univ,←prod_const]
    exact prod_le_prod (fun i _ => hc (q i) qg box (c i))
  obtain ⟨p,mem,no⟩ := avoid y g pos cost
  refine ⟨p,mem,w,fun i => ⟨Q i,q i,(f i).1,?_⟩⟩
  intro u
  have d : p∣z i := by simpa only [z,Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr u)
  exact no (d.trans (dvd_prod_of_mem z (mem_univ i)))

#print axioms choose_batch
end
end SigmaLinear

/-! Linear subspaces sufficient for all points with one common good prime. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Works (r b : ℕ) (V : Plane I) :=
  Module.finrank ℚ V< r ∧ ∃ p : ℕ, 1< p ∧ p≤ b ∧ Relations V r p

lemma precision (g : b< p) (q : 2*r≤ b) (hp : 0< p) :
    2*r*p*b^h< p^(h+1+1) := by
  have v := Nat.mul_lt_mul_of_pos_right (q.trans_lt g) hp
  rw [pow_succ,pow_succ,mul_assoc (p^h),mul_comm (p^h)]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g.le h)).trans_lt
    (Nat.mul_lt_mul_of_pos_right v (pow_pos hp _))

theorem local_cover [Fintype I] (A : Finset (Family d)) (pp : p.Prime)
    (g : b< p) (q : 2*r≤ b) (l : (h+1+1)*(h+1+1)^d< r) :
    ∃ S : Finset (Plane I), S.card≤ p^d*(degreeSum A)^Fintype.card I ∧
    (∀ V∈S,Works r p V) ∧
    ∀ x : I → ℤ,Box (b^h) x → GoodAt A p x → ∃ V∈S,rational x∈V := by
  let _ : Fact p.Prime := ⟨pp⟩
  obtain ⟨s,c,v⟩ := cells (p:=p) (I:=I) A (h+1)
  have z := precision (h:=h) g q pp.pos
  refine ⟨s.image (span (b^h) p (h+1+1)),card_image_le.trans c,?_,?_⟩
  · intro V hv
    obtain ⟨F,_,rfl⟩ := mem_image.mp hv
    exact ⟨plane_dim F pp.one_lt l z,p,pp.one_lt,le_rfl,relations F pp.one_lt l z⟩
  intro x y d
  obtain ⟨F,b,u⟩ := v x d
  exact ⟨_,mem_image_of_mem _ b,in_span y u⟩

#print axioms precision
#print axioms local_cover
end
end SigmaLinear

/-! Unite the good-prime classes without any dependence of the dimension on the ambient length. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def cutoff (d h : ℕ) := (h+1+1)*(h+1+1)^d+1

theorem join [Fintype I] (A : Finset (Family d)) (hp : 0< h) :
    ∃ C : ℕ, ∀ b : ℕ, 1< b → 2*cutoff d h≤ b →
    ∃ S : Finset (Plane I), S.card≤ C*b^d ∧
    (∀ V∈S,Works (cutoff d h) (C*b) V) ∧
    ∀ x : I → ℤ, Box (b^h) x → ByRoots A x → ∃ V∈S,rational x∈V := by
  obtain ⟨k,all⟩ := choose_batch (I:=I) A h hp
  let z := (degreeSum A)^Fintype.card I
  refine ⟨2^k+k*((2^k)^d*z),?_⟩
  intro b g u
  obtain ⟨s,y⟩ := batch k (by omega : 0< b)
  have parts (p) (l : p∈s) :=
    local_cover (I:=I) (h:=h) A (y.2 p l).1 (y.2 p l).2.1 u (Nat.lt_succ_self _)
  choose! f sizes good hit using parts
  refine ⟨s.biUnion f,?_,?_,?_⟩
  · have t (p) (l : p∈s) : (f p).card≤(2^k*b)^d*z :=
      (sizes p l).trans (Nat.mul_le_mul_right z (Nat.pow_le_pow_left (y.2 p l).2.2 d))
    apply card_biUnion_le.trans
    apply (sum_le_sum t).trans
    rw [sum_const,y.1,smul_eq_mul,mul_pow]
    calc
      _ = k*((2^k)^d*z)*b^d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  · intro V l
    obtain ⟨p,l,h⟩ := mem_biUnion.mp l
    obtain ⟨dim,q,v,j,a⟩ := good p l V h
    exact ⟨dim,q,v,j.trans ((y.2 p l).2.2.trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..))),a⟩
  intro x c a
  obtain ⟨p,l,w⟩ := all g y x c a
  obtain ⟨V,e,t⟩ := hit p l x c w
  exact ⟨V,mem_biUnion.mpr ⟨p,l,e⟩,t⟩

#print axioms join
end
end SigmaLinear

/-! Choose the scale so that both the number of spaces and the coefficients have small powers. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def rootIndex (d a : ℕ) := (d+2)*(a+1)
def heightIndex (d a m : ℕ) := 2*rootIndex d a*m
def limit (d a m : ℕ) := cutoff d (heightIndex d a m)

lemma index_pos (d a : ℕ) : 0< rootIndex d a := by unfold rootIndex;positivity
lemma high_pos (d a : ℕ) (hp : 0< m) : 0< heightIndex d a m := by
  unfold heightIndex
  have := index_pos d a
  positivity

lemma scale (d a m n : ℕ) {b : ℕ} (e : b=Nat.nthRoot (rootIndex d a) n)
    (g : 1< b) : n^m≤ b^heightIndex d a m := by
  let j := rootIndex d a
  have jn : j≠0 := (index_pos d a).ne'
  have y : ¬ (b+1)^j≤ n := mt (Nat.le_nthRoot_iff jn).mpr (by rw [←e];omega)
  have z : b+1≤ b^2 := by nlinarith
  rw [heightIndex,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left ((lt_of_not_ge y).le.trans (Nat.pow_le_pow_left z _)) m

lemma allowance (d a n : ℕ) {b c : ℕ} (e : b=Nat.nthRoot (rootIndex d a) n) (g : 1< b)
    (u : c≤ b) : (c*b^d)^a≤ n ∧ (c*b)^a≤ n := by
  have y : b^rootIndex d a≤ n := by rw [e];exact Nat.pow_nthRoot_le (.inl (index_pos d a).ne')
  have f : (b^(d+2))^a≤ n := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left (d+2) (Nat.le_succ a))).trans y
  have v : c*b^d≤ b^(d+2) := by
    rw [show d+2=1+1+d by omega,pow_add]
    exact Nat.mul_le_mul_right _ (u.trans (Nat.le_self_pow (by decide) b))
  have w : c*b≤ b^(d+2) :=
    (Nat.mul_le_mul_right b u).trans (by rw [←pow_two];exact Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨(Nat.pow_le_pow_left v _).trans f,(Nat.pow_le_pow_left w _).trans f⟩

#print axioms index_pos
#print axioms high_pos
#print axioms scale
#print axioms allowance
end
end SigmaLinear

/-! A rational subspace cover whose dimension is independent of the number of coordinates or the relation. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def SmallCover (r a n : ℕ) (S : Finset (Plane I)) :=
  S.card^a≤ n ∧ ∀ V∈S,Module.finrank ℚ V< r ∧ ∃ p : ℕ,1< p ∧ p^a≤ n ∧ Relations V r p

theorem cover [Fintype I] (a : ℕ) (hp : 0< m) (P : MvPolynomial (Fin d) ℚ) (h : P≠0) :
    ∃ T : ℕ,∀ n≥ T,∃ S : Finset (Plane I),SmallCover (limit d a m) a n S ∧
      ∀ x : I → ℤ,Box (n^m) x → (∀ e : Fin d → I,eval (rational x ∘ e) P=0) →
      ∃ V∈S,rational x∈V := by
  obtain ⟨Q,g,u⟩ := integral P h
  obtain ⟨A,v⟩ := charts (I:=I) Q g
  obtain ⟨C,bound⟩ := join (I:=I) A (high_pos d a hp)
  refine ⟨(C+2*limit d a m+2)^rootIndex d a,?_⟩
  intro n hn
  let b := Nat.nthRoot (rootIndex d a) n
  have eb : b=Nat.nthRoot (rootIndex d a) n := rfl
  have big : C+2*limit d a m+2≤ b := (Nat.le_nthRoot_iff (index_pos d a).ne').mpr hn
  have y : 1< b := by omega
  obtain ⟨S,c,l,t⟩ := bound b y (show 2*limit d a m≤ b by omega)
  obtain ⟨g1,g2⟩ := allowance d a n eb y (show C≤ b by omega)
  refine ⟨S,⟨(Nat.pow_le_pow_left c _).trans g1,?_⟩,?_⟩
  · intro V e
    obtain ⟨dim,p,pr,f,j⟩ := l V e
    exact ⟨dim,p,pr,(Nat.pow_le_pow_left f _).trans g2,j⟩
  intro x w r
  apply t
  · intro i
    exact (w i).trans (by exact_mod_cast scale d a m n eb y)
  exact v x (fun e => u _ (r e))

#print axioms cover
end
end SigmaLinear

/-! Values chosen from a subpower list after fixing a label. The actual value heights can be arbitrarily large. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

def Small (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) (f : ℕ → X) :=
  ∀ k : ℕ,∃ B : ℕ → J → Finset X,
    (∀ᶠ n in atTop,∀ j, (B n j).card^k≤ n) ∧ ∀ᶠ i in u,f i∈B (N i) (c i)

lemma table (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) (v : ℕ → J → X) :
    Small u N c (fun i => v (N i) (c i)) := by
  intro k
  refine ⟨fun n j => {v n j},?_,by simp⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa using fun _ : J => hn

lemma Small.congr (a : Small u N c f) {b : ℕ → X} (eq : f =ᶠ[u] b) : Small u N c b := by
  intro k
  obtain ⟨B,v,h⟩ := a k
  exact ⟨B,v,by filter_upwards [h,eq] with i hi e; rwa [← e]⟩

lemma Small.map (a : Small u N c f) (v : X → Y) :
    Small u N c (fun i => v (f i)) := by
  intro k
  obtain ⟨B,w,h⟩ := a k
  refine ⟨fun n j => (B n j).image v,?_,h.mono fun _ m => mem_image_of_mem _ m⟩
  filter_upwards [w] with n hn
  exact fun j => (Nat.pow_le_pow_left card_image_le k).trans (hn j)

#print axioms table
#print axioms Small.congr
#print axioms Small.map
end
end SigmaLookup

/-! Subpower lists are closed under pairing and arbitrary fixed finite tuples. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

lemma Small.pair (a : Small u N c f) (b : Small u N c g) :
    Small u N c (fun i => (f i,g i)) := by
  intro k
  obtain ⟨A,e,h⟩ := a (k*2)
  obtain ⟨B,l,w⟩ := b (k*2)
  refine ⟨fun n j => A n j ×ˢ B n j,?_,?_⟩
  · filter_upwards [e,l] with n hn en
    intro j
    rw [card_product]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,mul_pow,pow_two n]
    exact Nat.mul_le_mul (hn j) (en j)
  filter_upwards [h,w] with i hi wi using mem_product.mpr ⟨hi,wi⟩

lemma tuple {I : Type} [Fintype I] {x : ℕ → I → X}
    (s : ∀ j, Small u N c (fun i => x i j)) : Small u N c x := by
  intro k
  let d := Fintype.card I+1
  choose B h a using fun j => s j (k*d)
  refine ⟨fun n j => Fintype.piFinset (fun t => B t n j),?_,?_⟩
  · filter_upwards [eventually_all.mpr h,eventually_ge_atTop 1] with n hn np
    intro j
    rw [Fintype.card_piFinset]
    apply le_of_pow_le_pow_left₀ (show d≠0 by unfold d;omega) (Nat.zero_le _)
    rw [←pow_mul,←prod_pow]
    apply le_trans (prod_le_prod (g := fun _ : I => n) (fun i _ => hn i j))
    rw [prod_const,card_univ]
    exact Nat.pow_le_pow_right np (Nat.le_succ _)
  filter_upwards [eventually_all.mpr a] with i hi using Fintype.mem_piFinset.mpr hi

#print axioms Small.pair
#print axioms tuple
end
end SigmaLookup

/-! A nonnegative integer with negligible logarithmic height takes only a subpower number of values. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

def rate (N : ℕ → ℕ) (i : ℕ) := Real.log (N i)

theorem low {x : ℕ → ℕ} (c : ℕ → J) (l : Tendsto N u atTop) (a : Tiny u (rate N) (fun i => Real.log (x i+1 : ℕ))) :
    Small u N c x := by
  intro k
  let m := k+1
  have pm : 0< m := by unfold m;omega
  have rp : 0<(m:ℝ) := by positivity
  refine ⟨fun n _ => range (Nat.nthRoot m n),?_,?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    intro j
    rw [card_range]
    have l : 1≤ Nat.nthRoot m n := (Nat.le_nthRoot_iff pm.ne').mpr (by simpa using hn)
    exact (Nat.pow_le_pow_right l (Nat.le_succ _)).trans
      ((Nat.le_nthRoot_iff pm.ne').mp le_rfl)
  filter_upwards [a (1/m) (by positivity),l.eventually (eventually_gt_atTop 0)] with i hi hp
  rw [mem_range,←Nat.succ_le_iff,Nat.le_nthRoot_iff pm.ne']
  unfold rate at hi
  suffices (((x i + 1 : ℕ) : ℝ)^m) ≤ (N i : ℝ) by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow]
  simpa only [one_div,mul_inv_cancel_left₀ rp.ne'] using mul_le_mul_of_nonneg_left hi rp.le

#print axioms low
end
end SigmaLookup

/-! Control the numerator and denominator separately using the rational logarithmic height. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

lemma rate_top (l : Tendsto N u atTop) : Tendsto (rate N) u atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp l)

lemma height_log (x : ℚ) : height x=Real.log (↑(max x.num.natAbs x.den) : ℝ) := by
  rw [height_eq,Height.logHeight₁_eq_log_mulHeight₁,Rat.mulHeight₁_eq_max,
    Module.finrank_self,Nat.cast_one,div_one]

lemma bounded (x : ℚ) {t : ℕ} (h : t≤ max x.num.natAbs x.den) :
    Real.log ((t+1:ℕ):ℝ) ≤ Real.log 2 + height x := by
  let d := max x.num.natAbs x.den
  have p : 0< d := lt_of_lt_of_le x.den_pos (le_max_right ..)
  rw [height_log,←Real.log_mul (by norm_num) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact_mod_cast (show t+1≤2*d by change t≤ d at h;omega)

lemma reduced (l : Tendsto N u atTop) (c : ℕ → J) {x : ℕ → ℚ}
    (h : Tiny u (rate N) (fun i => height (x i))) {t : ℕ → ℕ}
    (b : ∀ i,t i≤ max (x i).num.natAbs (x i).den) :
    Small u N c t :=
  low c l (((Tiny.const (rate_top l) (Real.log 2)).add h).mono
    (.of_forall fun i => bounded (x i) (b i)))

#print axioms rate_top
#print axioms height_log
#print axioms bounded
#print axioms reduced
end
end SigmaLookup

/-! Reading the two signed parts of the numerator and the positive denominator suffices. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

lemma rational (l : Tendsto N u atTop) (c : ℕ → J) {x : ℕ → ℚ}
    (h : Tiny u (rate N) (fun i => height (x i))) : Small u N c x := by
  have p := reduced l c h (t := fun i => (x i).num.toNat)
    (fun i => le_trans (by omega) (le_max_left ..))
  have m := reduced l c h (t := fun i => (-(x i).num).toNat)
    (fun i => le_trans (by omega) (le_max_left ..))
  have d := reduced l c h (t := fun i => (x i).den) (fun _ => le_max_right ..)
  apply (((p.pair m).pair d).map
    (fun t => (((t.1.1:ℤ) - (t.1.2:ℤ):ℤ):ℚ)/(t.2:ℚ))).congr
  refine .of_forall fun i => ?_
  dsimp
  rw [show ((x i).num.toNat:ℤ) - ((-(x i).num).toNat:ℤ)=(x i).num by omega]
  exact Rat.num_div_den _

def readOn (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) (x : U u) := Small u N c x.rep

lemma read_mk {x : ℕ → ℚ} :
    readOn u N c (liftQ u x) ↔ Small u N c x :=
  ⟨fun h => Small.congr h (eventually_rep_mk u x),fun h => h.congr
    (Filter.EventuallyEq.symm (eventually_rep_mk u x))⟩

#print axioms rational
#print axioms read_mk
end
end SigmaLookup

/-! Field generated by all information obtainable with a fixed label and an additional subpower list. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

abbrev Base {u : Ultrafilter ℕ} {N : ℕ → ℕ} (l : Tendsto N u atTop) := little (rate_top l)

def lookup (l : Tendsto N u atTop) (c : ℕ → J) : IntermediateField (Base l) (U u) where
  carrier := {x | readOn u N c x}
  algebraMap_mem' := fun x => rational l c (mem_little.mp x.property)
  mul_mem' := by
    intro x y hx hy
    change readOn u N c (x*y)
    rw [←mk_rep x,←mk_rep y,←map_mul]
    exact read_mk.mpr ((Small.pair hx hy).map fun t => t.1*t.2)
  add_mem' := by
    intro x y hx hy
    change readOn u N c (x+y)
    rw [←mk_rep x,←mk_rep y,←map_add]
    exact read_mk.mpr ((Small.pair hx hy).map fun t => t.1+t.2)
  inv_mem' := by
    intro x hx
    change readOn u N c x⁻¹
    rw [←mk_rep x,←mk_inv]
    exact read_mk.mpr (Small.map hx Inv.inv)

lemma mem_lookup {l : Tendsto N u atTop} {x : U u} : x∈lookup l c ↔ Small u N c x.rep :=
  Iff.rfl

lemma on_label (l : Tendsto N u atTop) (c : ℕ → J) (z : ℕ → J → ℚ) :
    liftQ u (fun i => z (N i) (c i)) ∈ lookup l c :=
  read_mk.mpr (table u N c z)

#print axioms lookup
#print axioms mem_lookup
#print axioms on_label
end
end SigmaLookup

/-! An algebraically independent tuple over the label field keeps linear independence of algebraic functions over the small-height field. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

variable {l : Tendsto N u atTop} {I T : Type} {z : T → U u} {x : I → U u}

lemma base_closed {y : U u} (a : IsAlgebraic (Base l) y) :
    ∃ p : Base l, algebraMap (Base l) (U u) p=y := by
  obtain ⟨P,hp,e⟩ := a
  rw [Polynomial.aeval_def,←Polynomial.eval_map] at e
  have m := little_closed (rate_top l) (algebraMap (Base l) (U u)) (fun t => t.property)
    P hp e
  exact ⟨⟨y,m⟩,rfl⟩

theorem transport [Fintype I] (a : AlgebraicIndependent (lookup l c) z)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin (Base l) (Set.range z)) (x i))
    (v : LinearIndependent (Base l) x) :
    LinearIndependent (lookup l c) x := by
  have j := IntermediateField.AlgebraicDisjoint.of_ai a le_rfl
  apply j.li_of_li_alg _ (fun i => IntermediateField.mem_acl.mpr (h i))
  rw [Fintype.linearIndependent_iff]
  intro b e i
  choose p hp using fun t => base_closed (l := l) (mem_algebraicClosure_iff.mp (b t).property.2)
  have k : ∑ t,p t • x t=0 := by
    refine Eq.trans (sum_congr rfl fun t _ => ?_) e
    rw [Algebra.smul_def,hp]
    rfl
  apply Subtype.ext
  rw [←hp,Fintype.linearIndependent_iff.mp v _ k i,map_zero]
  rfl

#print axioms base_closed
#print axioms transport
end
end SigmaLookup

/-! A nonzero rational relation chosen after seeing only the label descends to the ultraproduct. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

lemma dependence [Fintype I] (l : Tendsto N u atTop) (c : ℕ → J)
    (y : ℕ → I → ℚ) (v : ℕ → J → I → ℚ)
    (ne : ∀ᶠ i in u, v (N i) (c i)≠0)
    (eq : ∀ᶠ i in u, ∑ t,v (N i) (c i) t*y i t=0) :
    ¬LinearIndependent (lookup l c) (fun t => liftQ u (fun i => y i t)) := by
  let p := fun t i => v (N i) (c i) t
  let b : I → lookup l c := fun t => ⟨liftQ u (p t),on_label l c (fun n j => v n j t)⟩
  have h : ∑ t,b t • liftQ u (fun i => y i t)=0 := by
    change ∑ t,liftQ u (p t)*liftQ u (fun i => y i t)=0
    simp_rw [←map_mul]
    rw [←map_sum]
    apply mk_eq_zero.mpr
    filter_upwards [eq] with i hi
    rw [Finset.sum_apply]
    exact hi
  intro li
  have z (t : I) : ∀ᶠ i in u,p t i=0 := by
    apply mk_eq_zero.mp
    exact congrArg (fun a : lookup l c => (a : U u)) (Fintype.linearIndependent_iff.mp li b h t)
  exact (ne.and (eventually_all.mpr z)).exists.elim (fun i w => w.1 (funext w.2))

#print axioms dependence
end
end SigmaLookup

/-! A cover by few proper subspaces produces a nonzero relation on the lookup field of a short label. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

def Short (k : ℕ) (u : Ultrafilter ℕ) (N : ℕ → ℕ) (c : ℕ → J) :=
  ∃ C : ℕ → Finset J,(∀ᶠ n in atTop,(C n).card^k≤ n) ∧ ∀ᶠ i in u,c i∈C (N i)

lemma row_relation (V : Plane (Fin r)) :
    ∃ b : Fin r → ℚ,(∃ p,Relations V r p) → b≠0 ∧
      ∀ x∈V, ∑ i,b i*x i=0 := by
  by_cases h : ∃ p,Relations V r p
  · obtain ⟨p,e⟩ := h
    obtain ⟨u,v,ne,q⟩ := e id
    refine ⟨fun i => ((u i:ℕ):ℚ)-((v i:ℕ):ℚ), fun _ => ⟨?_,q⟩⟩
    intro z
    apply ne
    funext i
    apply Fin.ext
    have w := congrFun z i
    simp only [Pi.zero_apply,sub_eq_zero] at w
    exact_mod_cast w
  exact ⟨0,fun e => (h e).elim⟩

lemma from_cover (l : Tendsto N u atTop) {S : ℕ → Finset (Plane (Fin r))}
    (sm : ∀ᶠ n in atTop, SmallCover r k n (S n))
    (y : ℕ → Fin r → ℚ) (h : ∀ᶠ i in u,∃ V∈S (N i),y i∈V) :
    ∃ j : ℕ → Plane (Fin r),Short k u N j ∧
      ¬LinearIndependent (lookup l j) (fun t => liftQ u (fun i => y i t)) := by
  choose j e using fun i => (show ∃ V : Plane (Fin r),(∃ W∈S (N i),y i∈W) → V∈S (N i) ∧ y i∈V from
      by by_cases a : ∃ W∈S (N i),y i∈W
         · obtain ⟨V,v,w⟩ := a
           exact ⟨V,fun _ => ⟨v,w⟩⟩
         exact ⟨⊥,fun t => (a t).elim⟩)
  have pick := h.mono (fun i a => e i a)
  refine ⟨j,⟨S,sm.mono fun _ hn => hn.1,pick.mono fun _ hi => hi.1⟩,?_⟩
  choose b hb using row_relation (r := r)
  have aux : ∀ᶠ i in u, b (j i)≠0 ∧ ∑ t,b (j i) t*y i t=0 := by
    filter_upwards [pick,l.eventually sm] with i hi p
    obtain ⟨_,s,_,_,q⟩ := p.2 _ hi.1
    have z := hb _ ⟨s,q⟩
    exact ⟨z.1,z.2 _ hi.2⟩
  exact dependence l j y (fun _ => b) (aux.mono fun _ a => a.1) (aux.mono fun _ a => a.2)

#print axioms row_relation
#print axioms from_cover
end
end SigmaLookup

/-! Convert a common polynomial obstruction on bounded integer coordinates to a linear relation over a small family of labels. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

theorem linear (l : Tendsto N u atTop) (k : ℕ) (mp : 0< m)
    (y : ℕ → Fin (limit d k m) → ℤ)
    (box : ∀ᶠ i in u,Box (N i^m) (y i))
    (P : MvPolynomial (Fin d) ℚ) (ne : P≠0)
    (h : ∀ᶠ i in u,∀ e : Fin d → Fin (limit d k m),
      MvPolynomial.eval (SigmaLinear.rational (y i) ∘ e) P=0) :
    ∃ j : ℕ → Plane (Fin (limit d k m)),Short k u N j ∧
      ¬LinearIndependent (lookup l j) (fun t => liftQ u (fun i => (y i t:ℚ))) := by
  obtain ⟨T,cov⟩ := cover (I := Fin (limit d k m)) k mp P ne
  choose S a b using fun n => cov (max n T) (le_max_right _ _)
  refine from_cover l (S := S) ?_ (fun i => SigmaLinear.rational (y i)) ?_
  · filter_upwards [eventually_ge_atTop T] with n hn
    simpa only [max_eq_left hn] using a n
  filter_upwards [box,h,l.eventually (eventually_ge_atTop T)] with i hi g t
  exact b (N i) (y i) (by rwa [max_eq_left t]) g

#print axioms linear
end
end SigmaLookup

/-! The differentials of a tuple drawn from a fixed field, after a common rescaling, have at most one extra independent direction. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

open KaehlerDifferential

lemma scaled_dep {E : Type} [Field E] [CharZero E] {W : Submodule E Ω[E⁄ℚ]}
    [FiniteDimensional E W] (w : Module.finrank E W≤ d) (p : E)
    (x : Fin (d+2) → E) (h : ∀ i,D ℚ E (x i)∈W) :
    ¬AlgebraicIndependent ℚ (fun i => p*x i) := by
  intro a
  let V := W ⊔ Submodule.span E {D ℚ E p}
  have ex (i) : D ℚ E (p*x i) ∈ V := by
    rw [Derivation.leibniz]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (h i)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (Submodule.subset_span rfl)))
  let v : Fin (d+2) → V := fun i => ⟨_,ex i⟩
  have b : LinearIndependent E v :=
    LinearIndependent.of_comp V.subtype (ai_iff_li_differential.mp a)
  have upper := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span E {D ℚ E p})
  have small : Module.finrank E (Submodule.span E {D ℚ E p})≤1 := by
    simpa using finrank_span_le_card (R := E) ({D ℚ E p} : Set Ω[E⁄ℚ])
  have card := b.fintype_card_le_finrank
  rw [Fintype.card_fin] at card
  unfold V at card
  omega

#print axioms scaled_dep
end
end SigmaLookup

/-! Turn dependence in the rational ultrafield into one moving-sample polynomial for every ordered subtuple. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

open MvPolynomial

lemma eval_transfer (u : Ultrafilter ℕ) (v : ℕ → I → ℚ) (P : MvPolynomial I ℚ) :
    aeval (fun j => liftQ u (fun i => v i j)) P = liftQ u (fun i => eval (v i) P) := by
  let f : I → ℕ → ℚ := fun j i => v i j
  have app (i : ℕ) : aeval f P i=eval (v i) P := by
    let π := Pi.evalRingHom (fun _ => ℚ) i
    have h := DFunLike.congr_fun (comp_aeval f π.toRatAlgHom) P
    rw [AlgHom.comp_apply,aeval_eq_eval] at h
    exact h
  rw [←funext app]
  exact (DFunLike.congr_fun (comp_aeval f (liftQ u).toRatAlgHom) P).symm

theorem uniform [Fintype I] (v : ℕ → I → ℚ)
    (a : ∀ e : Fin d → I, ¬ AlgebraicIndependent ℚ (fun j => liftQ u (fun i => v i (e j)))) :
    ∃ P : MvPolynomial (Fin d) ℚ,P≠0 ∧ ∀ᶠ i in u,∀ e : Fin d → I,eval (v i ∘ e) P=0 := by
  have w (e : Fin d → I) : ∃ P : MvPolynomial (Fin d) ℚ,P≠0 ∧
      ∀ᶠ i in u,eval (v i ∘ e) P=0 := by
    have m := a e
    rw [algebraicIndependent_iff] at m
    push Not at m
    obtain ⟨P,h,n⟩ := m
    exact ⟨P,n,mk_eq_zero.mp ((eval_transfer u (fun i => v i ∘ e) P).symm.trans h)⟩
  choose P n g using w
  refine ⟨∏ e,P e,prod_ne_zero_iff.mpr (fun e _ => n e),?_⟩
  filter_upwards [eventually_all.mpr g] with i hi
  intro e
  rw [map_prod]
  exact prod_eq_zero (mem_univ e) (hi e)

#print axioms eval_transfer
#print axioms uniform
end
end SigmaLookup

/-! A uniform bound on the length of independent lists under rescaling, given independence after short labels. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

open KaehlerDifferential
variable {z : T → U u} {W : Submodule (U u) Ω[(U u)⁄ℚ]}

def Generic (l : Tendsto N u atTop) (k : ℕ) (z : T → U u) :=
  ∀ {J : Type} (c : ℕ → J),Short k u N c → AlgebraicIndependent (lookup l c) z

def IntegralList (N : ℕ → ℕ) (m : ℕ) (x : I → U u) :=
  ∃ (p : U u) (y : ℕ → I → ℤ),p≠0 ∧
    (∀ t,p*x t=liftQ u (fun i => (y i t:ℚ))) ∧ ∀ᶠ i in u,Box (N i^m) (y i)

theorem bound [FiniteDimensional (U u) W] (a : Generic l k z) (mp : 0< m)
    (rank : Module.finrank (U u) W≤ d) (x : Fin (limit (d+2) k m) → U u)
    (f : ∀ i,D ℚ (U u) (x i)∈W)
    (h : ∀ i, IsAlgebraic (IntermediateField.adjoin (Base l) (Set.range z)) (x i))
    (v : IntegralList N m x) : ¬ LinearIndependent (Base l) x := by
  intro indep
  obtain ⟨p,y,np,e,b⟩ := v
  have dep (s : Fin (d+2) → Fin (limit (d+2) k m)) :
      ¬AlgebraicIndependent ℚ (fun j => liftQ u (fun i => (y i (s j):ℚ))) := by
    simp_rw [←e]
    exact scaled_dep rank p (x ∘ s) (fun j => f (s j))
  obtain ⟨P,n,r⟩ := uniform (fun i => SigmaLinear.rational (y i)) dep
  obtain ⟨c,hc,contra⟩ := linear l k mp y b P n r
  apply contra
  simp_rw [←e]
  exact (transport (a c hc) h indep).map' (LinearMap.mulLeft (lookup l c) p)
    (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ np))

#print axioms bound
end
end SigmaLookup

/-! Finite-dimensionality of all the algebraic functions in a family with bounded rescaled representatives and a finite differential span. -/

namespace SigmaLookup
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open SigmaVojta

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {J X Y : Type} {c : ℕ → J}
variable {f : ℕ → X} {g : ℕ → Y}

open SigmaLinear hiding rational
variable {I T : Type} {l : Tendsto N u atTop} {d k m r : ℕ}

open KaehlerDifferential
variable {z : T → U u} {W : Submodule (U u) Ω[(U u)⁄ℚ]}

theorem finite_span [FiniteDimensional (U u) W] (a : Generic l k z) (mp : 0< m)
    (S : Set (U u)) (f : ∀ x∈S,D ℚ (U u) x∈W)
    (h : ∀ x∈S, IsAlgebraic (IntermediateField.adjoin (Base l) (Set.range z)) x)
    (v : ∀ {I : Type} [Fintype I] (x : I → U u), (∀ i,x i∈S) → IntegralList N m x) :
    FiniteDimensional (Base l) (Submodule.span (Base l) S) := by
  obtain ⟨B,e,s,b⟩ := exists_linearIndependent (Base l) S
  rw [←s]
  apply Module.Finite.span_of_finite
  by_contra t
  have : Infinite B := Set.infinite_coe_iff.mpr t
  let d := Module.finrank (U u) W
  let ι : Fin (limit (d+2) k m) → B := fun i => Infinite.natEmbedding B i.val
  have inj : Function.Injective ι := (Infinite.natEmbedding B).injective.comp Fin.val_injective
  have hit (i) : (ι i).val∈S := e (ι i).property
  exact bound a mp (le_refl d) (Subtype.val ∘ ι) (fun i => f _ (hit i))
    (fun i => h _ (hit i)) (v _ hit) (b.comp _ inj)

#print axioms finite_span
end
end SigmaLookup
