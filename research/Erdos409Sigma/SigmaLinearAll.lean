import SigmaRankAll

/-! Choose a derivative that witnesses a simple root after specialization. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

abbrev Param (d : ℕ) := MvPolynomial (Fin d) ℤ
abbrev Family (d : ℕ) := Polynomial (Param d)
def spec (Q : Family d) (w : Fin d → ℤ) := Q.map (eval w)
def value (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).eval x
def slope (Q : Family d) (w : Fin d → ℤ) (x : ℤ) := (spec Q w).derivative.eval x

def Simple (Q : Family d) (w : Fin d → ℤ) (x : ℤ) :=
  value Q w x=0 ∧ slope Q w x≠0

lemma derivatives (Q : Family d) :
    ∃ A : Finset (Family d), ∀ w x, spec Q w≠0 → value Q w x=0 →
      ∃ P∈A,Simple P w x := by
  induction h : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    by_cases hn : Q.natDegree=0
    · refine ⟨∅,?_⟩
      intro w x ne z
      have m : (spec Q w).natDegree=0 :=
        Nat.eq_zero_of_le_zero ((Polynomial.natDegree_map_le).trans_eq hn)
      have eq := Polynomial.eq_C_of_natDegree_eq_zero m
      unfold value at z
      rw [eq,Polynomial.eval_C] at z
      exact (ne (eq.trans (by rw [z,map_zero]))).elim
    obtain ⟨A,b⟩ := ih _ ((Polynomial.natDegree_derivative_lt hn).trans_eq h)
      Q.derivative rfl
    refine ⟨insert Q A,?_⟩
    intro w x ne z
    by_cases a : slope Q w x=0
    · have nz : (spec Q w).natDegree≠0 := by
        intro m
        have eq := Polynomial.eq_C_of_natDegree_eq_zero m
        unfold value at z
        rw [eq,Polynomial.eval_C] at z
        exact ne (eq.trans (by rw [z,map_zero]))
      have v : spec Q.derivative w=(spec Q w).derivative := (Polynomial.derivative_map ..).symm
      obtain ⟨P,pa,g⟩ := b w x (v ▸ (Polynomial.derivative_ne_zero.mpr nz))
        (by rw [value,v];exact a)
      exact ⟨P,mem_insert_of_mem pa,g⟩
    exact ⟨Q,mem_insert_self ..,z,a⟩

#print axioms derivatives
end
end SigmaLinear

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

/-! Specialization of the chosen equation and its derivative commutes with reduction. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def residue (Q : Family d) (u : Fin d → ZMod p) :=
  Q.map ((eval u).comp (MvPolynomial.map (Int.castRingHom (ZMod p))))

variable {w : Fin d → ℤ} {u : Fin d → ZMod p} {x : ℤ} {v : ZMod p}
lemma reduce_spec (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) :
    (spec Q w).map (Int.castRingHom (ZMod p))=residue Q u := by
  rw [spec,Polynomial.map_map,residue]
  congr 1
  apply RingHom.ext
  intro f
  have e : Int.castRingHom (ZMod p) ∘ w=u := funext h
  rw [RingHom.comp_apply,map_eval,e]
  rfl

lemma reduce_pair (Q : Family d) (h : ∀ i,(w i:ZMod p)=u i) (s : (x:ZMod p)=v) :
    (value Q w x:ZMod p)=(residue Q u).eval v ∧
    (slope Q w x:ZMod p)=(residue Q u).derivative.eval v := by
  rw [←reduce_spec Q h,←s,Polynomial.derivative_map]
  exact ⟨(Polynomial.eval_map_apply (p:=spec Q w) (Int.castRingHom (ZMod p)) x).symm,
    (Polynomial.eval_map_apply (p:=(spec Q w).derivative) (Int.castRingHom (ZMod p)) x).symm⟩

lemma newton (P : Polynomial ℤ) (u x c : ℤ) (y : P.eval x=0)
    (j : (p:ℤ) ∣ 1-c*P.derivative.eval x)
    (h : (p:ℤ)^(t+1) ∣ u-x) :
    (p:ℤ)^(t+1+1) ∣ u-c*P.eval u-x := by
  obtain ⟨b,e⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add x (u-x)
  rw [y,add_zero,add_sub_cancel] at e
  have v : (p:ℤ)∣u-x := (dvd_pow_self (p:ℤ) (Nat.succ_ne_zero _)).trans h
  have k : (p:ℤ)∣(1-c*P.derivative.eval x)-c*b*(u-x) :=
    dvd_sub j (dvd_mul_of_dvd_right v _)
  rw [pow_succ,←e]
  convert mul_dvd_mul h k using 1
  ring

#print axioms reduce_spec
#print axioms reduce_pair
#print axioms newton
end
end SigmaLinear

/-! Uniform Newton approximation on a residue class without divisions in the approximating polynomial. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

theorem lift [Fact p.Prime] (Q : Family d) (u : Fin d → ZMod p) (v : ZMod p)
    (nv : (residue Q u).derivative.eval v≠0) (t : ℕ) :
    ∃ F : Param d, ∀ (w : Fin d → ℤ) (x : ℤ), (∀ i,(w i:ZMod p)=u i) →
      (x:ZMod p)=v → value Q w x=0 → (p:ℤ)^(t+1) ∣ eval w F-x := by
  induction t with
  | zero =>
    obtain ⟨c,h⟩ := ZMod.intCast_surjective v
    refine ⟨C c,fun w x _ e _ => ?_⟩
    rw [Nat.zero_add,pow_one,eval_C,←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,e,sub_self]
  | succ t ih =>
    obtain ⟨F,f⟩ := ih
    obtain ⟨c,h⟩ := ZMod.intCast_surjective ((residue Q u).derivative.eval v)⁻¹
    refine ⟨F-C c*Q.eval F,?_⟩
    intro w x a b z
    rw [map_sub,map_mul,eval_C,←Polynomial.eval_map_apply]
    apply newton (spec Q w) _ x c z _ (f w x a b z)
    rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_one,Int.cast_mul,h,
      show (((spec Q w).derivative.eval x:ℤ):ZMod p)=(residue Q u).derivative.eval v from
        (reduce_pair Q a b).2,inv_mul_cancel₀ nv,sub_self]

#print axioms lift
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

def Box (m : ℕ) (x : I → ℤ) := ∀ i,|x i|≤(m:ℤ)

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

/-! A polynomial bound for the nonzero derivatives used to choose the modulus. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

lemma add_cost {u v : ℤ} (e : 1< m) (a : u.natAbs≤ m^r) (b : v.natAbs≤ m^t) :
    (u+v).natAbs≤ m^(max r t+1) := by
  rw [pow_succ]
  have p := a.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_left _ t))
  have q := b.trans (Nat.pow_le_pow_right (by omega : 0< m) (le_max_right r _))
  exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add p q).trans
    (by rw [←mul_two];exact Nat.mul_le_mul_left _ e))

lemma box_abs {w : I → ℤ} (b : Box m w) (i : I) : (w i).natAbs≤ m := by
  rw [←Int.ofNat_le,Int.natCast_natAbs]
  exact b i

lemma param_cost (F : Param d) :
    ∃ k : ℕ, ∀ {m w}, 1< m → Box m w → (eval w F).natAbs≤ m^k := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs,?_⟩
    intro m w g _
    rw [eval_C]
    exact (Nat.lt_pow_self g).le
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w h l
    rw [map_add]
    exact add_cost h (t h l) (u h l)
  | mul_X f i ih =>
    obtain ⟨a,t⟩ := ih
    refine ⟨a+1,?_⟩
    intro m w h l
    rw [map_mul,eval_X,Int.natAbs_mul,pow_succ]
    exact Nat.mul_le_mul (t h l) (box_abs l _)

lemma value_cost (Q : Family d) :
    ∃ k : ℕ, ∀ {m w x}, 1< m → Box m w → |x|≤(m:ℤ) → (value Q w x).natAbs≤ m^k := by
  induction Q using Polynomial.induction_on' with
  | add f g ih jh =>
    obtain ⟨a,t⟩ := ih
    obtain ⟨b,u⟩ := jh
    refine ⟨max a b+1,?_⟩
    intro m w x h l r
    simp only [value,spec,Polynomial.map_add,Polynomial.eval_add]
    exact add_cost h (t h l r) (u h l r)
  | monomial n f =>
    obtain ⟨a,t⟩ := param_cost f
    refine ⟨a+n,?_⟩
    intro m w x h l r
    have v : x.natAbs≤ m := by rwa [←Int.ofNat_le,Int.natCast_natAbs]
    rw [value,spec,Polynomial.map_monomial,Polynomial.eval_monomial,Int.natAbs_mul,
      Int.natAbs_pow,pow_add]
    exact Nat.mul_le_mul (t h l) (Nat.pow_le_pow_left v _)

lemma slope_cost (A : Finset (Family d)) :
    ∃ k : ℕ, ∀ {m w x Q}, Q∈A → 1< m → Box m w → |x|≤(m:ℤ) →
      (slope Q w x).natAbs≤ m^k := by
  choose k g using fun Q : Family d => value_cost Q.derivative
  refine ⟨A.sup k,?_⟩
  intro m w x Q h e b u
  rw [slope,spec,Polynomial.derivative_map]
  exact (g Q e b u).trans (Nat.pow_le_pow_right (by omega) (le_sup h))

#print axioms add_cost
#print axioms box_abs
#print axioms param_cost
#print axioms value_cost
#print axioms slope_cost
end
end SigmaLinear

/-! A short list of candidate primes suffices even when a point is singular after some reductions. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Batch (s : Finset ℕ) (b k : ℕ) :=
  s.card=k ∧ ∀ p∈s, p.Prime ∧ b< p ∧ p≤2^k*b

lemma batch (k : ℕ) (hp : 0< b) : ∃ s : Finset ℕ, Batch s b k := by
  induction k with
  | zero => exact ⟨∅,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨s,c,g⟩ := ih
    obtain ⟨p,u,e,y⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*b) (by positivity)
    have ne : p∉s := fun h => (not_le.mpr e) (g p h).2.2
    have q : 2^(k+1)*b=2*(2^k*b) := by rw [pow_succ];ring
    refine ⟨insert p s,(card_insert_of_notMem ne).trans (congrArg Nat.succ c),?_⟩
    intro a l
    rw [q]
    rcases mem_insert.mp l with rfl|h
    · exact ⟨u,(Nat.le_mul_of_pos_left _ (by positivity : 0<2^k)).trans_lt e,y⟩
    obtain ⟨z,v,f⟩ := g a h
    exact ⟨z,v,f.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

lemma prime_divisors (s : Finset ℕ)
    (h : ∀ p∈s,p.Prime) (v : ∀ p∈s,p∣n) : (∏ p∈s,p)∣n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    rw [prod_insert ne]
    have g : ∀ q∈s,q.Prime := fun q y => h q (mem_insert_of_mem y)
    have co : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right fun q y =>
      (Nat.coprime_primes (h p (mem_insert_self ..)) (g q y)).mpr
        (fun e => ne (e ▸ y))
    exact co.mul_dvd_of_dvd_of_dvd (v p (mem_insert_self ..))
      (ih g fun q y => v q (mem_insert_of_mem y))

lemma avoid {s : Finset ℕ} (t : Batch s b (k+1)) (g : 1< b) (u : 0< n) (l : n≤ b^k) :
    ∃ p∈s,¬p∣n := by
  by_contra! bad
  have h := Nat.le_of_dvd u (prime_divisors s (fun p a => (t.2 p a).1) bad)
  have z := prod_le_prod (s:=s) (f:=fun _ => b) (g:=fun p => p)
    (fun p a => (t.2 p a).2.1.le)
  rw [prod_const,t.1] at z
  exact not_lt_of_ge (z.trans (h.trans l)) (Nat.pow_lt_pow_right g (Nat.lt_succ_self _))

#print axioms batch
#print axioms prime_divisors
#print axioms avoid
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

/-! Cover all simultaneous differences in a prime chain by the same short list of rational subspaces. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

open SigmaRank

def sample (e : I → Difference k) (q u : ℕ → ℕ) : I → ℤ :=
  fun i => (readAt q u (e i).1:ℤ)-readAt q u (e i).2

abbrev bound (a : ℕ) := limit 6 a 5

theorem runs [Fintype I] (e : I → Difference k) (a : ℕ) :
    ∃ T : ℕ,∀ n≥ T,∃ S : Finset (Plane I),SmallCover (bound a) a n S ∧
      ∀ q u : ℕ → ℕ,Run k n q u → ∃ V∈S,rational (sample e q u)∈V := by
  obtain ⟨P,j,g⟩ := six k
  obtain ⟨T,hT⟩ := cover (I:=I) a (by decide : 0<5) P j
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨S,z,r⟩ := hT n hn
  refine ⟨S,z,?_⟩
  intro q u t
  apply r
  · intro i
    have x := read_le t (e i).1
    have y := read_le t (e i).2
    rw [sample,abs_le]
    omega
  intro f
  exact g n q u t (e ∘ f)

theorem all_coordinates (k a : ℕ) :
    ∃ T : ℕ,∀ n≥ T,∃ S : Finset (Plane (Difference k)),SmallCover (bound a) a n S ∧
      ∀ q u : ℕ → ℕ,Run k n q u →
      ∃ V∈S,(fun i => (readAt q u i.1:ℚ)-readAt q u i.2)∈V := by
  obtain ⟨T,v⟩ := runs (k:=k) id a
  refine ⟨T,?_⟩
  intro n hn
  obtain ⟨S,z,y⟩ := v n hn
  refine ⟨S,z,?_⟩
  intro q u r
  have eq : rational (sample (k:=k) id q u)=
      fun i => (readAt q u i.1:ℚ)-readAt q u i.2 := by
    funext i
    simp only [rational,sample,id_eq,Int.cast_sub,Int.cast_natCast]
  rw [←eq]
  exact y q u r

#print axioms runs
#print axioms all_coordinates
end
end SigmaLinear

/-! A uniform cover of the signed difference vectors in the quintic prime boxes. -/

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

open SigmaRank

def differences (k : ℕ) (a q : ℕ → ℕ) : Fin k × Bool → ℤ := fun j =>
  if j.2 then (a (j.1.val+1):ℤ)-a j.1 else (q (j.1.val+1):ℤ)-q j.1

def tag (k : ℕ) : Fin k × Bool → Difference (k+1) :=
  fun ⟨i,b⟩ => if b then (.cofactor i.succ,.cofactor i.castSucc)
    else (.base i.succ,.base i.castSucc)

lemma tag_sample (k : ℕ) (a q : ℕ → ℕ) :
    sample (tag k) q a=differences k a q := by
  funext i
  rcases i with ⟨j,_|_⟩ <;> rfl

theorem quintic (k h : ℕ) :
    ∃ T : ℕ,∀ N≥ T,∃ S : Finset (Plane (Fin k × Bool)), SmallCover (bound h) h N S ∧
    ∀ a q : ℕ → ℕ,
    (∀ i≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
      a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
    (∀ i< k+1, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    ∃ V∈S,rational (differences k a q)∈V := by
  obtain ⟨T,g⟩ := runs (tag k) h
  refine ⟨max 256 T,?_⟩
  intro N t
  obtain ⟨S,z,r⟩ := g N (le_of_max_le_right t)
  refine ⟨S,z,?_⟩
  intro a q box step
  have run : Run (k+1) N q a := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro i hi
    obtain ⟨pa,pq,ne,_,_,_,low,cap⟩ := box i hi.le
    obtain ⟨pb,py,_,_,_,_,high,_⟩ := box (i+1) hi
    refine ⟨le_of_max_le_left t,pq,pa,py,pb.pos,ne.symm,low,high,cap,?_⟩
    apply Nat.add_right_cancel (m:=1)
    rw [step i hi]
    unfold nextVal
    ring
  rw [←tag_sample]
  exact r q a run

#print axioms tag_sample
#print axioms quintic
end
end SigmaLinear
