import Mathlib

/-! Clear one denominator and specialize the parameter outside finitely many values. -/

namespace SigmaGridCurve
noncomputable section
open Finset
open scoped Classical

variable {I : Type}
open MvPolynomial

theorem integral (P : MvPolynomial I ℚ) (h : P≠0) :
    ∃ Q : (MvPolynomial I ℤ), Q≠0 ∧ ∀ x : I → ℤ, eval (fun i => (x i:ℚ)) P=0 → eval x Q=0 := by
  let M := (nonZeroDivisors ℤ).map (C : ℤ →+* (MvPolynomial I ℤ))
  let : Algebra ((MvPolynomial I ℤ)) (MvPolynomial I ℚ) := algebraMvPolynomial
  let : IsLocalization M (MvPolynomial I ℚ) :=
    MvPolynomial.isLocalization (nonZeroDivisors ℤ) ℚ
  obtain ⟨⟨Q,c⟩,e⟩ := IsLocalization.surj M P
  refine ⟨Q,?_,?_⟩
  · intro v
    have u := (IsLocalization.map_units (MvPolynomial I ℚ) c).ne_zero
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

def test (P : MvPolynomial I ℤ) (w : I → ℕ) := eval (fun j => (w j : ℤ)) P

lemma fibre (P : MvPolynomial (Option I) ℤ) (np : P≠0) :
    ∃ M : ℕ, ∀ x> M, ∃ a : I → ℕ, test P (fun j => j.elim x a)≠0 := by
  let E := {x : ℕ | ∀ a : I → ℕ, test P (fun j => j.elim x a)=0}
  suffices E.Finite by
    obtain ⟨M,h⟩ := this.bddAbove
    refine ⟨M,fun x l => ?_⟩
    by_contra! bad
    exact (not_le_of_gt l) (h (show x∈E from bad))
  by_contra hi
  have inf : E.Infinite := hi
  let S (j : Option I) : Set ℤ :=
    j.elim (Nat.cast '' E) (fun _ => Set.range Nat.cast)
  have hs (j) : (S j).Infinite := by
    cases j with
    | none => exact inf.image Nat.cast_injective.injOn
    | some i => exact Set.infinite_range_of_injective Nat.cast_injective
  apply np
  apply MvPolynomial.funext_set S hs
  intro w hw
  obtain ⟨x,hx,h0⟩ := (show w none∈(Nat.cast '' E : Set ℤ) from hw none trivial)
  have every (j : I) : ∃ a : ℕ, (a:ℤ)=w (some j) := hw (some j) trivial
  choose t ht using every
  have eq : (fun j : Option I => ((j.elim x t:ℕ):ℤ))=w := by
    funext j
    cases j with
    | none => exact h0
    | some j => exact ht j
  rw [map_zero,←eq]
  exact hx t

#print axioms integral
#print axioms fibre
end
end SigmaGridCurve

/-! Any specialization that keeps two coordinates gives a uniform degree bound in both variables. -/

namespace SigmaGridCurve
noncomputable section
open Finset Polynomial
open scoped Classical

variable {I T : Type} {k x y n d m a b : ℕ}
variable {P Q : Polynomial (ℤ[X])} {F : MvPolynomial I ℤ}

def Small (d : ℕ) (P : Polynomial (ℤ[X])) :=
  P.natDegree ≤ d ∧ ∀ j, (P.coeff j).natDegree ≤ d

def Curve (n : ℕ) (P : Polynomial (ℤ[X])) := P≠0 ∧ P.natDegree< n ∧
  ∀ j, (P.coeff j).natDegree< n

def Hit (P : Polynomial (ℤ[X])) (x y : ℕ) := P.evalEval (x:ℤ) (y:ℤ)=0

lemma constant (z : ℤ) : Small 0 (C (C z)) := by
  refine ⟨(natDegree_C _).le,fun j => ?_⟩
  rw [coeff_C]
  split <;> simp

lemma plus (p : Small n P) (q : Small m Q) : Small (max n m) (P+Q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le_max p.1 q.1),fun j => ?_⟩
  rw [coeff_add]
  exact (natDegree_add_le ..).trans (max_le_max (p.2 _) (q.2 _))

lemma timesC (p : Small n P) (R : ℤ[X]) (l : R.natDegree≤1) :
    Small (n+1) (P*C R) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 ((natDegree_C _).le.trans (by decide))),?_⟩
  intro j
  rw [coeff_mul_C]
  exact natDegree_mul_le.trans (Nat.add_le_add (p.2 _) l)

lemma timesX (p : Small n P) : Small (n+1) (P*X) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add p.1 natDegree_X.le),?_⟩
  rintro (_|j)
  · simp
  rw [coeff_mul_X]
  exact (p.2 _).trans (Nat.le_succ _)

abbrev Atom := ℕ ⊕ Bool

def bind (x y : ℕ) : Atom → ℕ := Sum.elim id (fun b => if b then y else x)

def symbol : Atom → Polynomial (ℤ[X]) := Sum.elim (fun t => C (C (t:ℤ))) (fun b => if b then X else C X)

lemma times (p : Small n P) (t : Atom) : Small (n+1) (P*symbol t) := by
  rcases t with z | (_|_)
  · exact timesC p _ ((natDegree_C _).le.trans (by decide))
  · exact timesC p _ natDegree_X.le
  exact timesX p

lemma value (x y : ℕ) (t : Atom) : (symbol t).evalEval (x:ℤ) (y:ℤ)=(bind x y t:ℤ) := by
  rcases t with z | (_|_) <;> simp [symbol,bind]
  rw [evalEval_C,eval_X]

#print axioms constant
#print axioms plus
#print axioms timesC
#print axioms timesX
#print axioms times
#print axioms value
end
end SigmaGridCurve

/-! Each two-variable specialization that has a nonzero sample gives a genuine moving curve. -/

namespace SigmaGridCurve
noncomputable section
open Finset Polynomial
open scoped Classical

variable {I T : Type} {k x y n d m a b : ℕ}
variable {P Q : Polynomial (ℤ[X])} {F : MvPolynomial I ℤ}

def Width (F : MvPolynomial I ℤ) (n : ℕ) :=
  ∀ w : I → Atom, ∃ P : Polynomial (ℤ[X]), Small n P ∧
    ∀ x y : ℕ, P.evalEval (x:ℤ) (y:ℤ) = test F (bind x y ∘ w)

lemma width (F : MvPolynomial I ℤ) : ∃ n, Width F n := by
  induction F using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0,fun w => ⟨C (C z),constant z,?_⟩⟩
    intro x y
    rw [test,MvPolynomial.eval_C,evalEval_C,eval_C]
  | add f g h k =>
    obtain ⟨d,h⟩ := h
    obtain ⟨e,k⟩ := k
    refine ⟨max d e,fun w => ?_⟩
    obtain ⟨P,p,hp⟩ := h w
    obtain ⟨Q,q,hq⟩ := k w
    refine ⟨P+Q,plus p q,fun x y => ?_⟩
    rw [evalEval_add,hp,hq]
    exact (map_add _ _ _).symm
  | mul_X f i h =>
    obtain ⟨d,h⟩ := h
    refine ⟨d+1,fun w => ?_⟩
    obtain ⟨P,p,hp⟩ := h w
    refine ⟨P*symbol (w i),times p _,fun x y => ?_⟩
    rw [evalEval_mul,hp,value,test,test,map_mul,MvPolynomial.eval_X]
    rfl

lemma Width.use (h : Width F n) (w : I → Atom) (z : test F (bind x y ∘ w)≠0) :
    ∃ P, Curve (n+2) P ∧ ∀ u v, test F (bind u v ∘ w)=0 → Hit P u v := by
  obtain ⟨P,p,t⟩ := h w
  have ne : P≠0 := by intro e;apply z;rw [←t,e,evalEval_zero]
  exact ⟨P,⟨ne,by have := p.1;omega,fun j => by have := p.2 j;omega⟩,
    fun u v q => (t u v).trans q⟩

lemma line (a n : ℕ) :
    ∃ P, Curve (n+2) P ∧ ∀ b, Hit P a b := by
  let Y : ℤ[X] := X-C (a:ℤ)
  have u : Y.natDegree=1 := natDegree_X_sub_C _
  have e : C Y≠(0 : Polynomial (ℤ[X])) := C_ne_zero.mpr
    (fun h => by rw [h,natDegree_zero] at u;omega)
  refine ⟨C Y,⟨e,by rw [natDegree_C];omega,?_⟩,?_⟩
  · intro j
    rw [coeff_C]
    split
    · omega
    rw [natDegree_zero];omega
  intro b
  rw [Hit,evalEval_C,show Y=X-C (a:ℤ) from rfl,eval_sub,eval_X,eval_C,sub_self]

#print axioms width
#print axioms Width.use
#print axioms line
end
end SigmaGridCurve

/-! Vary one indexed pair while leaving the parameter and every other pair fixed. -/

namespace SigmaGridCurve
noncomputable section
open Finset Polynomial
open scoped Classical

variable {I : Type} {i j : I} {D x a n d : ℕ} {S : Finset ℕ} {u v : ℕ → ℕ}
variable {P : Polynomial (ℤ[X])}

abbrev Slot (I : Type) := Lex (I ⊕ I)

def left (i : I) : Slot I := toLex (Sum.inl i)
def right (i : I) : Slot I := toLex (Sum.inr i)

abbrev Law (I : Type) := MvPolynomial (Option (Slot I)) ℤ

def fill (x : ℕ) (p : I → ℕ × ℕ) (j : Option (Slot I)) : ℕ :=
  j.elim x (fun l => Sum.elim (fun t => (p t).1) (fun t => (p t).2) (ofLex l))

def holds (F : Law I) (x : ℕ) (p : I → ℕ × ℕ) := test F (fill x p)

lemma available (F : Law I) (z : F≠0) :
    ∃ M : ℕ, ∀ x> M, ∃ p, holds F x p≠0 := by
  obtain ⟨M,h⟩ := fibre F z
  refine ⟨M,fun x l => ?_⟩
  obtain ⟨a,v⟩ := h x l
  let p (i : I) := (a (left i),a (right i))
  refine ⟨p,?_⟩
  have e : fill x p=fun j => j.elim x a := by
    funext j
    rcases j with _|l
    · rfl
    obtain ⟨t,rfl⟩ := (toLex : I ⊕ I ≃ Slot I).surjective l
    cases t <;> rfl
  rwa [holds,e]

variable [DecidableEq I] {F : Law I} {p : I → ℕ × ℕ}

def fix (x : ℕ) (p : I → ℕ × ℕ) (i : I) (j : Option (Slot I)) : Atom :=
  j.elim (.inl x) (fun l =>
    Sum.elim (fun t => if t=i then .inr false else .inl (p t).1)
      (fun t => if t=i then .inr true else .inl (p t).2) (ofLex l))

lemma specialize (x : ℕ) (p : I → ℕ × ℕ) (i : I) (a b : ℕ) :
    bind a b ∘ fix x p i=fill x (Function.update p i (a,b)) := by
  funext j
  rcases j with _|l
  · rfl
  obtain ⟨t,rfl⟩ := (toLex : I ⊕ I ≃ Slot I).surjective l
  rcases t with t|t <;> by_cases h : t=i <;>
    simp [bind,fix,fill,h]

lemma slice (h : Width F n) (z : holds F x p≠0) (i : I) :
    ∃ Q, Curve (n+2) Q ∧ ∀ a b, holds F x (Function.update p i (a,b))=0 → Hit Q a b := by
  have e : test F (bind (p i).1 (p i).2 ∘ fix x p i)≠0 := by
    simpa only [specialize,Prod.mk.eta,Function.update_eq_self] using
      (show test F (fill x p)≠0 from z)
  obtain ⟨Q,q,g⟩ := h.use _ e
  exact ⟨Q,q,fun a b h => g a b (by rw [specialize];exact h)⟩

#print axioms available
#print axioms specialize
#print axioms slice
end
end SigmaGridCurve

/-! Patch the pairs independently using a sufficiently rich set of points. -/

namespace SigmaGridCurve
noncomputable section
open Finset Polynomial
open scoped Classical

variable {I : Type} {i j : I} {D x a n d : ℕ} {S : Finset ℕ} {u v : ℕ → ℕ}
variable {P : Polynomial (ℤ[X])}
variable [DecidableEq I] {F : Law I} {p : I → ℕ × ℕ}

lemma patch (h : Width F n) (z : holds F x p≠0)
    (rich : ∀ Q, Curve (n+2) Q → ∃ t∈S, ¬Hit Q (u t) (v t))
    (J : Finset I) (hi : i∉J) :
    ∃ r : I → ℕ × ℕ, holds F x r≠0 ∧ r i=p i ∧ ∀ j∈J, ∃ t∈S, r j=(u t,v t) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨p,z,rfl,by simp⟩
  | @insert j J hj ih =>
    rw [mem_insert,not_or] at hi
    obtain ⟨r,hr,e,g⟩ := ih hi.2
    obtain ⟨Q,hQ,k⟩ := slice h hr j
    obtain ⟨t,ht,ht'⟩ := rich Q hQ
    refine ⟨Function.update r j (u t,v t),fun w => ht' (k _ _ w),?_,?_⟩
    · rwa [Function.update_of_ne hi.1]
    intro l hl
    rcases mem_insert.mp hl with rfl|h'
    · exact ⟨t,ht,Function.update_self ..⟩
    rw [Function.update_of_ne (show l≠j by rintro rfl; contradiction)]
    exact g l h'

lemma after [Fintype I] (h : Width F n) (z : holds F x p≠0) (ha : a∈S)
    (e : p i=(u a,v a))
    (all : ∀ t : I → ℕ, (∀ j, t j∈S) → (∀ j,j≠i → t i< t j) →
      holds F x (fun j => (u (t j),v (t j)))=0) :
    ∃ Y, Curve (n+2) Y ∧ ∀ t∈S, a< t → Hit Y (u t) (v t) := by
  by_contra! bad
  have rich (Q) (q : Curve (n+2) Q) : ∃ t∈S.filter (a<·), ¬Hit Q (u t) (v t) := by
    obtain ⟨t,g,r,b⟩ := bad Q q
    exact ⟨t,mem_filter.mpr ⟨g,r⟩,b⟩
  obtain ⟨r,w,er,gr⟩ := patch h z rich (univ.erase i) (notMem_erase i _)
  have vals (j : I) : ∃ t∈S, (j=i → t=a) ∧ (j≠i → a< t) ∧ r j=(u t,v t) := by
    by_cases d : j=i
    · subst j
      exact ⟨a,ha,by simp,by simp,er.trans e⟩
    obtain ⟨t,g,eq⟩ := gr j (mem_erase.mpr ⟨d,mem_univ _⟩)
    obtain ⟨ht,lt⟩ := mem_filter.mp g
    exact ⟨t,ht,fun s => (d s).elim,fun _ => lt,eq⟩
  choose t ht gt using vals
  have b := all t ht fun j d => (gt i).1 rfl ▸ (gt j).2.1 d
  rw [←show r=(fun j => (u (t j),v (t j))) from funext (fun j => (gt j).2.2)] at b
  exact w b

#print axioms patch
#print axioms after
end
end SigmaGridCurve

/-! Cover an ordered grid by three plane curves. Only the anchor has to be strictly smaller than the remaining indices. -/

namespace SigmaGridCurve
noncomputable section
open Finset Polynomial
open scoped Classical

variable {I : Type} {i j : I} {D x a n d : ℕ} {S : Finset ℕ} {u v : ℕ → ℕ}
variable {P : Polynomial (ℤ[X])}
variable [DecidableEq I] {F : Law I} {p : I → ℕ × ℕ}

variable [Fintype I]

theorem grid (F : Law I) (np : F≠0) (i : I) :
    ∃ n L : ℕ, ∀ x> L, ∀ (S : Finset ℕ) (u v : ℕ → ℕ),
    (∀ t : I → ℕ, (∀ j, t j∈S) → (∀ j,j≠i → t i< t j) →
      holds F x (fun j => (u (t j),v (t j)))=0) →
    ∃ D : Finset (Polynomial (ℤ[X])), D.card≤3 ∧ (∀ Y∈D, Curve n Y) ∧
      ∀ t∈S, ∃ Y∈D, Hit Y (u t) (v t) := by
  obtain ⟨n,h⟩ := width F
  obtain ⟨L,f⟩ := available F np
  refine ⟨n+2,L,?_⟩
  intro x hx S u v all
  obtain ⟨p,hp⟩ := f x hx
  obtain ⟨Q,q,g⟩ := slice h hp i
  let E := S.filter fun t => ¬Hit Q (u t) (v t)
  by_cases he : E.Nonempty
  · let a := E.min' he
    have ha := mem_filter.mp (show a∈E from min'_mem E he)
    have z : holds F x (Function.update p i (u a,v a))≠0 := fun w => ha.2 (g _ _ w)
    obtain ⟨Y,y,b⟩ := after h z ha.1 (Function.update_self ..) all
    obtain ⟨T,t,s⟩ := line (u a) n
    refine ⟨{Q,T,Y}, ?_,?_,?_⟩
    · have h1 := card_insert_le Q {T,Y}
      have h2 := card_insert_le T {Y}
      rw [card_singleton] at h2
      omega
    · simp [q,t,y]
    intro j hj
    rcases lt_trichotomy j a with l|rfl|l
    · refine ⟨Q,by simp,?_⟩
      by_contra bad
      exact l.not_ge (min'_le E j (mem_filter.mpr ⟨hj,bad⟩))
    · exact ⟨T,by simp,s _⟩
    · exact ⟨Y,by simp,b j hj l⟩
  refine ⟨{Q},by simp,by simp [q],fun j hj => ⟨Q,by simp,?_⟩⟩
  by_contra bad
  exact he ⟨j,mem_filter.mpr ⟨hj,bad⟩⟩

omit [DecidableEq I] in
lemma product (w : Slot I → ℕ) :
    ∏ j, w j=(∏ i,w (left i))*(∏ i,w (right i)) := by
  rw [Fintype.prod_equiv (ofLex : Slot I ≃ I ⊕ I) w (fun j => w (toLex j))
    (fun _ => rfl),Fintype.prod_sum_type]
  rfl

#print axioms grid
#print axioms product
end
end SigmaGridCurve
