import SigmaMovingAll

/-! A quadratic at a preimage of the next double zero. Write the translated input cofactor as L t² + K t + H. Its slope is controlled by the cyclotomic factor. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {L K H U V M s D t w m : ℚ}

structure Contact (K H s D : ℚ) : Prop where
  norm : D=s^2+3/4
  value : (H+1)*D=1
  slope : K*D+2*s*(H+1)=0

lemma Contact.pos (c : Contact K H s D) : 3/4≤ D := by
  rw [c.norm]
  nlinarith [sq_nonneg s]

lemma Contact.height (c : Contact K H s D) : H≤ 1/3 := by
  have d := c.pos
  apply le_of_mul_le_mul_right _ (show 0< D by linarith)
  linarith [c.value]

lemma Contact.derive (c : Contact K H s D) : K*D^2= -2*s := by
  linear_combination D*c.slope - 2*s*c.value

lemma Contact.square (c : Contact K H s D) : 3*s^2≤ D^2 := by
  rw [c.norm]
  nlinarith [sq_nonneg (s^2-3/4)]

lemma Contact.loss (c : Contact K H s D) : -(2/3)≤ s*K := by
  have p : 0< D := by linarith [c.pos]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  rw [mul_assoc s K,c.derive]
  nlinarith [c.square]

lemma Contact.bound (c : Contact K H s D) : K^2≤ 3 := by
  have p : 0< D := by linarith [c.pos]
  have e : K^2*D^2≤ 4/3 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    rw [mul_assoc,←sq,(show K^2*(D^2)^2=(K*D^2)^2 by ring),c.derive]
    nlinarith [c.square]
  have g : 9/16≤ D^2 := by nlinarith [c.pos]
  nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg K)]

#print axioms Contact.pos
#print axioms Contact.height
#print axioms Contact.derive
#print axioms Contact.square
#print axioms Contact.loss
#print axioms Contact.bound
end
end SigmaTurning

/-! The difference between the two vertex values has a definite sign, even for a downward parabola, provided the input cofactor ever reaches three. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {L K H U V M s D t w m : ℚ}

def quadEval (L K H t : ℚ) := L*t^2 + K*t + H
def vertex (L K H : ℚ) := H - K^2/(4*L)

lemma Contact.lead (c : Contact K H s D) (p : 3≤ quadEval L K H t) :
    -(4/9)< L := by
  unfold quadEval at p
  by_contra! h
  nlinarith [c.bound,c.height,sq_nonneg (8*t-9*K),
    mul_le_mul_of_nonneg_right h (sq_nonneg t)]

lemma Contact.change (c : Contact K H s D) (e : L≠0) :
    vertex L (2*s*L+K) (L*D+2*s*K+(H+1)) =
      vertex L K H + 3*L/4+s*K+1 := by
  rw [c.norm]
  unfold vertex
  field_simp
  ring

theorem Contact.rise (c : Contact K H s D) (e : L≠0) (p : 3≤ quadEval L K H t) :
    vertex L K H < vertex L (2*s*L+K) (L*D+2*s*K+(H+1)) := by
  rw [c.change e]
  linarith [c.lead p,c.loss]

lemma vertex_translate (L K H w : ℚ) (e : L≠0) :
    vertex L (2*L*w+K) (quadEval L K H w)=vertex L K H := by
  unfold vertex quadEval
  field_simp
  ring

lemma vertex_scale (M U V m : ℚ) (e : M≠0) (p : m≠0) :
    vertex (M*m^4) (U*m^3) (V*m^2)=vertex M U V*m^2 := by
  unfold vertex
  field_simp

#print axioms Contact.lead
#print axioms Contact.change
#print axioms Contact.rise
#print axioms vertex_translate
#print axioms vertex_scale
end
end SigmaTurning

/-! Matching the five coefficients after translating the next base to its zero yields contact and the scaled output parabola. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {L K H U V M s D t w m : ℚ}

lemma zero_four (a b c d e : ℚ)
    (h : ∀ x : ℚ,a*x^4+b*x^3+c*x^2+d*x+e=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have u := h 0
  have v := h 1
  have w := h (-1)
  have j := h 2
  have k := h (-2)
  norm_num at u v w j k
  exact ⟨by linarith,by linarith,by linarith,by linarith,u⟩

lemma compare (e : D=s^2+3/4)
    (h : ∀ x : ℚ,(quadEval L K H x+1)*(x^2+2*s*x+D)-1 =
      quadEval M U V (m*x)*(m*x)^2) :
    Contact K H s D ∧ L=M*m^4 ∧ 2*s*L+K=U*m^3 ∧ L*D+2*s*K+(H+1)=V*m^2 := by
  have p : ∀ x : ℚ,(L-M*m^4)*x^4+(2*s*L+K-U*m^3)*x^3+
      (L*D+2*s*K+(H+1)-V*m^2)*x^2+(K*D+2*s*(H+1))*x+((H+1)*D-1)=0 := by
    intro x
    have f := h x
    unfold quadEval at f
    linear_combination f
  obtain ⟨a,b,c,d,f⟩ := zero_four _ _ _ _ _ p
  exact ⟨⟨e,sub_eq_zero.mp f,d⟩,sub_eq_zero.mp a,sub_eq_zero.mp b,sub_eq_zero.mp c⟩

#print axioms zero_four
#print axioms compare
end
end SigmaTurning

/-! Compare parabolas by vertex value divided by the square root of the absolute leading coefficient. Working with the change of scale keeps the comparison rational. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}

def peak (P : ℚ[X]) := vertex (P.coeff 2) (P.coeff 1) (P.coeff 0)

def Before (P Q : ℚ[X]) : Prop :=
  P.coeff 2≠0 ∧ ∃ m : ℚ,m≠0 ∧ P.coeff 2=Q.coeff 2*m^4 ∧ peak P< peak Q*m^2

theorem Before.trans (a : Before P Q) (b : Before Q R) : Before P R := by
  obtain ⟨u,m,g,e,h⟩ := a
  obtain ⟨_,n,k,l,d⟩ := b
  refine ⟨u,n*m,mul_ne_zero k g,?_,?_⟩
  · rw [e,l,mul_pow,mul_assoc]
  rw [mul_pow,←mul_assoc]
  exact h.trans (mul_lt_mul_of_pos_right d (sq_pos_of_ne_zero g))

theorem Before.irrefl (a : Before P P) : False := by
  obtain ⟨u,m,_,e,h⟩ := a
  have j : (1:ℚ)=m^4 := mul_left_cancel₀ u ((mul_one _).trans e)
  have k : m^2=1 := by nlinarith [sq_nonneg m]
  rw [k,mul_one] at h
  exact lt_irrefl _ h

lemma expansion (e : P.natDegree=2) (x : ℚ) :
    P.eval x=quadEval (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  have w : P.natDegree<3 := by omega
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' w]
  simp [sum_range_succ,quadEval]
  ring

lemma translate (e : P.natDegree=2) (w x : ℚ) :
    P.eval (w+x)=quadEval (P.coeff 2) (2*P.coeff 2*w+P.coeff 1) (P.eval w) x := by
  rw [expansion e,expansion e]
  unfold quadEval
  ring

#print axioms Before.trans
#print axioms Before.irrefl
#print axioms expansion
#print axioms translate
end
end SigmaTurning

/-! Any identity between two quadratic cofactor graphs, with affine transport of the bases and one cofactor at least three, moves strictly forward in the order. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}

def nextVal (P : ℚ[X]) (x : ℚ) := (P.eval x+1)*(x^2+x+1)-1
def state (Q : ℚ[X]) (y : ℚ) := Q.eval y*y^2

lemma nz (e : P.natDegree=2) : P.coeff 2≠0 := by
  rw [←e]
  exact leadingCoeff_ne_zero.mpr (by intro w;simp [w] at e)

lemma shifted (p : P.natDegree=2) (q : Q.natDegree=2)
    (a : 3≤ P.eval z) (g : m≠0)
    (e : ∀ x : ℚ,nextVal P (w+x)=state Q (m*x)) : Before P Q := by
  have v (x : ℚ) := e x
  unfold nextVal state at v
  have u (x : ℚ) : (w+x)^2+(w+x)+1=x^2+2*(w+1/2)*x+((w+1/2)^2+3/4) := by ring
  simp only [translate p,expansion q,u] at v
  obtain ⟨c,b,t,r⟩ := compare rfl v
  refine ⟨nz p,m,g,b,?_⟩
  have h := (translate p w (z-w)).symm
  rw [add_sub_cancel] at h
  have d := c.rise (nz p) (a.trans_eq h.symm)
  rw [t,r,b,vertex_scale _ _ _ _ (nz q) g] at d
  unfold peak
  rw [←vertex_translate _ _ _ w (nz p),←expansion p]
  rwa [b]

theorem increases (p : P.natDegree=2) (q : Q.natDegree=2)
    (a : 3≤ P.eval z) (g : m≠0) (e : ∀ x : ℚ,nextVal P x=state Q (m*x+y)) :
    Before P Q := by
  apply shifted (w:=-y/m) p q a g
  intro x
  rw [e,show m*(-y/m+x)+y=m*x by field_simp;ring]

#print axioms nz
#print axioms shifted
#print axioms increases
end
end SigmaTurning


/-! The moving curve estimate also applies to arbitrary rational coefficient arrays. Clear a common denominator once on the finite index set. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}

lemma clear {ι : Type} [Finite ι] (a : ι → ℚ) :
    ∃ b : ℚ,b≠0 ∧ ∃ g : ι → ℤ,∀ i,(g i : ℚ)=b*a i := by
  obtain ⟨b,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) a
  have w : (b.val:ℤ)≠0 := nonZeroDivisors.ne_zero b.property
  refine ⟨b.val,by exact_mod_cast w,?_⟩
  choose g k using (show ∀ i,∃ z : ℤ,algebraMap ℤ ℚ z=b.val • a i from h)
  exact ⟨g,fun i => by rw [←zsmul_eq_mul];exact k i⟩

lemma rational (a : Fin n × Fin n → ℚ) (p : a≠0)
    (g : ∀ z∈T,∑ i,(monoValue z i:ℚ)*a i=0) : OnCurve n T := by
  obtain ⟨b,u,c,h⟩ := clear a
  refine ⟨c,?_,?_⟩
  · intro d
    apply p
    ext i
    exact (mul_eq_zero.mp ((h i).symm.trans (by simp [d]))).resolve_left u
  intro z e
  rw [value_eq]
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←mul_zero b,←g z e,mul_sum]
  exact sum_congr rfl (fun i _ => by rw [h];ring)

#print axioms clear
#print axioms rational
end
end SigmaTurning

/-! Separated equations of bounded degree have a rectangular coefficient array. A nonconstant second polynomial ensures the array is nonzero. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}

def sep (n : ℕ) [NeZero n] (P Q : ℚ[X]) (i : Fin n × Fin n) :=
  (if i.2=0 then P.coeff i.1.val else 0)-(if i.1=0 then Q.coeff i.2.val else 0)

lemma nonzero [NeZero n] (q : Q.natDegree< n) (j : 0< Q.natDegree) :
    sep n P Q≠0 := by
  intro h
  have e : (⟨Q.natDegree,q⟩ : Fin n)≠0 := by
    intro g
    have := congrArg Fin.val g
    exact j.ne' this
  have w := congrFun h (0,⟨Q.natDegree,q⟩)
  have u : Q≠0 := by intro k;simp [k] at j
  simp [sep,e,coeff_natDegree,leadingCoeff_ne_zero.mpr u] at w

lemma evaluate (p : P.natDegree< n) (x : ℚ) :
    ∑ i : Fin n,x^i.val*P.coeff i.val=P.eval x := by
  rw [P.eval_eq_sum_range' p,Fin.sum_univ_eq_sum_range
    (fun i => x^i*P.coeff i) n]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

lemma sep_at [NeZero n] (p : P.natDegree< n) (q : Q.natDegree< n) (u : ℕ × ℕ) :
    ∑ i,(monoValue u i:ℚ)*sep n P Q i=P.eval (u.1:ℚ)-Q.eval (u.2:ℚ) := by
  simp only [sep,mul_sub,sum_sub_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm
    (s:=univ) (t:=univ) (f:=fun i j : Fin n =>
      (monoValue u (i,j):ℚ)*(if i=0 then Q.coeff j.val else 0))]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,monoValue,
    Int.cast_mul,Int.cast_pow,Int.cast_natCast,Fin.val_zero,pow_zero,one_mul,mul_one]
  rw [evaluate p,evaluate q]

lemma separated (p : P.natDegree< n) (q : Q.natDegree< n) (j : 0< Q.natDegree)
    (h : ∀ u∈T,P.eval (u.1:ℚ)=Q.eval (u.2:ℚ)) : OnCurve n T := by
  let _ : NeZero n := ⟨by omega⟩
  refine rational _ (nonzero (P:=P) q j) ?_
  intro u e
  rw [sep_at p q,h u e,sub_self]

#print axioms nonzero
#print axioms evaluate
#print axioms sep_at
#print axioms separated
end
end SigmaTurning

/-! A vertical branch gives boundedly many pairs. The same is true on a polynomial branch unless composition gives a polynomial identity. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}

def EqualAt (P Q : ℚ[X]) (z : ℕ × ℕ) := P.eval (z.1:ℚ)=Q.eval (z.2:ℚ)

lemma roots {ι : Type} (A : Finset ι) (F : ℚ[X]) (f : ι → ℚ)
    (p : F≠0) (h : ∀ z∈A,F.eval (f z)=0) (g : Set.InjOn f ↑A) :
    A.card≤ F.natDegree := by
  have e : A.card≤ F.roots.toFinset.card := by
    apply Finset.card_le_card_of_injOn f _ g
    exact fun z l => Multiset.mem_toFinset.mpr ((mem_roots p).mpr (h z l))
  exact e.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))

lemma vertical (j : 0< Q.natDegree) (v : ∀ z∈T,z.1=k) (h : ∀ z∈T,EqualAt P Q z) :
    T.card≤ Q.natDegree := by
  let F := Q-C (P.eval (k:ℚ))
  have p : F≠0 := by
    intro e
    have u := sub_eq_zero.mp e
    rw [u,natDegree_C] at j
    omega
  have b : F.natDegree≤ Q.natDegree :=
    (natDegree_sub_le _ _).trans (by simp)
  apply le_trans _ b
  apply roots T F (fun z => z.2) p
  · intro z e
    have g := h z e
    unfold EqualAt at g
    rw [v z e] at g
    simpa [F,sub_eq_zero] using g.symm
  intro a u b w l
  exact Prod.ext ((v a u).trans (v b w).symm) (Nat.cast_injective l)

lemma on_graph (j : P≠Q.comp R) (v : ∀ z∈T,Matches R z) (h : ∀ z∈T,EqualAt P Q z) :
    T.card≤ max P.natDegree (Q.natDegree*R.natDegree) := by
  have b := natDegree_sub_le P (Q.comp R)
  rw [natDegree_comp] at b
  apply le_trans _ b
  apply roots T _ (fun z => z.1) (sub_ne_zero.mpr j)
  · intro z e
    rw [eval_sub,eval_comp,v z e,sub_eq_zero]
    exact h z e
  intro a u b w l
  have i := v _ u
  have j := v _ w
  unfold Matches at i j
  change (a.1:ℚ)=b.1 at l
  rw [l,j] at i
  exact Prod.ext (Nat.cast_injective l) (Nat.cast_injective i.symm)

#print axioms roots
#print axioms vertical
#print axioms on_graph
end
end SigmaTurning

/-! Quantitative rigidity for equations P(x) = Q(y) in moving boxes. The degree alternatives depend only on the two widths. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}

lemma cut {a b : ℕ} (X Y : ℕ × ℕ → Prop) (e : ∀ z∈T,X z ∨ Y z)
    (f : ∀ U⊆T,(∀ z∈U,X z) → U.card≤ a)
    (g : ∀ U⊆T,(∀ z∈U,Y z) → U.card≤ b) : T.card≤ a+b := by
  rw [←card_filter_add_card_filter_not X]
  exact Nat.add_le_add (f _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2))
    (g _ (filter_subset _ _) (fun z h => (e z (mem_filter.mp h).1).resolve_left
      (mem_filter.mp h).2))

def penalty (n d : ℕ) := n*n+n*max n (n*d)

lemma small (p : P.natDegree< n) (q : Q.natDegree< n) (j : 0< Q.natDegree)
    (b : penalty n d≤ B) (g : ∀ z∈T,EqualAt P Q z)
    (a : ∀ z∈T,∀ R : ℚ[X],R.natDegree< d → Matches R z → P≠Q.comp R) (c : Cover n d B T) :
    T.card≤2*B^23 := by
  obtain ⟨V,F,S,v,f,r,s,h⟩ := c
  have u : T.card≤ penalty n d+B^23 := by
    apply cut (Covered V F) (·∈S) h
    · intro A i e
      unfold penalty
      apply cut (fun z => z.1∈V) (fun z => ∃ R∈F,Matches R z) e
      · intro U l w
        apply le_trans _ (Nat.mul_le_mul_right n v)
        apply SigmaArc.cover_count U V (fun z x => z.1=x) _ (fun z t => ⟨_,w _ t,rfl⟩)
        exact fun _ _ Z o y => (vertical j y (fun _ t => g _ (i (l (o t))))).trans q.le
      intro U l w
      apply le_trans _ (Nat.mul_le_mul_right _ f)
      apply SigmaArc.cover_count U F (fun z R => Matches R z) _ w
      intro R k Z o y
      rcases Z.eq_empty_or_nonempty with z|⟨x,z⟩
      · simp [z]
      exact (on_graph (a x (i (l (o z))) R (r _ k) (y x z)) y (fun _ t => g _ (i (l (o t))))).trans
        (max_le_max p.le (Nat.mul_le_mul q.le (r _ k).le))
    exact fun _ _ e => (card_le_card (fun _ i => e _ i)).trans s
  rw [two_mul]
  exact u.trans (Nat.add_le_add_right (b.trans (Nat.le_self_pow (by decide) _)) _)

theorem sparse (n : ℕ) (e : Width h d) :
    ∀ᶠ B : ℕ in atTop,∀ P Q : ℚ[X],P.natDegree< n → Q.natDegree< n →
      0< Q.natDegree → ∀ T : Finset (ℕ × ℕ),
      (∀ z∈T,Sizes B h z ∧ EqualAt P Q z) →
      (∀ z∈T,∀ R : ℚ[X],R.natDegree< d → Matches R z → P≠Q.comp R) → T.card≤2*B^23 := by
  filter_upwards [curve n e,eventually_ge_atTop (penalty n d)] with B k b
  intro P Q p q j T g a
  have w : ∀ z∈T,EqualAt P Q z := fun _ l => (g _ l).2
  exact small p q j b w a (k T (fun _ l => (g _ l).1) (separated p q j w))

#print axioms cut
#print axioms small
#print axioms sparse
end
end SigmaTurning

/-! A frame gives the two prime coordinates as polynomials in one parameter. Its state and its output have the same degree. Both orders of the two primes are allowed. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}

abbrev Frame := ℚ[X] × ℚ[X]

def total (f : Frame) := f.2.natDegree+2*f.1.natDegree
def start (f : Frame) := f.2*f.1^2
def finish (f : Frame) := (f.2+1)*(f.1^2+f.1+1)-1

def Model (f : Frame) : Prop :=
  (f.1=X ∧ (f.2.natDegree=2 ∨ f.2.natDegree=3)) ∨
  (f.2=X ∧ f.1.natDegree=2)

variable {f g : Frame}

lemma Model.positive (u : Model f) :
    0< f.1.natDegree ∧ 0< f.2.natDegree ∧ (total f=4 ∨ total f=5) := by
  unfold total
  rcases u with ⟨e,a|a⟩|⟨e,a⟩ <;> rw [e,a,natDegree_X] <;> decide

lemma Model.four (u : Model f) (e : total f=4) : f.1=X ∧ f.2.natDegree=2 := by
  unfold total at e
  rcases u with ⟨p,a|a⟩|⟨p,a⟩
  · exact ⟨p,a⟩
  · rw [p,a,natDegree_X] at e
    omega
  rw [p,a,natDegree_X] at e
  omega

lemma nz_polynomial (e : 0< P.natDegree) : P≠0 := by
  intro h
  simp [h] at e

lemma Model.start_degree (u : Model f) : (start f).natDegree=total f := by
  obtain ⟨p,q,_⟩ := u.positive
  rw [start,natDegree_mul (nz_polynomial q) (pow_ne_zero 2 (nz_polynomial p)),natDegree_pow]
  rfl

lemma Model.finish_degree (u : Model f) : (finish f).natDegree=total f := by
  obtain ⟨p,q,_⟩ := u.positive
  have c : (f.1^2+f.1+1).natDegree=2*f.1.natDegree := by
    have k : f.1.natDegree< (f.1^2).natDegree := by rw [natDegree_pow];omega
    have w := natDegree_add_eq_left_of_natDegree_lt k
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_one,w];omega),w,natDegree_pow]
  have d : (f.2+1).natDegree=f.2.natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_one] using q)
  have a : ((f.2+1)*(f.1^2+f.1+1)).natDegree=total f := by
    rw [natDegree_mul (nz_polynomial (d.symm ▸ q)) (nz_polynomial (by rw [c];omega)),c,d]
    rfl
  rw [finish,sub_eq_add_neg,natDegree_add_eq_left_of_natDegree_lt _ ,a]
  rw [a,natDegree_neg,natDegree_one,total]
  omega

#print axioms Model.positive
#print axioms Model.four
#print axioms nz_polynomial
#print axioms Model.start_degree
#print axioms Model.finish_degree
end
end SigmaTurning

/-! Normalize the affine change of cofactor so the two linear factors are x and x minus one. Compare all six coefficients in the resulting polynomial Pell equation. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}

lemma zero_five (a b c d e f : ℚ)
    (h : ∀ x : ℚ,a*x^5+b*x^4+c*x^3+d*x^2+e*x+f=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have t := h 0
  have u := h 1
  have v := h (-1)
  have w := h 2
  have j := h (-2)
  have k := h 3
  norm_num at t u v w j k
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,t⟩

def Pell (l a b c p u v r : ℚ) :=
  ∀ x : ℚ,x*((quadEval a b c x)^2+3)-(x-1)*l*(quadEval p u v x)^2=r

lemma Pell.coefficients (h : Pell l a b c p u v r) :
    a^2=l*p^2 ∧ 2*a*b-l*(2*p*u-p^2)=0 ∧
    b^2+2*a*c-l*(u^2+2*p*v-2*p*u)=0 ∧
    2*b*c-l*(2*u*v-u^2-2*p*v)=0 ∧
    c^2+3-l*(v^2-2*u*v)=0 ∧ l*v^2=r := by
  have k : ∀ x : ℚ,(a^2-l*p^2)*x^5+(2*a*b-l*(2*p*u-p^2))*x^4+
      (b^2+2*a*c-l*(u^2+2*p*v-2*p*u))*x^3+(2*b*c-l*(2*u*v-u^2-2*p*v))*x^2+
      (c^2+3-l*(v^2-2*u*v))*x+(l*v^2-r)=0 := by
    intro x
    have e := h x
    unfold quadEval at e
    linear_combination e
  obtain ⟨h,i,j,k,t,w⟩ := zero_five _ _ _ _ _ _ k
  exact ⟨sub_eq_zero.mp h,i,j,k,t,sub_eq_zero.mp w⟩

#print axioms zero_five
#print axioms Pell.coefficients
end
end SigmaTurning

/-! The leading coefficient determines the scale of the second square. The remaining equations force a rational one-parameter normal form. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}

lemma Pell.normalize (h : Pell l a b c p u v r) (w : a≠0) :
    ∃ d e : ℚ,Pell 1 a b c a d e r := by
  have k := h.coefficients.1
  have n : p≠0 := by
    intro i
    rw [i] at k
    simp [w] at k
  have j : l=(a/p)^2 := by
    rw [div_pow,eq_div_iff (pow_ne_zero _ n)]
    exact k.symm
  refine ⟨a/p*u,a/p*v,?_⟩
  intro x
  have e : quadEval a (a/p*u) (a/p*v) x = (a/p)*quadEval p u v x := by
    unfold quadEval
    field_simp
  rw [e,mul_pow,←j]
  linear_combination h x

lemma Pell.normal (h : Pell 1 a b c a u v r) (w : a≠0) :
    b= -a-4*v ∧ c=a/8+3*v ∧ a*(16*v-a)=192 ∧ v^2=r := by
  obtain ⟨_,k,g,t,p,e⟩ := h.coefficients
  have i : b=u-a/2 := by
    apply mul_left_cancel₀ w
    linear_combination k/2
  rw [i] at g t
  have j : c=v-u/2-a/8 := by
    apply mul_left_cancel₀ w
    linear_combination g/2
  rw [j] at t
  have d : u= -a/2-4*v := by
    apply mul_left_cancel₀ w
    linear_combination 4*t
  rw [d] at i j p
  rw [j] at p
  refine ⟨by linarith,by linarith,?_,by linarith⟩
  linear_combination -64*p

#print axioms Pell.normalize
#print axioms Pell.normal
end
end SigmaTurning

/-! The Pell normal form forces the positive input polynomial to exceed twice the square of the original translated cofactor, uniformly in all coefficients. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}

lemma bound_scalar (ht : 24≤ t) (hr : 3≤ r) (e : x=t*r/4) :
    2*t^2*r≤12*(x^2-x)-4*r*x := by
  have w : 0≤ (3*t/4-1)*r-2*t-3 := by
    nlinarith [mul_nonneg (show 0≤3*t/4-1 by linarith) (sub_nonneg.mpr hr)]
  have j : 0≤ t*r*((3*t/4-1)*r-2*t-3) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) w
  rw [e]
  linarith only [j]

lemma bound_vertex (h : a*(16*v-a)=192) (g : v^2=r) (l : 24≤ t)
    (b : 3≤ r) (e : x=t*r/4) :
    2*t^2*r < v*quadEval a (-a-4*v) (a/8+3*v) x := by
  have j : 12≤ v*a := by nlinarith [sq_nonneg a]
  have k : 1≤ x := by nlinarith [mul_le_mul l b (by norm_num : (0:ℚ)≤3) (by linarith)]
  have u := mul_le_mul_of_nonneg_right j (show 0≤ x^2-x by nlinarith)
  apply (bound_scalar l b e).trans_lt
  unfold quadEval
  rw [←g]
  linarith only [u,j,sq_nonneg v]

theorem Pell.growth (h : Pell l a b c p u v r) (w : a≠0) (j : 24≤ t)
    (k : 3≤ r) (e : x=t*r/4) (z : 0< quadEval a b c x) :
    2*t^2< quadEval a b c x := by
  obtain ⟨d,y,g⟩ := h.normalize w
  obtain ⟨h₁,h₂,i,m⟩ := g.normal w
  have b' := bound_vertex i m j k e
  rw [←h₁,←h₂] at b'
  have o : 0< y*quadEval a b c x :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (by linarith)) b'
  have q : 0< y := pos_of_mul_pos_left o z.le
  have f : 1≤ y := by nlinarith
  apply lt_of_mul_lt_mul_left _ q.le
  exact lt_of_le_of_lt ((show y*(2*t^2)≤2*t^2*r by
    rw [mul_comm y]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))) b'

#print axioms bound_scalar
#print axioms bound_vertex
#print axioms Pell.growth
end
end SigmaTurning

/-! Rebase at the formal zero of the next cofactor. The scale is positive because four times the cyclotomic polynomial is a square plus three. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}

def ReverseEdge (P Q : ℚ[X]) (m y : ℚ) :=
  ∀ t : ℚ,(t+1)*((P.eval t)^2+P.eval t+1)-1=(m*t+y)*(Q.eval (m*t+y))^2

lemma ReverseEdge.scale (h : ReverseEdge P Q m y) (g : m≠0) :
    ∃ w r : ℚ,0< w ∧ 3≤ r ∧ w*r=4 ∧ m*(w-1)+y=0 := by
  let w := 1-y/m
  have t : m*(w-1)+y=0 := by unfold w;field_simp;ring
  have k := h (w-1)
  rw [t,zero_mul,sub_add_cancel] at k
  let r := (2*P.eval (w-1)+1)^2+3
  have j : 3≤ r := by unfold r;nlinarith [sq_nonneg (2*P.eval (w-1)+1)]
  have i : w*r=4 := by unfold r;linear_combination 4*k
  exact ⟨w,r,pos_of_mul_pos_left (i.symm ▸ (show (0:ℚ)<4 by norm_num)) (by linarith),
    j,i,t⟩

lemma ReverseEdge.normal (h : ReverseEdge P Q m y) (e : m*(w-1)+y=0)
    (o : 0< w) (i : w*r=4) (x : ℚ) :
    x*((2*P.eval (w*x-1)+1)^2+3)-
      (x-1)*(4*m)*(Q.eval (m*w*(x-1)))^2=r := by
  have t := h (w*x-1)
  rw [sub_add_cancel,show m*(w*x-1)+y=m*w*(x-1) by linear_combination e] at t
  apply mul_left_cancel₀ o.ne'
  linear_combination 4*t-i

lemma rebased (e : P.natDegree=2) (x u v : ℚ) :
    P.eval (u*x+v)=quadEval (P.coeff 2*u^2) ((2*P.coeff 2*v+P.coeff 1)*u)
      (P.eval v) x := by
  rw [add_comm,translate e]
  unfold quadEval
  ring

#print axioms ReverseEdge.scale
#print axioms ReverseEdge.normal
#print axioms rebased
end
end SigmaTurning

/-! Two quadratic base graphs linked by a full polynomial identity cannot meet the quintic box at a positive large cofactor. The argument needs no primality. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}

lemma input_quad (p : P.natDegree=2) (j : 0< w) :
    ∃ a b c : ℚ,a≠0 ∧ ∀ x : ℚ,2*P.eval (w*x-1)+1=quadEval a b c x := by
  refine ⟨2*(P.coeff 2*w^2),2*((2*P.coeff 2*(-1)+P.coeff 1)*w),
    2*P.eval (-1)+1,mul_ne_zero (by norm_num) (mul_ne_zero (nz p) (pow_ne_zero 2 j.ne')),?_⟩
  intro x
  rw [sub_eq_add_neg,rebased p]
  unfold quadEval
  ring

lemma output_quad (q : Q.natDegree=2) (m w : ℚ) :
    ∃ p u v : ℚ,∀ x : ℚ,Q.eval (m*w*(x-1))=quadEval p u v x := by
  refine ⟨Q.coeff 2*(m*w)^2,(2*Q.coeff 2*(-(m*w))+Q.coeff 1)*(m*w),Q.eval (-(m*w)),?_⟩
  intro x
  rw [mul_sub,mul_one,sub_eq_add_neg,rebased q]

theorem ReverseEdge.growth (p : P.natDegree=2) (q : Q.natDegree=2)
    (h : ReverseEdge P Q m y) (g : m≠0) (k : 23≤ t) (b : 0< P.eval t) :
    t^2< P.eval t := by
  obtain ⟨w,r,o,j,i,e⟩ := h.scale g
  obtain ⟨a,B,C,u,v⟩ := input_quad p o
  obtain ⟨A,U,V,f⟩ := output_quad q m w
  have d : Pell (4*m) a B C A U V r := by
    intro x
    rw [←v,←f]
    exact h.normal e o i x
  let x := (t+1)*r/4
  have z : 2*P.eval t+1=quadEval a B C x := by
    rw [←v,show w*x-1=t by unfold x;linear_combination (t+1)/4*i]
  have w' := d.growth u (by linarith : 24≤ t+1) j (rfl : x=_) (by rw [←z];linarith)
  rw [←z] at w'
  linarith

#print axioms input_quad
#print axioms output_quad
#print axioms ReverseEdge.growth
end
end SigmaTurning

/-! A polynomial correspondence carrying one sample must be affine. It preserves the state degree and is constrained by the vertex inequality in degree four. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}

def Link (f g : Frame) (x₀ x₁ : ℕ) :=
  ∃ R : ℚ[X],finish f=(start g).comp R ∧ Matches R (x₀,x₁)

lemma Link.line (u : Model f) (v : Model g) (h : Link f g x₀ x₁) :
    total f=total g ∧ ∃ m y : ℚ,m≠0 ∧ m*x₀+y=x₁ ∧
      ∀ x : ℚ,(finish f).eval x=(start g).eval (m*x+y) := by
  obtain ⟨R,e,k⟩ := h
  have d := congrArg natDegree e
  rw [u.finish_degree,natDegree_comp,v.start_degree] at d
  have w : total f=total g ∧ R.natDegree=1 := by
    rcases u.positive.2.2 with i|i <;> rcases v.positive.2.2 with j|j <;>
      rw [i,j] at d ⊢ <;> omega
  refine ⟨w.1,R.coeff 1,R.coeff 0,?_,?_,?_⟩
  · rw [←w.2]
    exact leadingCoeff_ne_zero.mpr (nz_polynomial (by omega))
  · unfold Matches at k
    rw [eq_X_add_C_of_natDegree_le_one w.2.le,eval_add,eval_mul,eval_X,eval_C,eval_C] at k
    exact k
  intro x
  conv_lhs =>
    rw [e,eval_comp,eq_X_add_C_of_natDegree_le_one w.2.le,eval_add,eval_mul,eval_X,eval_C,eval_C]

lemma Link.before (u : Model f) (v : Model g) (h : Link f g x₀ x₁)
    (p : total f=4) (z : 3≤ f.2.eval (x₀:ℚ)) : Before f.2 g.2 := by
  obtain ⟨d,m,y,t,_,l⟩ := h.line u v
  obtain ⟨b,a⟩ := u.four p
  obtain ⟨j,k⟩ := v.four (d.symm.trans p)
  apply increases (m:=m) (y:=y) a k z t
  intro x
  have w := l x
  simp only [finish,start,b,j,eval_sub,eval_add,eval_mul,eval_pow,eval_one,eval_X] at w
  exact w

#print axioms Link.line
#print axioms Link.before
end
end SigmaTurning

/-! In degree five at least one of two consecutive frames must be a cubic cofactor graph. Two reverse quadratic graphs would violate the size of the state. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}

def Cubic (f : Frame) := f.1=X ∧ f.2.natDegree=3
def Back (f : Frame) := f.2=X ∧ f.1.natDegree=2

lemma Model.five (u : Model f) (e : total f=5) : Cubic f ∨ Back f := by
  rcases u with ⟨t,d|d⟩|p
  · rw [total,t,d,natDegree_X] at e
    omega
  · exact .inl ⟨t,d⟩
  exact .inr p

theorem Link.cubic (u : Model f) (v : Model g) (h : Link f g x₀ x₁)
    (p : total f=5) (b : 23≤ x₀) (z : 0< f.1.eval (x₀:ℚ))
    (j : f.1.eval (x₀:ℚ)≤(x₀:ℚ)^2) : Cubic f ∨ Cubic g := by
  obtain ⟨d,m,y,t,_,l⟩ := h.line u v
  rcases u.five p with c|⟨a,i⟩
  · exact .inl c
  rcases v.five (d.symm.trans p) with c|⟨q,k⟩
  · exact .inr c
  have w : ReverseEdge f.1 g.1 m y := by
    intro x
    have e := l x
    simp only [finish,start,a,q,eval_sub,eval_add,eval_mul,eval_pow,eval_one,eval_X] at e
    exact e
  exact (not_lt.mpr j (w.growth i k t (by exact_mod_cast b) z)).elim

def Fifth (P : ℚ[X]) (a b : ℚ) :=
  ∃ c d e k : ℚ,∀ t : ℚ,P.eval t=a*t^5+b*t^4+c*t^3+d*t^2+e*t+k

lemma series_three (p : P.natDegree=3) (x : ℚ) :
    P.eval x=P.coeff 3*x^3+P.coeff 2*x^2+P.coeff 1*x+P.coeff 0 := by
  rw [eval_eq_sum_range' (by omega : P.natDegree<4)]
  simp [sum_range_succ]
  ring

#print axioms Model.five
#print axioms Link.cubic
#print axioms series_three
end
end SigmaTurning

/-! In both fifth-degree types the fourth coefficient grows by precisely the leading coefficient at every transition. Coefficients need not be bounded or positive. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}

def weight (f : Frame) := if f.1=X then f.2.coeff 3 else (f.1.coeff 2)^2

def fourth (f : Frame) := if f.1=X then f.2.coeff 2 else 2*f.1.coeff 2*f.1.coeff 1

def Leading (f : Frame) := weight f≠0 ∧ Fifth (start f) (weight f) (fourth f) ∧
  Fifth (finish f) (weight f) (fourth f+weight f)

lemma Cubic.leading (a : Cubic f) : Leading f := by
  obtain ⟨i,j⟩ := a
  have x : weight f=f.2.coeff 3 := by simp [weight,i]
  have y : fourth f=f.2.coeff 2 := by simp [fourth,i]
  rw [Leading,x,y]
  refine ⟨?_,⟨f.2.coeff 1,f.2.coeff 0,0,0,?_⟩,?_⟩
  · rw [←j]
    exact leadingCoeff_ne_zero.mpr (nz_polynomial (by omega))
  · intro t
    rw [start,i,eval_mul,eval_pow,eval_X,series_three j]
    ring
  refine ⟨f.2.coeff 3+f.2.coeff 2+f.2.coeff 1,
    f.2.coeff 2+f.2.coeff 1+f.2.coeff 0+1,
    f.2.coeff 1+f.2.coeff 0+1,f.2.coeff 0,?_⟩
  intro t
  simp only [finish,i,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_one,series_three j]
  ring

lemma Back.leading (a : Back f) : Leading f := by
  obtain ⟨i,j⟩ := a
  have z : f.1≠ X := by intro e;rw [e,natDegree_X] at j;omega
  have x : weight f=(f.1.coeff 2)^2 := by simp [weight,z]
  have y : fourth f=2*f.1.coeff 2*f.1.coeff 1 := by simp [fourth,z]
  rw [Leading,x,y]
  let u := f.1.coeff 2
  let v := f.1.coeff 1
  let w := f.1.coeff 0
  refine ⟨pow_ne_zero _ (nz j),⟨v^2+2*u*w,2*v*w,w^2,0,?_⟩,?_⟩
  · intro t
    rw [start,i,eval_mul,eval_pow,eval_X,expansion j]
    unfold u v w quadEval
    ring
  refine ⟨v^2+2*u*w+u+2*u*v,2*v*w+v+v^2+2*u*w+u,w^2+w+1+2*v*w+v,w^2+w,?_⟩
  intro t
  simp only [finish,i,eval_sub,eval_mul,eval_add,eval_pow,eval_X,eval_one,expansion j]
  unfold u v w quadEval
  ring

lemma Model.leading (a : Model f) (p : total f=5) : Leading f :=
  (a.five p).elim Cubic.leading Back.leading

#print axioms Cubic.leading
#print axioms Back.leading
#print axioms Model.leading
end
end SigmaTurning

/-! Compare the two highest coefficients after an arbitrary affine substitution. This determines the scaling factor and the drift of the centered variable. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}

set_option maxHeartbeats 800000 in
lemma Fifth.transport (h : Fifth P a b) (g : Fifth Q p u)
    (e : ∀ x : ℚ,P.eval x=Q.eval (m*x+y)) :
    a=p*m^5 ∧ b=5*p*m^4*y+u*m^4 := by
  obtain ⟨c,d,j,k,t⟩ := h
  obtain ⟨v,w,r,s,l⟩ := g
  have z : ∀ x : ℚ,(a-p*m^5)*x^5+(b-(5*p*m^4*y+u*m^4))*x^4+
      (c-(10*p*m^3*y^2+4*u*m^3*y+v*m^3))*x^3+
      (d-(10*p*m^2*y^3+6*u*m^2*y^2+3*v*m^2*y+w*m^2))*x^2+
      (j-(5*p*m*y^4+4*u*m*y^3+3*v*m*y^2+2*w*m*y+r*m))*x+
      (k-(p*y^5+u*y^4+v*y^3+w*y^2+r*y+s))=0 := by
    intro x
    have q := e x
    rw [t,l] at q
    linear_combination q
  obtain ⟨i,m,_⟩ := zero_five _ _ _ _ _ _ z
  exact ⟨sub_eq_zero.mp i,sub_eq_zero.mp m⟩

def center (f : Frame) := fourth f/(5*weight f)

lemma recenter (p : a≠0) (g : m≠0) (e : a=l*m^5)
    (w : b+a=5*l*m^4*y+u*m^4) (t : m*x+ y=z) :
    z + u/(5*l) = m*(x + b/(5*a)+1/5) := by
  have k : l≠0 := by intro d;rw [d,zero_mul] at e;exact p e
  rw [←t,e]
  rw [e] at w
  field_simp
  linarith only [w]

lemma Link.move (u : Model f) (v : Model g) (h : Link f g x₀ x₁)
    (p : total f=5) : ∃ m : ℚ,weight f=weight g*m^5 ∧
      (x₁:ℚ)+center g=m*((x₀:ℚ)+center f+1/5) := by
  obtain ⟨d,m,y,t,i,e⟩ := h.line u v
  obtain ⟨q,_,w⟩ := u.leading p
  obtain ⟨_,l,_⟩ := v.leading (d.symm.trans p)
  obtain ⟨a,b⟩ := w.transport l e
  exact ⟨m,a,recenter q t a b i⟩

#print axioms Fifth.transport
#print axioms recenter
#print axioms Link.move
end
end SigmaTurning

/-! A walk records a prime parameter for each frame. Only non-repetition of the frame and parameter together, and the lower bound three on the cofactor, are used here. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

structure Walk (F : ℕ → Frame) (Z : ℕ → ℕ) (L₀ : ℕ) : Prop where
  model : ∀ i≤ L₀,Model (F i)
  prime : ∀ i≤ L₀,(Z i).Prime
  cofactor : ∀ i≤ L₀,3≤ (F i).2.eval (Z i:ℚ)
  fresh : ∀ i j,i≤ L₀ → j≤ L₀ → F i=F j → Z i=Z j → i=j
  step : ∀ i< L₀,Link (F i) (F (i+1)) (Z i) (Z (i+1))

lemma Walk.part (h : Walk F Z L₀) (d : i+k≤ L₀) :
    Walk (fun j => F (i+j)) (fun j => Z (i+j)) k := by
  refine ⟨fun j l => h.model _ (by omega),fun j l => h.prime _ (by omega),
    fun j l => h.cofactor _ (by omega),?_,fun j l => h.step (i+j) (by omega)⟩
  intro a b o p t u
  exact Nat.add_left_cancel (h.fresh _ _ (by omega) (by omega) t u)

lemma Walk.degree (h : Walk F Z L₀) (j : i≤ L₀) : total (F 0)=total (F i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (ih (by omega)).trans
      ((h.step i j).line (h.model _ (by omega)) (h.model _ j)).1

lemma Walk.rises (h : Walk F Z L₀) (e : total (F 0)=4) (j : i< k) (w : k≤ L₀) :
    Before (F i).2 (F k).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have u := (h.step k w).before (h.model k (by omega)) (h.model _ w)
      ((h.degree (by omega : k≤ L₀)).symm.trans e) (h.cofactor _ (by omega))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ j) with l|rfl
    · exact (ih l (by omega)).trans u
    exact u

#print axioms Walk.part
#print axioms Walk.degree
#print axioms Walk.rises
end
end SigmaTurning

/-! Measure the accumulated drift in the units of a terminal frame whose fifth-degree coefficient is maximal in absolute value. Every step costs at most one fifth in those units. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

lemma smaller_weight (w : p≠0) (e : a=p*m^5) (u : |a|≤ |p|) : |m|≤1 := by
  have k := abs_pos.mpr w
  rw [e,abs_mul,abs_pow] at u
  have t : |m|^5≤ (1:ℚ)^5 :=
    le_of_mul_le_mul_left (by simpa only [one_pow,mul_one] using u) k
  exact (show Odd 5 by decide).strictMono_pow.le_iff_le.mp t

lemma advance (g : |m|≤1) (h : |z-u*y|≤(k:ℚ)/5) (e : u*y=m*(x+1/5)) :
    |z-m*x|≤((k:ℚ)+1)/5 := by
  rw [show z-m*x=(z-u*y)+m/5 by linear_combination e]
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (show (0:ℚ)<5 by norm_num)]
  linarith

lemma Walk.drift (h : Walk F Z L₀) (q : total (F 0)=5)
    (a : ∀ i≤ L₀,|weight (F i)|≤ |weight (F L₀)|) :
    ∃ m : ℚ,weight (F 0)=weight (F L₀)*m^5 ∧
      |((Z L₀:ℚ)+center (F L₀))-m*((Z 0:ℚ)+center (F 0))|≤(L₀:ℚ)/5 := by
  induction L₀ generalizing F Z with
  | zero => exact ⟨1,by simp,by simp⟩
  | succ k ih =>
    have j := h.part (i:=1) (k:=k) (by omega)
    have t := (h.degree (show 1≤ k+1 by omega)).symm.trans q
    have w := (h.model _ le_rfl).leading ((h.degree le_rfl).symm.trans q)
    obtain ⟨m,e,v⟩ := (h.step 0 (by omega)).move (h.model 0 (by omega))
      (h.model 1 (by omega)) q
    have l (i) (u : i≤ k) : |weight (F (1+i))|≤ |weight (F (1+k))| := by
      rw [Nat.add_comm 1 k]
      exact a _ (by omega)
    obtain ⟨b,c,d⟩ := ih j t l
    simp only [Nat.add_zero,Nat.add_comm 1 k] at c d
    have g : weight (F 0)=weight (F (k+1))*(b*m)^5 := by
      rw [e,c,mul_pow,mul_assoc]
    refine ⟨b*m,g,?_⟩
    rw [Nat.cast_succ]
    exact advance (smaller_weight w.1 g (a 0 (by omega))) d
      (by rw [v,mul_assoc])

#print axioms smaller_weight
#print axioms advance
#print axioms Walk.drift
end
end SigmaTurning

/-! Returning to an identical frame forces scaling by one, by injectivity of the fifth power. Quartic frames cannot return at all. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

lemma Walk.return_bound (h : Walk F Z L₀) (e : F 0=F L₀)
    (a : ∀ i≤ L₀,|weight (F i)|≤ |weight (F L₀)|) :
    |(Z L₀:ℚ)-Z 0|≤(L₀:ℚ)/5 := by
  rcases (h.model 0 (by omega)).positive.2.2 with k|k
  · rcases Nat.eq_zero_or_pos L₀ with t|t
    · simp [t]
    have b := h.rises k t le_rfl
    rw [e] at b
    exact b.irrefl.elim
  obtain ⟨m,b,d⟩ := h.drift k a
  have w := ((h.model 0 (by omega)).leading k).1
  rw [←e] at b d
  have g : m^5=(1:ℚ)^5 := mul_left_cancel₀ w (by simpa only [one_pow,mul_one] using b.symm)
  have t : m=1 := (show Odd 5 by decide).pow_inj.mp g
  simpa only [t,one_mul,add_sub_add_right_eq_sub] using d

theorem Walk.gap (h : Walk F Z L₀) (r : i≤ j) (u : j≤ L₀) (e : F i=F j)
    (a : ∀ t≤ L₀,|weight (F t)|≤ |weight (F j)|) :
    |(Z j:ℚ)-Z i|≤((j-i:ℕ):ℚ)/5 := by
  have v := h.part (i:=i) (k:=j-i) (by omega)
  have s : i+(j-i)=j := by omega
  have d := v.return_bound (by simpa only [Nat.add_zero,s] using e)
    (fun t l => by rw [s];exact a _ (by omega))
  rwa [Nat.add_zero,s] at d

def block (D₀ : ℕ) := (D₀+1).factorial
def band (D₀ p : ℕ) := (p-2)/block D₀

#print axioms Walk.return_bound
#print axioms Walk.gap
end
end SigmaTurning

/-! Prime numbers connected by gaps of size at most D stay in a single block of length (D+1) factorial. The shift by two handles the first block without a lower threshold. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

lemma block_pos (d : ℕ) : 0< block d := Nat.factorial_pos _

lemma band_bounds (d x : ℕ) (p : x.Prime) :
    band d x*block d+2≤ x ∧ x < (band d x+1)*block d+2 := by
  have u := p.two_le
  have j : band d x * block d ≤ x-2 := Nat.div_mul_le_self _ _
  have l : x-2< (band d x+1)*block d :=
    (Nat.div_lt_iff_lt_mul (block_pos d)).mp (Nat.lt_succ_self _)
  omega

lemma band_le {x y : ℕ} (p : x.Prime) (q : y.Prime) (b : y≤ x+D₀) :
    band D₀ y≤ band D₀ x := by
  by_contra! w
  have j := (band_bounds D₀ x p).2
  have k := (band_bounds D₀ y q).1
  have e := Nat.mul_le_mul_right (block D₀) w
  let t := (band D₀ x+1)*block D₀
  have l : 0< t := Nat.mul_pos (Nat.succ_pos _) (block_pos D₀)
  have g : t+2≤ y := (Nat.add_le_add_right e 2).trans k
  have r : y-t≤ D₀+1 := by unfold t;omega
  have a : y-t∣block D₀ := Nat.dvd_factorial (by omega) r
  have u : y-t∣t := dvd_mul_of_dvd_right a _
  have v : y-t∣y := by simpa only [Nat.sub_add_cancel (show t≤ y by omega)] using (dvd_add (dvd_refl (y-t)) u)
  rcases (Nat.dvd_prime q).mp v with z|z <;> omega

lemma same_band {x y : ℕ} (p : x.Prime) (q : y.Prime) (b : |(y:ℚ)-x|≤ (D₀:ℚ)) :
    band D₀ x=band D₀ y := by
  obtain ⟨l,r⟩ := abs_le.mp b
  have i : (x:ℚ)≤ y+D₀ := by linarith
  have j : (y:ℚ)≤ x+D₀ := by linarith
  exact le_antisymm (band_le q p (by exact_mod_cast i)) (band_le p q (by exact_mod_cast j))

#print axioms block_pos
#print axioms band_bounds
#print axioms band_le
#print axioms same_band
end
end SigmaTurning

/-! A sequence of prime parameters in one band has room for at most the block length many distinct values. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

lemma barrier (p : ∀ i≤ block D₀,(Z i).Prime)
    (u : ∀ i< block D₀, |(Z (i+1):ℚ)-Z i|≤ (D₀:ℚ))
    (e : ∀ i j,i≤ block D₀ → j≤ block D₀ → Z i=Z j → i=j) : False := by
  let a := band D₀ (Z 0)
  have v (i : ℕ) (j : i≤ block D₀) : band D₀ (Z i)=a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact (same_band (p _ (by omega)) (p _ j) (u i j)).symm.trans (ih (by omega))
  have t : (range (block D₀+1)).card ≤ (Ico (a*block D₀+2) ((a+1)*block D₀+2)).card := by
    apply card_le_card_of_injOn Z
    · intro i j
      have r : i≤ block D₀ := Nat.le_of_lt_succ (mem_range.mp j)
      have w := band_bounds D₀ _ (p _ r)
      rw [v i r] at w
      exact mem_Ico.mpr w
    intro i j k l h
    exact e i k (Nat.le_of_lt_succ (mem_range.mp j)) (Nat.le_of_lt_succ (mem_range.mp l)) h
  rw [card_range,Nat.card_Ico,add_mul,one_mul] at t
  omega

def spanBlocks (d : ℕ) := (block (2*d)+1)*d

lemma span_ge (d : ℕ) : d≤ spanBlocks d :=
  Nat.le_mul_of_pos_left d (Nat.succ_pos _)

#print axioms barrier
#print axioms span_ge
end
end SigmaTurning

/-! Choose one occurrence of a maximal frame in each consecutive block. The coefficient estimate bounds every gap between the selected primes, in either direction. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

lemma Walk.blocks (h : Walk F Z L₀) (d : spanBlocks D₀≤ L₀)
    (m : ∀ i≤ L₀,|weight (F i)|≤ |weight f|)
    (p : ∀ i≤ block (2*D₀),∃ j : ℕ,i*D₀≤ j ∧ j<(i+1)*D₀ ∧ F j=f) : False := by
  choose! t g e w using p
  have k (i : ℕ) (j : i≤ block (2*D₀)) : t i≤ L₀ :=
    (e i j).le.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ j)).trans d)
  have l (i j : ℕ) (a : i≤ block (2*D₀)) (b : j≤ block (2*D₀)) (r : i< j) :
      t i< t j := (e i a).trans_le ((Nat.mul_le_mul_right D₀ r).trans (g j b))
  apply barrier (D₀:=2*D₀) (Z:=fun i => Z (t i)) (fun i j => h.prime _ (k i j))
  · intro i a
    have b : i≤ block (2*D₀) := by omega
    have v := h.gap (l i (i+1) b a (Nat.lt_succ_self _)).le (k (i+1) a)
      ((w i b).trans (w (i+1) a).symm) (fun j y => by rw [w _ a];exact m j y)
    have x := e (i+1) a
    rw [add_mul,add_mul,one_mul] at x
    have y := g i b
    have z : t (i+1)-t i≤ 2*D₀ := by omega
    exact v.trans ((div_le_self (by positivity) (by norm_num)).trans (by exact_mod_cast z))
  intro i j a b u
  have c := h.fresh _ _ (k i a) (k j b) ((w _ a).trans (w _ b).symm) u
  exact le_antisymm (le_of_not_gt (fun e => (l _ _ b a e).ne c.symm))
    (le_of_not_gt (fun e => (l _ _ a b e).ne c))

#print axioms Walk.blocks
end
end SigmaTurning

/-! A uniform upper bound depending only on the number of polynomial frames. Induction either finds a long block omitting the maximal frame or forces visits in a single prime band. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}

theorem bounded (n : ℕ) :
    ∃ L : ℕ,0< L ∧ ∀ (A : Finset Frame),A.card≤ n → ∀ (F : ℕ → Frame) (Z : ℕ → ℕ)
      (k : ℕ),Walk F Z k → (∀ i≤ k,F i∈A) → k< L := by
  induction n with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro A a F Z k _ w
    have u := card_pos.mpr (show A.Nonempty from ⟨_,w 0 (Nat.zero_le k)⟩)
    omega
  | succ n ih =>
    obtain ⟨r,q,h⟩ := ih
    refine ⟨spanBlocks (r+1),lt_of_lt_of_le (Nat.succ_pos _) (span_ge _),?_⟩
    intro A a F Z k c v
    by_contra! d
    obtain ⟨f,e,g⟩ := A.exists_max_image (fun x => |weight x|) ⟨_,v 0 (by omega)⟩
    apply c.blocks (f:=f) d (fun i j => g _ (v i j))
    intro i l
    have u : (i+1)*(r+1)≤ k :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)).trans d
    have m : i*(r+1)+r< (i+1)*(r+1) := by rw [Nat.add_mul,one_mul];omega
    by_contra! w
    have o : (A.erase f).card≤ n := by rw [card_erase_of_mem e];omega
    apply lt_irrefl r
    apply h (A.erase f) o _ _ r (c.part (i:=i*(r+1)) (by omega))
    intro j y
    exact mem_erase.mpr ⟨w _ (by omega) (by omega),v _ (by omega)⟩

#print axioms bounded
end
end SigmaTurning

/-! A graph can be used in either order and its parameter can be the larger prime. Encode exact input pairs once an exceptional parameter is known. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

def Record (f : Frame) (t q a : ℕ) :=
  f.1.eval (t:ℚ)=(q:ℚ) ∧ f.2.eval (t:ℚ)=(a:ℚ)

def View (A : Finset Frame) (q a : ℕ) :=
  ∃ f∈A,∃ t : ℕ,Record f t q a

def pick (f : Frame) (t : ℕ) :=
  ((f.1.eval (t:ℚ)).num.toNat,(f.2.eval (t:ℚ)).num.toNat)

def other (f : Frame) := if f.1=X then f.2 else f.1

lemma Record.pick_eq (w : Record f x₀ q₀ a₀) : pick f x₀=(q₀,a₀) := by
  simp [pick,w.1,w.2]

lemma Model.other_degree (p : Model f) :
    2≤ (other f).natDegree ∧ (other f).natDegree≤3 := by
  rcases p with ⟨h,w⟩|⟨_,w⟩
  · rw [show other f=f.2 by simp [other,h]]
    omega
  have k : f.1≠X := by intro e;rw [e,natDegree_X] at w;omega
  simp [other,k,w]

lemma Record.orient (p : Model f) (w : Record f x₀ q₀ a₀) :
    (x₀=q₀ ∧ (other f).eval (x₀:ℚ)=a₀) ∨
    (x₀=a₀ ∧ (other f).eval (x₀:ℚ)=q₀) := by
  rcases p with ⟨h,_⟩|⟨e,v⟩
  · have l := w.1
    rw [h,eval_X] at l
    exact .inl ⟨Nat.cast_injective l,by simpa [other,h] using w.2⟩
  have k : f.1≠X := by intro j;rw [j,natDegree_X] at v;omega
  have l := w.2
  rw [e,eval_X] at l
  exact .inr ⟨Nat.cast_injective l,by simpa [other,k] using w.1⟩

lemma Record.equal (w : Record f x₀ q₀ a₀) (o : Record g x₁ q₁ a₁)
    (e : a₁*q₁^2+1=(a₀+1)*(q₀^2+q₀+1)) :
    EqualAt (finish f) (start g) (x₀,x₁) := by
  have i : (a₁:ℚ)*q₁^2+1=(a₀+1:ℚ)*(q₀^2+q₀+1) := by exact_mod_cast e
  simp only [EqualAt,finish,start,eval_sub,eval_mul,eval_add,eval_pow,eval_one,
    w.1,w.2,o.1,o.2]
  linarith

#print axioms Record.pick_eq
#print axioms Model.other_degree
#print axioms Record.orient
#print axioms Record.equal
end
end SigmaTurning

/-! The short side of the rectangle contains the smaller prime. Both coordinates fit the other side, and the separated polynomial theorem is uniform for all degrees through five. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

def Estimate (B : ℕ) :=
  ∀ P Q : ℚ[X],P.natDegree<6 → Q.natDegree<6 → 0< Q.natDegree →
    ∀ T : Finset (ℕ × ℕ),(∀ z∈T,Sizes B 75 z ∧ EqualAt P Q z) →
      (∀ z∈T,∀ R : ℚ[X],R.natDegree<4 → Matches R z → P≠Q.comp R) →
      T.card≤2*B^23

structure Scale (B N : ℕ) : Prop where
  pos : 2≤ B
  lower : B^24≤ N
  upper : N≤ B^25
  estimate : Estimate B

theorem scales (k : ℕ) : ∀ᶠ N : ℕ in atTop,∃ B : ℕ,k≤ B ∧ Scale B N := by
  obtain ⟨t,r⟩ := eventually_atTop.mp (sparse 6 wide)
  filter_upwards [eventually_ge_atTop ((max k (max t (2^24)))^24)] with N u
  have q := (Nat.le_nthRoot_iff (by decide : 24≠0)).mpr u
  obtain ⟨g,e,h⟩ := (show k≤ Nat.nthRoot 24 N ∧ t≤ Nat.nthRoot 24 N ∧
    2^24≤ Nat.nthRoot 24 N by simpa only [max_le_iff] using q)
  obtain ⟨a,b⟩ := SigmaArc.choose_scale h rfl
  exact ⟨_,g,(by omega),a,b,r _ e⟩

structure Row (N q a : ℕ) : Prop where
  primeQ : q.Prime
  primeA : a.Prime
  lowQ : N< q
  lowA : N< a
  size : a*q^2≤ N^5

lemma Scale.short (r : Scale B N) (h : Row N q₀ a₀) : min q₀ a₀≤ B^42 := by
  have g : 0< B := by have := r.pos;omega
  have v : (min q₀ a₀)^3≤(B^42)^3 := by
    rw [pow_succ',←pow_mul]
    apply (Nat.mul_le_mul (min_le_right _ _) (Nat.pow_le_pow_left (min_le_left _ _) 2)).trans
    apply h.size.trans
    apply (Nat.pow_le_pow_left r.upper 5).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right g (by decide)
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) (Nat.zero_le _) v

lemma Scale.long (r : Scale B N) (h : Row N q₀ a₀) : q₀≤ B^75 ∧ a₀≤ B^75 := by
  have l : 0< N := (pow_pos (by have := r.pos;omega) _).trans_le r.lower
  have u : N^3≤ B^75 := (Nat.pow_le_pow_left r.upper 3).trans_eq (pow_mul B 25 3).symm
  have e : a₀*N^2≤ N^3*N^2 := by
    rw [←pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lowQ.le _)).trans h.size
  have t : q₀*N^2≤ N^3*N^2 := by
    rw [←pow_add,mul_comm q₀,sq N,mul_assoc]
    have j := h.size
    rw [sq] at j
    exact (Nat.mul_le_mul h.lowA.le (Nat.mul_le_mul_right _ h.lowQ.le)).trans j
  exact ⟨(Nat.le_of_mul_le_mul_right t (pow_pos l 2)).trans u,
    (Nat.le_of_mul_le_mul_right e (pow_pos l 2)).trans u⟩

#print axioms scales
#print axioms Scale.short
#print axioms Scale.long
end
end SigmaTurning

/-! For a fixed ordered pair of frames, collect the starts whose parameter is large and the starts where the bases do not move by a polynomial identity. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

def samples (B : ℕ) (p : ℕ × ℕ → Prop) :=
  (range (B^42+1) ×ˢ range (B^75+1)).filter p

lemma in_samples {p : ℕ × ℕ → Prop} {z : ℕ × ℕ} :
    z∈samples B p ↔ Sizes B 75 z ∧ p z := by
  simp only [samples,mem_filter,mem_product,mem_range,Nat.lt_succ_iff,Sizes]

def outside (B : ℕ) (f : Frame) :=
  (samples B (EqualAt X (other f))).image (fun z => pick f z.2)

def missed (B : ℕ) (f g : Frame) :=
  (samples B (fun z => EqualAt (finish f) (start g) z ∧ ¬Link f g z.1 z.2)).image
    (fun z => pick f z.1)

def loss (B : ℕ) (f g : Frame) := outside B f ∪ missed B f g

lemma Scale.outside (r : Scale B N) (u : Model f) :
    (SigmaTurning.outside B f).card≤2*B^23 := by
  obtain ⟨i,j⟩ := u.other_degree
  apply card_image_le.trans
  apply r.estimate X (other f) (by simp) (by omega) (by omega) _
    (fun _ h => in_samples.mp h)
  intro z _ R _ _ h
  have t := congrArg natDegree h
  rw [natDegree_X,natDegree_comp] at t
  rcases Nat.eq_zero_or_pos R.natDegree with x|x
  · rw [x,mul_zero] at t
    omega
  have w := Nat.le_mul_of_pos_right (other f).natDegree x
  omega

lemma Scale.missed (r : Scale B N) (u : Model f) (v : Model g) :
    (SigmaTurning.missed B f g).card≤2*B^23 := by
  have i := u.positive.2.2
  have j := v.positive.2.2
  apply card_image_le.trans
  apply r.estimate (finish f) (start g) (by rw [u.finish_degree];omega)
    (by rw [v.start_degree];omega) (by rw [v.start_degree];omega)
  · intro z e
    obtain ⟨a,b,_⟩ := in_samples.mp e
    exact ⟨a,b⟩
  intro z e R _ w l
  exact (in_samples.mp e).2.2 ⟨R,l,w⟩

theorem Scale.cost (r : Scale B N) (u : Model f) (v : Model g) :
    (loss B f g).card≤4*B^23 := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (r.outside u) (r.missed u v)).trans
  omega

#print axioms in_samples
#print axioms Scale.outside
#print axioms Scale.missed
#print axioms Scale.cost
end
end SigmaTurning

/-! Outside the loss list the first parameter is small and the polynomial correspondence matches both actual parameters. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

lemma Record.parameter (p : Model f) (w : Record f x₀ q₀ a₀)
    (r : Scale B N) (s : Row N q₀ a₀) : x₀≤ B^75 ∧ x₀.Prime := by
  rcases w.orient p with ⟨e,_⟩|⟨e,_⟩
  · exact e.symm ▸ (show q₀≤ B^75 ∧ q₀.Prime from ⟨(r.long s).1,s.primeQ⟩)
  exact e.symm ▸ (show a₀≤ B^75 ∧ a₀.Prime from ⟨(r.long s).2,s.primeA⟩)

lemma Record.small (p : Model f) (w : Record f x₀ q₀ a₀)
    (r : Scale B N) (s : Row N q₀ a₀) (j : (q₀,a₀)∉outside B f) : x₀≤ B^42 := by
  have b := (w.parameter p r s).1
  have e := r.short s
  by_contra! l
  apply j
  have y : ∃ v : ℕ,v≤ B^42 ∧ (other f).eval (x₀:ℚ)=v := by
    rcases w.orient p with ⟨a,t⟩|⟨a,t⟩
    · exact ⟨a₀,by omega,t⟩
    exact ⟨q₀,by omega,t⟩
  obtain ⟨v,i,h⟩ := y
  refine mem_image.mpr ⟨(v,x₀),in_samples.mpr ⟨⟨i,b⟩,?_⟩,w.pick_eq⟩
  exact (eval_X (x:=(v:ℚ))).trans h.symm

lemma Record.capture (p : Model f) (q : Model g) (w : Record f x₀ q₀ a₀)
    (o : Record g x₁ q₁ a₁) (r : Scale B N) (s : Row N q₀ a₀) (t : Row N q₁ a₁)
    (e : a₁*q₁^2+1=(a₀+1)*(q₀^2+q₀+1)) (z : (q₀,a₀)∉loss B f g) :
    Link f g x₀ x₁ := by
  have i := w.small p r s (fun k => z (mem_union_left _ k))
  have j := (o.parameter q r t).1
  by_contra u
  exact z (mem_union_right _ (mem_image.mpr
    ⟨(x₀,x₁),in_samples.mpr ⟨⟨i,j⟩,w.equal o e,u⟩,w.pick_eq⟩))

#print axioms Record.parameter
#print axioms Record.small
#print axioms Record.capture
end
end SigmaTurning

/-! One union over the ordered pairs of frames works for all chains. Its size is sublinear for any fixed number of frames. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

def pool (B : ℕ) (A : Finset Frame) :=
  (A ×ˢ A).biUnion (fun z => loss B z.1 z.2)

lemma loss_mem (e : f∈A) (d : g∈A) :
    loss B f g⊆pool B A :=
  fun _ h => mem_biUnion.mpr ⟨(f,g),mem_product.mpr ⟨e,d⟩,h⟩

lemma Scale.pool_bound (r : Scale B N) (u : ∀ f∈A,Model f) :
    (pool B A).card≤ (A.card*A.card*4)*B^23 := by
  rw [mul_assoc,←card_product]
  apply card_biUnion_le_card_mul
  intro z h
  obtain ⟨p,q⟩ := mem_product.mp h
  exact r.cost (u _ p) (u _ q)

set_option exponentiation.threshold 600 in
lemma Scale.pool_small (r : Scale B N) (a : A.card≤ n)
    (b : (n*n*4)^25≤ B) (u : ∀ f∈A,Model f) :
    (pool B A).card^25≤ N^24 := by
  have i := (Nat.pow_le_pow_left (Nat.mul_le_mul_right 4 (Nat.mul_le_mul a a)) 25).trans b
  apply (Nat.pow_le_pow_left (r.pool_bound u) _).trans
  rw [mul_pow,←pow_mul]
  apply (Nat.mul_le_mul_right _ i).trans
  rw [←pow_succ' B 575,show 575+1=24*24 by rfl,pow_mul]
  exact Nat.pow_le_pow_left r.lower _

structure Run (N k : ℕ) (Q₀ A₀ : ℕ → ℕ) : Prop where
  row : ∀ i≤ k,Row N (Q₀ i) (A₀ i)
  step : ∀ i< k,A₀ (i+1)*Q₀ (i+1)^2+1=(A₀ i+1)*(Q₀ i^2+Q₀ i+1)

lemma Run.rise (w : Run N k Q₀ A₀) (j : i< k) :
    A₀ i*Q₀ i^2< A₀ (i+1)*Q₀ (i+1)^2 := by
  have u := (w.row i j.le).primeQ.pos
  nlinarith only [w.step i j,u,Nat.zero_le (A₀ i*Q₀ i),Nat.zero_le (A₀ i),
    Nat.zero_le (Q₀ i^2)]

#print axioms loss_mem
#print axioms Scale.pool_bound
#print axioms Scale.pool_small
#print axioms Run.rise
end
end SigmaTurning

/-! The strict growth of the states makes the frame-parameter pairs distinct. Off the common list the entire graph segment gives a walk. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

lemma Run.grows (h : Run N k Q₀ A₀) (l : i< j) (u : j≤ k) :
    A₀ i*Q₀ i^2< A₀ j*Q₀ j^2 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with w|rfl
    · exact (ih w (by omega)).trans (h.rise u)
    exact h.rise u

lemma Run.fresh (h : Run N k Q₀ A₀) (s : i≤ k) (t : j≤ k)
    (e : (Q₀ i,A₀ i)=(Q₀ j,A₀ j)) : i=j := by
  have w := congrArg (fun z : ℕ × ℕ => z.2*z.1^2) e
  rcases lt_trichotomy i j with l|l|l
  · exact ((h.grows l t).ne w).elim
  · exact l
  exact ((h.grows l s).ne w.symm).elim

lemma Run.walk (h : Run N k Q₀ A₀) (r : Scale B N) (n : 2≤ N)
    (w : ∀ i≤ k,Model (F i)) (u : ∀ i≤ k,Record (F i) (Z i) (Q₀ i) (A₀ i))
    (a : ∀ i< k,(Q₀ i,A₀ i)∉loss B (F i) (F (i+1))) :
    Walk F Z k := by
  refine ⟨w,fun i j => ((u i j).parameter (w i j) r (h.row i j)).2,?_,?_,?_⟩
  · intro i j
    rw [(u _ j).2]
    exact_mod_cast (show 3≤ A₀ i from lt_of_le_of_lt n (h.row i j).lowA)
  · intro i j l t p o
    apply h.fresh l t
    rw [←(u _ l).pick_eq,←(u _ t).pick_eq,p,o]
  intro i t
  exact (u i t.le).capture (w _ t.le) (w _ t) (u _ t) r (h.row _ t.le)
    (h.row _ t) (h.step i t) (a _ t)

#print axioms Run.grows
#print axioms Run.fresh
#print axioms Run.walk
end
end SigmaTurning

/-! All sufficiently long chains confined to any fixed number of moving nonlinear graphs meet one sublinear list of exact pairs. Both the polynomial coefficients and their use at each row may vary. -/

namespace SigmaTurning
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaMoving

variable {L K H U V M s D t w m : ℚ}
variable {P Q R : ℚ[X]} {x y z : ℚ}
variable {n N B d h j k : ℕ} {T U : Finset (ℕ × ℕ)}
variable {f g : Frame}
variable {a b c p r u v l : ℚ}
variable {x₀ x₁ : ℕ}
variable {F : ℕ → Frame} {Z : ℕ → ℕ} {i L₀ D₀ : ℕ} {A : Finset Frame}
variable {a₀ a₁ q₀ q₁ : ℕ} {Q₀ A₀ : ℕ → ℕ}

theorem hit (n : ℕ) : ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset Frame,A.card≤ n → (∀ f∈A,Model f) →
      ∃ S : Finset (ℕ × ℕ),S.card^25≤ N^24 ∧
      ∀ Q₀ A₀,Run N L Q₀ A₀ → (∀ i≤ L,View A (Q₀ i) (A₀ i)) →
        ∃ i< L,(Q₀ i,A₀ i)∈S := by
  obtain ⟨L,o,w⟩ := bounded n
  refine ⟨L,o,?_⟩
  filter_upwards [scales ((n*n*4)^25),eventually_ge_atTop 2] with N b t
  obtain ⟨B,u,r⟩ := b
  intro A a m
  refine ⟨pool B A,r.pool_small a u m,?_⟩
  intro Q₀ A₀ g p
  unfold View at p
  choose! F e Z h using p
  by_contra! c
  apply lt_irrefl L
  refine w A a F Z L (g.walk r t (fun i j => m _ (e _ j)) h ?_) e
  exact fun i k j => c i k (loss_mem (e i k.le) (e (i+1) k) j)

lemma Run.part (h : Run N k Q₀ A₀) (e : i+j≤ k) :
    Run N j (fun t => Q₀ (i+t)) (fun t => A₀ (i+t)) :=
  ⟨fun _ _ => h.row _ (by omega),fun t _ => h.step (i+t) (by omega)⟩

theorem segments (n : ℕ) : ∃ L : ℕ,0< L ∧ ∀ᶠ N : ℕ in atTop,
    ∀ A : Finset Frame,A.card≤ n → (∀ f∈A,Model f) →
      ∃ S : Finset (ℕ × ℕ),S.card^25≤ N^24 ∧
      ∀ k Q₀ A₀,Run N k Q₀ A₀ → ∀ j,j+L≤ k →
        (∀ i≤ L,View A (Q₀ (j+i)) (A₀ (j+i))) →
          ∃ i,j≤ i ∧ i< j+L ∧ (Q₀ i,A₀ i)∈S := by
  obtain ⟨L,o,v⟩ := hit n
  refine ⟨L,o,?_⟩
  filter_upwards [v] with N w
  intro A a m
  obtain ⟨S,s,e⟩ := w A a m
  refine ⟨S,s,?_⟩
  intro k Q₀ A₀ g j t r
  obtain ⟨i,q,p⟩ := e _ _ (g.part t) r
  exact ⟨j+i,by omega,by omega,p⟩

#print axioms hit
#print axioms Run.part
#print axioms segments
end
end SigmaTurning
