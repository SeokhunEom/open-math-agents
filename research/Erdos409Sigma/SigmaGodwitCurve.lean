import SigmaAvocetAll

/-! A quadratic algebra norm and an obstruction beyond the degree ratio three. The proofs use only Mathlib and the earlier rational image lemmas. -/

/- A degree bound scaled by a positive integer with room for zero in negative degrees. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}

def Cut (m : ℕ) (P : ℂ[X]) (u : ℤ) := P = 0 ∨ (m:ℤ)*P.natDegree ≤ u

lemma Cut.up (a : Cut m P u) (b : u≤ v) : Cut m P v := by
  exact a.imp_right fun h => le_trans h b

lemma zero_cut : Cut m 0 u := Or.inl rfl

lemma Cut.add (a : Cut m P u) (b : Cut m R u) : Cut m (P+R) u := by
  rcases a with rfl|a
  · rwa [zero_add]
  rcases b with rfl|b
  · rw [add_zero]; exact Or.inr a
  refine Or.inr (le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (natDegree_add_le P R))
    (by positivity : (0:ℤ)≤ m)) ?_)
  rw [Nat.cast_max,mul_max_of_nonneg _ _ (by positivity : (0:ℤ)≤ m)]
  exact max_le a b

lemma Cut.mul (a : Cut m P u) (b : Cut m R v) : Cut m (P*R) (u+v) := by
  rcases a with rfl|a
  · rw [zero_mul]; exact zero_cut
  rcases b with rfl|b
  · rw [mul_zero]; exact zero_cut
  refine Or.inr (le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr natDegree_mul_le)
    (by positivity : (0:ℤ)≤ m)) ?_)
  rw [Nat.cast_add,mul_add]
  exact add_le_add a b

lemma Cut.neg (a : Cut m P u) : Cut m (-P) u := by simpa [Cut] using a

lemma Cut.sub (a : Cut m P u) (b : Cut m R u) : Cut m (P-R) u := by
  rw [sub_eq_add_neg]; exact a.add b.neg

lemma scalar (z : ℂ) : Cut m (C z) 0 := Or.inr (by simp)

lemma Cut.degree (a : Cut m P u) (b : P≠0) : (m:ℤ)*P.natDegree ≤ u :=
  a.resolve_left b

#print axioms Cut
#print axioms Cut.up
#print axioms zero_cut
#print axioms Cut.add
#print axioms Cut.mul
#print axioms Cut.neg
#print axioms Cut.sub
#print axioms scalar
#print axioms Cut.degree
end
end SigmaGodwit

/- The affine equation in the monic coordinate Y = (X+1)R and a filtration for its coordinate ring. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}

def lin : ℂ[X] := X+1
def cyc : ℂ[X] := X^2+X+1
abbrev Quad := QuadraticAlgebra ℂ[X] (-(lin*cyc)) (-cyc)
def hold : ℂ[X] →+* Quad := algebraMap ℂ[X] Quad
def root : Quad := QuadraticAlgebra.omega

lemma lin_cut (m : ℕ) : Cut m lin m := Or.inr (by
  have a : lin.natDegree=1 := (natDegree_add_eq_left_of_natDegree_lt (by simp)).trans natDegree_X
  simp [a])
lemma cyc_cut (m : ℕ) : Cut m cyc (m+m:ℤ) := by
  have a : (X:ℂ[X]).natDegree ≤ 1 := by simp
  have b : cyc.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le
      ((natDegree_add_le _ _).trans (max_le (by simp) (by omega))) (by simp))
  refine Or.inr ((mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr b)
    (by positivity : (0:ℤ)≤ m)).trans ?_)
  norm_num;omega

variable {h g : Quad}

def Box (m n : ℕ) (h : Quad) (u : ℤ) :=
  Cut m h.re u ∧ Cut m h.im (u-m-n)

lemma box_zero : Box m n 0 u := ⟨zero_cut,zero_cut⟩
lemma box_one : Box m n 1 0 := ⟨Or.inr (by change (m:ℤ)*(1:ℂ[X]).natDegree ≤ 0; simp),zero_cut⟩

lemma Box.up (a : Box m n h u) (b : u≤ v) : Box m n h v :=
  ⟨a.1.up b,a.2.up (by omega)⟩

lemma box_hold (b : Cut m P u) : Box m n (hold P) u := ⟨b,zero_cut⟩

lemma box_root : Box m n root (m+n:ℤ) := by
  refine ⟨zero_cut,?_⟩
  change Cut m 1 _
  exact Or.inr (by simp)

lemma Box.add (a : Box m n h u) (b : Box m n g u) : Box m n (h+g) u :=
  ⟨a.1.add b.1,a.2.add b.2⟩

lemma Box.neg (a : Box m n h u) : Box m n (-h) u := ⟨a.1.neg,a.2.neg⟩

lemma Box.sub (a : Box m n h u) (b : Box m n g u) : Box m n (h-g) u := by
  rw [sub_eq_add_neg]; exact a.add b.neg

lemma Box.mul (l : m≤ n) (a : Box m n h u) (b : Box m n g v) :
    Box m n (h*g) (u+v) := by
  rw [Box,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  refine ⟨(a.1.mul b.1).add ?_,Cut.add (Cut.add ?_ ?_) ?_⟩
  · exact ((((lin_cut m).mul (cyc_cut m)).neg.mul a.2).mul b.2).up (by omega)
  · exact (a.1.mul b.2).up (by omega)
  · exact (a.2.mul b.1).up (by omega)
  · exact (((cyc_cut m).neg.mul a.2).mul b.2).up (by omega)

#print axioms lin
#print axioms cyc
#print axioms hold
#print axioms root
#print axioms lin_cut
#print axioms cyc_cut
#print axioms Box
#print axioms box_zero
#print axioms box_one
#print axioms Box.up
#print axioms box_hold
#print axioms box_root
#print axioms Box.add
#print axioms Box.neg
#print axioms Box.sub
#print axioms Box.mul
end
end SigmaGodwit

/- A determinant bound with a degree budget on columns and row indices subtracted. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

open Finset

lemma box_sum {ι : Type} (s : Finset ι) (a : ι → Quad)
    (b : ∀ j ∈ s, Box m n (a j) u) : Box m n (∑ j ∈ s,a j) u := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact box_zero
  | @insert j s jn ih =>
    rw [sum_insert jn]
    exact (b j (mem_insert_self ..)).add (ih fun k v => b k (mem_insert_of_mem v))

lemma box_prod {ι : Type} (l : m≤ n) (s : Finset ι) (a : ι → Quad) (b : ι → ℤ)
    (t : ∀ j ∈ s,Box m n (a j) (b j)) :
    Box m n (∏ j ∈ s,a j) (∑ j ∈ s,b j) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact box_one
  | @insert j s jn ih =>
    rw [sum_insert jn,prod_insert jn]
    exact Box.mul l (t j (mem_insert_self ..)) (ih fun k v => t k (mem_insert_of_mem v))

lemma box_det (l : m≤ n) (M : Matrix (Fin d) (Fin d) Quad) (b : Fin d → ℤ)
    (t : ∀ i j,Box m n (M i j) (b j + j.val - i.val)) :
    Box m n M.det (∑ j,b j) := by
  rw [Matrix.det_apply']
  apply box_sum
  intro e _
  have a := box_prod l univ (fun j => M (e j) j)
    (fun j => b j + j.val - (e j).val) (fun j _ => t _ _)
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp e (fun i => (i.val : ℤ)),
    add_sub_cancel_right] at a
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h
  · simpa [h] using a
  · simpa [h] using a.neg

def allowance (m n : ℕ) (j : Fin (m+n)) : ℤ :=
  if j.val< m then (m:ℤ)+n else 0

lemma total (m n : ℕ) : (∑ j,allowance m n j)=(m:ℤ)*(m+n) := by
  rw [Fin.sum_univ_add]
  have a (i : Fin m) : allowance m n (Fin.castAdd n i)=(m:ℤ)+n := by
    simp [allowance]
  have b (i : Fin n) : allowance m n (Fin.natAdd m i)=0 := by
    simp [allowance]
  simp [a,b]

#print axioms box_sum
#print axioms box_prod
#print axioms box_det
#print axioms allowance
#print axioms total
end
end SigmaGodwit

/- Row bounds for the two polynomials in the Sylvester matrix. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def base : ℂ →+* Quad := hold.comp Polynomial.C
def lhs (P : ℂ[X]) : Quad[X] := P.map base-C (hold X)
def rhs (R : ℂ[X]) : Quad[X] := C (hold lin)*R.map base-C root
def implicit (P R : ℂ[X]) : Quad :=
  (lhs P).resultant (rhs R) P.natDegree R.natDegree

lemma box_base (x : ℂ) : Box m n (base x) 0 := box_hold (scalar x)

lemma left (P : ℂ[X]) (b : k≤ m) : Box m n ((lhs P).coeff k) (m-k:ℤ) := by
  rw [lhs,coeff_sub,coeff_map,coeff_C]
  apply Box.sub ((box_base _).up (by omega))
  split
  · subst k
    exact box_hold (Or.inr (by simp))
  · exact box_zero

lemma right (R : ℂ[X]) (b : k≤ n) : Box m n ((rhs R).coeff k) (m+n-k:ℤ) := by
  rw [rhs,coeff_sub,coeff_C_mul,coeff_map,coeff_C]
  apply Box.sub
  · change Box m n (hold lin*hold (C (R.coeff k))) _
    rw [←map_mul]
    exact box_hold (((lin_cut m).mul (scalar _)).up (by omega))
  split
  · subst k; simpa using (box_root (m:=m) (n:=n))
  · exact box_zero

lemma entry (P R : ℂ[X]) (i j : Fin (m+n)) :
    Box m n (sylvester (lhs P) (rhs R) m n i j) (allowance m n j + j.val - i.val) := by
  induction j using Fin.addCases with
  | left j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_left]
    simp only [allowance,Fin.val_castAdd,j.isLt,ite_true,Set.mem_Icc]
    split
    · exact (right R (by omega)).up (by omega)
    · exact box_zero
  | right j =>
    rw [sylvester,Matrix.of_apply,Fin.addCases_right]
    simp only [allowance,Fin.val_natAdd,not_lt.mpr (Nat.le_add_right m j.val),ite_false,Set.mem_Icc]
    split
    · exact (left P (by omega)).up (by omega)
    · exact box_zero

theorem frame (l : P.natDegree≤ R.natDegree) :
    Box P.natDegree R.natDegree (implicit P R)
      ((P.natDegree:ℤ)*(P.natDegree+R.natDegree)) := by
  rw [←total]
  exact box_det l _ _ (entry P R)

#print axioms base
#print axioms lhs
#print axioms rhs
#print axioms implicit
#print axioms box_base
#print axioms left
#print axioms right
#print axioms entry
#print axioms frame
end
end SigmaGodwit

/- An oriented norm comparison. A nonzero trace above every common zero suffices for divisibility. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def nm (h : Quad) := QuadraticAlgebra.norm h
def tr (h : Quad) := h.re + h.re - cyc*h.im

lemma mul_conj (h : Quad) : h * star h=hold (nm h) :=
  (QuadraticAlgebra.algebraMap_norm_eq_mul_star _).symm

lemma nm_mul (h g : Quad) : nm (h*g)=nm h*nm g :=
  map_mul QuadraticAlgebra.norm _ _

lemma nm_pow (h : Quad) (i : ℕ) : nm (h^i)=nm h^i :=
  map_pow QuadraticAlgebra.norm _ _

lemma add_conj (h : Quad) : h + star h=hold (tr h) := by
  ext <;> simp [tr,hold]
  ring

lemma scale (h : Quad) (P : ℂ[X]) : (h * hold P).im = h.im*P := by
  simp [hold]

lemma cross (h g : Quad) : (h*star g).im = h.im*g.re-h.re*g.im := by
  simp;ring

lemma product (h g : Quad) :
    (h*star g).im*tr (h*g) = (h^2).im*nm g + (star g^2).im*nm h := by
  have e : h * star g * hold (tr (h*g)) =
      h^2 * hold (nm g) + star g^2 * hold (nm h) := by
    rw [←add_conj,←mul_conj,←mul_conj,star_mul]; ring
  have f := congrArg QuadraticAlgebra.im e
  rw [QuadraticAlgebra.im_add,scale,scale,scale] at f
  exact f

theorem divides (p : nm g ∣ nm h) (q : IsCoprime (nm g) (tr (h*g))) :
    nm g ∣ h.im*g.re-h.re*g.im := by
  rw [←cross]
  apply q.dvd_of_dvd_mul_right
  rw [product]
  exact dvd_add (dvd_mul_left _ _) (p.trans (dvd_mul_left _ _))

#print axioms nm
#print axioms tr
#print axioms mul_conj
#print axioms nm_mul
#print axioms nm_pow
#print axioms add_conj
#print axioms scale
#print axioms cross
#print axioms product
#print axioms divides
end
end SigmaGodwit

/- Specialization of the quadratic algebra at the two points above any complex abscissa. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def Sheet (x y : ℂ) := y^2 + cyc.eval x * y + lin.eval x * cyc.eval x = 0

def other (x y : ℂ) := -cyc.eval x-y

lemma any_sheet (x : ℂ) : ∃ y,Sheet x y := by
  obtain ⟨s,q⟩ := IsAlgClosed.exists_pow_nat_eq
    (cyc.eval x ^ 2-4*lin.eval x*cyc.eval x) (show 0 < 2 by decide)
  refine ⟨(s-cyc.eval x)/2,?_⟩
  unfold Sheet
  linear_combination q/4

lemma Sheet.flip (a : Sheet x y) : Sheet x (other x y) := by
  unfold Sheet other
  unfold Sheet at a
  linear_combination a

def atPt (a : Sheet x y) : Quad →+* ℂ where
  toFun h := h.re.eval x + h.im.eval x * y
  map_zero' := by simp
  map_one' := by
    change (1:ℂ[X]).eval x+(0:ℂ[X]).eval x*y=1
    simp
  map_add' := by intros; simp;ring
  map_mul' := by
    intro h g
    simp
    unfold Sheet at a
    linear_combination -h.im.eval x * g.im.eval x * a

lemma at_def (a : Sheet x y) (h : Quad) :
    atPt a h=h.re.eval x+h.im.eval x*y := rfl

@[simp] lemma at_hold (a : Sheet x y) (F : ℂ[X]) : atPt a (hold F)=F.eval x := by
  simp [at_def,hold]

@[simp] lemma at_root (a : Sheet x y) : atPt a root=y := by
  simp [at_def,root]

lemma at_conj (a : Sheet x y) (h : Quad) : atPt a (star h)=atPt a.flip h := by
  simp [at_def,other];ring

lemma at_nm (a : Sheet x y) (h : Quad) :
    (nm h).eval x=atPt a h*atPt a.flip h := by
  rw [←at_hold a,←mul_conj,map_mul,at_conj]

lemma at_tr (a : Sheet x y) (h : Quad) :
    (tr h).eval x=atPt a h+atPt a.flip h := by
  rw [←at_hold a,←add_conj,map_add,at_conj]

#print axioms Sheet
#print axioms other
#print axioms any_sheet
#print axioms Sheet.flip
#print axioms atPt
#print axioms at_def
#print axioms at_hold
#print axioms at_root
#print axioms at_conj
#print axioms at_nm
#print axioms at_tr
end
end SigmaGodwit

/- Evaluation of the determinant is the product of the linear equations above a fibre. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

lemma base_point (a : Sheet x y) : (atPt a).comp base=RingHom.id ℂ := by
  ext t
  change atPt a (hold (C t))=t
  rw [at_hold,eval_C]

lemma map_left (a : Sheet x y) (P : ℂ[X]) :
    (lhs P).map (atPt a)=P-C x := by
  rw [lhs,Polynomial.map_sub,map_map,base_point,Polynomial.map_id,map_C,at_hold,eval_X]

lemma map_right (a : Sheet x y) (R : ℂ[X]) :
    (rhs R).map (atPt a)=C (lin.eval x)*R-C y := by
  rw [rhs,Polynomial.map_sub,Polynomial.map_mul,map_map,base_point,Polynomial.map_id,
    map_C,map_C,at_hold,at_root]

lemma lc_left (p : 0< P.natDegree) (x : ℂ) :
    (P-C x).leadingCoeff=P.leadingCoeff :=
  leadingCoeff_sub_of_degree_lt (degree_lt_degree (by simpa : (C x).natDegree< P.natDegree))

theorem view (a : Sheet x y) (p : 0< P.natDegree) (R : ℂ[X]) :
    atPt a (implicit P R) = P.leadingCoeff^R.natDegree *
      ((P-C x).roots.map fun t => lin.eval x * R.eval t-y).prod := by
  have u : (C (lin.eval x)*R-C y).natDegree ≤ R.natDegree := by
    rw [natDegree_sub_C]
    exact natDegree_C_mul_le ..
  have e := resultant_eq_prod_eval (P-C x) _ _ u (IsAlgClosed.splits _)
  simp only [natDegree_sub_C,lc_left p,eval_sub,eval_mul,eval_C] at e
  rw [implicit,←resultant_map_map,map_left,map_right]
  exact e

lemma hit (a : Sheet x y) (p : 0< P.natDegree) (t : atPt a (implicit P R)=0) :
    ∃ z : ℂ,P.eval z=x ∧ lin.eval x*R.eval z=y := by
  rw [view a p] at t
  have h := (mul_eq_zero.mp t).resolve_left
    (pow_ne_zero _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt p)))
  obtain ⟨z,v,k⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h)
  have l := (mem_roots (ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C] :
    0<(P-C x).natDegree))).mp v
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at l
  exact ⟨z,l,sub_eq_zero.mp k⟩

#print axioms base_point
#print axioms map_left
#print axioms map_right
#print axioms lc_left
#print axioms view
#print axioms hit
end
end SigmaGodwit

/- The norm at a fibre uses the original equation with multiplicities. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def gap (P R : ℂ[X]) := (P+1)*R^2 + (P^2+P+1)*(R+1)

lemma local_eq (a : Sheet x y) (r : ℂ) :
    (lin.eval x*r-y)*(lin.eval x*r-other x y) =
      lin.eval x * (lin.eval x*r^2+cyc.eval x*(r+1)) := by
  unfold other
  unfold Sheet at a
  linear_combination -a

lemma gap_eval (P R : ℂ[X]) (z : ℂ) :
    (gap P R).eval z=lin.eval (P.eval z)*R.eval z^2+cyc.eval (P.eval z)*(R.eval z+1) := by
  simp [gap,lin,cyc]

lemma at_each (a : Sheet x y) (p : 0< P.natDegree) (R : ℂ[X])
    (v : z ∈ (P-C x).roots) :
    (lin.eval x*R.eval z-y)*(lin.eval x*R.eval z-other x y) =
      lin.eval x*(gap P R).eval z := by
  have b := (mem_roots (ne_zero_of_natDegree_gt (by rwa [natDegree_sub_C] :
    0<(P-C x).natDegree))).mp v
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at b
  rw [gap_eval,b,local_eq a]

lemma projected (p : 0< P.natDegree) (R : ℂ[X]) (x : ℂ) :
    (nm (implicit P R)).eval x =
      (P.leadingCoeff^R.natDegree)^2 * (lin.eval x)^P.natDegree *
        ((P-C x).roots.map fun z => (gap P R).eval z).prod := by
  obtain ⟨y,a⟩ := any_sheet x
  rw [at_nm a,view a p,view a.flip p,mul_mul_mul_comm,←sq,←Multiset.prod_map_mul]
  have e : ((P-C x).roots.map fun z => (lin.eval x*R.eval z-y)*
      (lin.eval x*R.eval z-other x y)) =
      ((P-C x).roots.map fun z => lin.eval x*(gap P R).eval z) :=
    Multiset.map_congr rfl (fun z h => at_each a p R h)
  rw [e,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    (IsAlgClosed.splits (P-C x)).natDegree_eq_card_roots.symm,natDegree_sub_C,mul_assoc]

#print axioms gap
#print axioms local_eq
#print axioms gap_eval
#print axioms at_each
#print axioms projected
end
end SigmaGodwit

/- Projection to the abscissa gives the monic product over the roots of the original polynomial. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def image (F P : ℂ[X]) : ℂ[X] :=
  (F.roots.map fun z => X-C (P.eval z)).prod

lemma image_at (F P : ℂ[X]) (x : ℂ) :
    (F.roots.map fun z => (P-C x).eval z).prod = (-1:ℂ)^F.natDegree*(image F P).eval x := by
  have h (z : ℂ) : (P-C x).eval z = (-1:ℂ)*(X-C (P.eval z)).eval x := by
    simp
  simp only [h,Multiset.prod_map_mul,Multiset.map_const',Multiset.prod_replicate,
    (IsAlgClosed.splits F).natDegree_eq_card_roots.symm,image,eval_multiset_prod,
    Multiset.map_map,Function.comp_def]

lemma exchange (p : 0< P.natDegree) (f : F≠0) :
    ∃ u : ℂ,u≠0 ∧ ∀ x : ℂ,
      ((P-C x).roots.map fun z => F.eval z).prod = u*(image F P).eval x := by
  have l := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt p)
  have e := leadingCoeff_ne_zero.mpr f
  refine ⟨(-1:ℂ)^(P.natDegree*F.natDegree)*F.leadingCoeff^P.natDegree*
      (-1)^F.natDegree/P.leadingCoeff^F.natDegree,div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ e)) (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ l),?_⟩
  intro x
  have a := resultant_eq_prod_eval (P-C x) F _ le_rfl (IsAlgClosed.splits _)
  have b := resultant_eq_prod_eval F (P-C x) P.natDegree
    (by simp) (IsAlgClosed.splits _)
  rw [natDegree_sub_C,lc_left p,resultant_comm,b,image_at] at a
  field_simp
  linear_combination -a

lemma norm_formula (p : 0< P.natDegree) (f : gap P R≠0) :
    ∃ u : ℂ,u≠0 ∧ nm (implicit P R) = C u*lin^P.natDegree*image (gap P R) P := by
  obtain ⟨v,d,h⟩ := exchange p f
  have l := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt p)
  refine ⟨(P.leadingCoeff^R.natDegree)^2*v,by positivity,Polynomial.funext fun x => ?_⟩
  rw [projected p,h,eval_mul,eval_mul,eval_pow,eval_C]
  ring

#print axioms image
#print axioms image_at
#print axioms exchange
#print axioms norm_formula
end
end SigmaGodwit

/- The monic image polynomial descends to the rationals by the universal resultant. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ

def adjust (x : ℂ) := (evalRingHom x).comp (mapRingHom ι)

lemma adjusted (x : ℂ) (F : ℚ[X]) : adjust x F = (F.map ι).eval x := rfl

lemma scalar_comp (x : ℂ) : (adjust x).comp Polynomial.C=ι := by
  ext q
  change ((C q).map ι).eval x=ι q
  rw [map_C,eval_C]

lemma mapped (x : ℂ) (F P : ℚ[X]) :
    adjust x ((F.map (C : ℚ →+* ℚ[X])).resultant
      (C X - P.map C) F.natDegree P.natDegree) =
      (F.map ι).resultant (C x-P.map ι) F.natDegree P.natDegree := by
  rw [←resultant_map_map,map_map,Polynomial.map_sub,map_map,map_C,scalar_comp]
  rw [adjusted,map_X,eval_X]

theorem rational (f : F≠0) (P : ℚ[X]) :
    ∃ G : ℚ[X],G.map ι=image (F.map ι) (P.map ι) := by
  let B : ℚ[X] := (F.map (C : ℚ →+* ℚ[X])).resultant
      (C X - P.map C) F.natDegree P.natDegree
  refine ⟨C ((F.leadingCoeff^P.natDegree)⁻¹)*B,Polynomial.funext fun x => ?_⟩
  have a : (C x-P.map ι).natDegree≤ P.natDegree :=
    (natDegree_sub_le _ _).trans (max_le (by simp) natDegree_map_le)
  have e := resultant_eq_prod_eval (F.map ι) _ _ a (IsAlgClosed.splits _)
  have j := RingHom.injective ι
  rw [natDegree_map_eq_of_injective j,leadingCoeff_map_of_injective j] at e
  have g : (B.map ι).eval x=_ := (mapped x F P).trans e
  rw [Polynomial.map_mul,eval_mul,map_C,eval_C,map_inv₀,map_pow,g,inv_mul_cancel_left₀]
  · simp [image,eval_multiset_prod,Multiset.map_map]
  · exact pow_ne_zero _ (map_ne_zero_of_mem_nonZeroDivisors ι j
      (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr f)))

#print axioms adjust
#print axioms adjusted
#print axioms scalar_comp
#print axioms mapped
#print axioms rational
end
end SigmaGodwit

/- An irreducible rational polynomial and a monic polynomial supported on its complex roots. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ

lemma powers (a : F.Monic) (e : Irreducible F) (b : G.Monic)
    (w : ∀ z : ℂ,aeval z G=0 → aeval z F=0) : ∃ k : ℕ,G=F^k := by
  induction d : G.natDegree using Nat.strong_induction_on generalizing G with
  | h u ih =>
    by_cases l : G.natDegree=0
    · refine ⟨0,?_⟩
      rw [pow_zero,eq_C_of_natDegree_eq_zero l]
      have t : G.coeff 0=1 := by simpa [leadingCoeff,l] using b.leadingCoeff
      rw [t,map_one]
    obtain ⟨z,s⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ G
      (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero l)).ne'
    have c := minpoly.dvd ℚ z (p:=G) s
    rw [←minpoly.eq_of_irreducible e (w z s),a.leadingCoeff,inv_one,map_one,mul_one] at c
    obtain ⟨H,rfl⟩ := c
    have g := a.of_mul_monic_left b
    have i := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible e)
    rw [a.natDegree_mul g] at d
    have p (x : ℂ) (r : aeval x H=0) : aeval x F=0 :=
      w x (by rw [map_mul,r,mul_zero])
    obtain ⟨v,f⟩ := ih H.natDegree (by omega) g p rfl
    exact ⟨v+1,by rw [f,pow_succ']⟩

lemma parts (A B : ℂ[X]) :
    (image A B).Monic ∧ (image A B).natDegree=A.natDegree ∧
      (image A B).roots=A.roots.map (fun z => B.eval z) := by
  have e : image A B=
      ((A.roots.map fun z => B.eval z).map fun t => X-C t).prod := by
    rw [image,Multiset.map_map];rfl
  rw [e,natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map,roots_multiset_prod_X_sub_C]
  exact ⟨monic_multisetProd_X_sub_C _,(IsAlgClosed.splits A).natDegree_eq_card_roots.symm,rfl⟩

#print axioms powers
#print axioms parts
end
end SigmaGodwit

/- The images of roots of any one rational factor give a full cyclotomic orbit with equal multiplicities. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ

lemma shape (f : F≠0) (k : ℕ)
    (g : ∀ z : ℂ,aeval z F=0 → aeval z P ^ (2^k:ℕ)= -1) :
    ∃ j : ℕ,F.natDegree=2^k*j ∧
      image (F.map ι) (P.map ι) = (X^(2^k:ℕ)+1)^j := by
  have y : cyclotomic (2^(k+1)) ℚ=X^(2^k)+1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ,add_comm]
  have e := cyclotomic.irreducible_rat (show 0<2^(k+1) by positivity)
  rw [y] at e
  have a : (X^(2^k:ℕ)+1:ℚ[X]).Monic := by
    simpa using monic_X_pow_add_C (1:ℚ) (show (2:ℕ)^k≠0 by positivity)
  obtain ⟨H,h⟩ := rational f P
  obtain ⟨b,c,d⟩ := parts (F.map ι) (P.map ι)
  rw [←h] at b c d
  have l : H.Monic := monic_map_iff.mp b
  have u (x : ℂ) (q : aeval x H=0) : aeval x (X^(2^k:ℕ)+1:ℚ[X])=0 := by
    have hx : x∈(H.map ι).roots := (mem_roots b.ne_zero).mpr (by
      rw [IsRoot.def,eval_map_algebraMap]; exact q)
    rw [d] at hx
    obtain ⟨z,r,rfl⟩ := Multiset.mem_map.mp hx
    rw [map_add,map_pow,aeval_X,map_one,eval_map_algebraMap,g z (SigmaAvocet.root f r),
      neg_add_cancel]
  obtain ⟨j,rfl⟩ := powers a e l u
  simp only [natDegree_map_eq_of_injective (RingHom.injective ι),natDegree_pow,
    natDegree_add_eq_left_of_natDegree_lt (show (1:ℚ[X]).natDegree<(X^(2^k):ℚ[X]).natDegree
      by simp),natDegree_X] at c
  refine ⟨j,by simpa [Nat.mul_comm] using c.symm,?_⟩
  rw [←h,Polynomial.map_pow,Polynomial.map_add,Polynomial.map_pow,map_X,Polynomial.map_one]

#print axioms shape
end
end SigmaGodwit

/- The norm of P+R−1 records the same multiplicities as the projected polynomial. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)

def Profile (F P R : ℚ[X]) :=
  ∃ a b c : ℕ,F.natDegree=a+2*b+4*c ∧
    (value F (sumShift P R))^2=3^(2*a+4*c) ∧
    image (F.map ι) (P.map ι)=lin^a*(X^2+1)^b*(X^4+1)^c

lemma single (i : Irreducible F) (w : Torsion F P R) : Profile F P R := by
  obtain ⟨z,u⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ F (degree_pos_of_irreducible i).ne'
  obtain ⟨e,g,_⟩ := w z u
  rcases cases_of_eighth e g with h|h|h
  · have k (x : ℂ) (t : aeval x F=0) : aeval x P= -1 := by
      simpa using transport (P:=P) (k:=1) i u (by rw [pow_one,h]) t
    obtain ⟨a,j,s⟩ := shape (P:=P) i.ne_zero 0 (by simpa using k)
    simp only [pow_zero,one_mul,pow_one] at j s
    refine ⟨a,0,0,by omega,?_,by simpa [lin] using s⟩
    rw [mul_zero,add_zero,←j,pow_mul]
    apply squared i.ne_zero
    intro x t
    simp only [sumShift,map_sub,map_add,map_one,(w x t).2.2,k x t]
    norm_num
  · obtain ⟨b,j,s⟩ := shape (P:=P) i.ne_zero 1 (fun _ t => transport i u h t)
    norm_num at j s
    refine ⟨0,b,0,by omega,?_,by simpa using s⟩
    simp only [mul_zero,add_zero,pow_zero]
    rw [←one_pow F.natDegree]
    apply squared i.ne_zero
    intro x t
    have v := transport i u h t
    simp only [sumShift,map_sub,map_add,map_one,(w x t).2.2,pow_succ _ 2,v]
    norm_num
  obtain ⟨c,j,s⟩ := shape (P:=P) i.ne_zero 2 (fun _ t => transport i u h t)
  norm_num at j s
  refine ⟨0,0,c,by omega,?_,by simpa using s⟩
  rw [mul_zero,zero_add,←j]
  apply squared i.ne_zero
  intro x t
  rw [sumShift,map_sub,map_add,map_one,(w x t).2.2,imaginary _ (transport i u h t),map_ofNat]

#print axioms Profile
#print axioms single
end
end SigmaGodwit

/- Multiplication of projected factors and their simultaneous norm exponents. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)

lemma merge (f : F≠0) (g : G≠0) (s : Profile F P R) (t : Profile G P R) :
    Profile (F*G) P R := by
  obtain ⟨a,b,c,i,j,e⟩ := s
  obtain ⟨x,y,z,k,l,h⟩ := t
  refine ⟨a+x,b+y,c+z,by rw [natDegree_mul f g];omega,?_,?_⟩
  · rw [SigmaAvocet.add_value f g,mul_pow,j,l,←pow_add]
    congr 1
    omega
  have b : (F.map ι)*(G.map ι)≠0 :=
    mul_ne_zero (mt (Polynomial.map_eq_zero ι).mp f) (mt (Polynomial.map_eq_zero ι).mp g)
  unfold image at e h ⊢
  rw [Polynomial.map_mul,roots_mul b,Multiset.map_add,Multiset.prod_add,e,h,
    pow_add,pow_add,pow_add]
  ring

theorem profile (f : F≠0) (w : Torsion F P R) : Profile F P R := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F h =>
    refine ⟨0,0,0,by simp [natDegree_eq_zero_of_isUnit h],
      by simp [SigmaAvocet.constant_value h],?_⟩
    have u : (F.map ι).roots.card=0 := by
      rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,
        natDegree_map_eq_of_injective (RingHom.injective ι),natDegree_eq_zero_of_isUnit h]
    simp [image,Multiset.card_eq_zero.mp u]
  | mul F G f₀ i ih =>
    refine merge i.ne_zero f₀ (single i ?_) (ih f₀ ?_)
    · intro x h
      exact w x (by rw [map_mul,h,zero_mul])
    intro x h
    exact w x (by rw [map_mul,h,mul_zero])

#print axioms merge
#print axioms profile
end
end SigmaGodwit

/- Exact exponents in the norm of the implicit equation in the monic coordinate. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)
open SigmaAvocet (Top Tame constraint outer proportional)
variable {a b : ℚ}

lemma map_gap (P R : ℚ[X]) :
    (SigmaAvocet.gap P R).map ι = gap (P.map ι) (R.map ι) := by
  simp [SigmaAvocet.gap,gap]

theorem norm_data (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P m a) (r : Top R n b) (d : m< n) :
    ∃ j k : ℕ, ∃ u : ℂ,u≠0 ∧ m+n=2*(j+k) ∧ m≤2*j ∧
      nm (implicit (P.map ι) (R.map ι))=C u*lin^(2*j)*(X^2+1)^j*(X^4+1)^k := by
  have h : Top (P+R) n b := by rw [add_comm];exact r.inc (p.deg.trans_lt d)
  obtain ⟨_,_,g⟩ := outer p r h
  have i := (constraint w p r h).2
  have l := proportional w p r d
  have e : |value (SigmaAvocet.gap P R) (sumShift P R)|=3^n := by
    apply mul_right_cancel₀ (pow_ne_zero n (mul_pos r.pos (mul_pos p.pos r.pos)).ne')
    rw [i,mul_pow,mul_pow,l,pow_add,pow_add]
    ring
  obtain ⟨x,j,k,s,t,o⟩ := profile g.ne y
  rw [g.deg] at s
  rw [←sq_abs,e,←pow_mul] at t
  have v := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).injective t
  have f : (SigmaAvocet.gap P R).map ι≠0 := mt (Polynomial.map_eq_zero ι).mp g.ne
  rw [map_gap] at f o
  have de := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans p.deg
  obtain ⟨u,uz,z⟩ := norm_formula (P:=P.map ι) (by rw [de];exact p.hi) f
  refine ⟨j,k,u,uz,by omega,by omega,?_⟩
  rw [z,o,de,show 2*j=m+x by omega,pow_add]
  ring

#print axioms map_gap
#print axioms norm_data
end
end SigmaGodwit

/- Two explicit functions with prescribed norms on the affine curve. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def low : Quad := ⟨X^4+3*X^3+4*X^2+2*X,2*X+1⟩
def high : Quad := ⟨X^4-X^3-2*X,1-2*X⟩
def cube : Quad := ⟨-(X^4+X^3),1⟩
def comp (j k : ℕ) := low^j*high^k

lemma low_nm : nm low=lin^4*(X^2+1)^2 := by
  rw [nm,QuadraticAlgebra.norm_def]
  simp [low,cyc,lin]
  ring

lemma high_nm : nm high=(X^4+1)^2 := by
  rw [nm,QuadraticAlgebra.norm_def]
  simp [high,cyc,lin]
  ring

lemma low_high : low*high=cube^2 := by
  rw [sq]
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_mul]
    simp [low,high,cube,cyc,lin];ring
  · rw [QuadraticAlgebra.im_mul,QuadraticAlgebra.im_mul]
    simp [low,high,cube,cyc,lin];ring

lemma comp_nm (j k : ℕ) : nm (comp j k) =
    (lin^(2*j)*(X^2+1)^j*(X^4+1)^k)^2 := by
  rw [comp,nm_mul,nm_pow,nm_pow,low_nm,high_nm]
  simp only [mul_pow,←pow_mul]
  ring

lemma comp_eq (j : ℕ) : comp j j=cube^(2*j) := by
  rw [comp,←mul_pow,low_high,pow_mul]

lemma norm_square (e : nm h=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k) :
    nm (h^2)=C x^2*nm (comp j k) := by
  rw [nm_pow,e,comp_nm]
  ring

#print axioms low
#print axioms high
#print axioms cube
#print axioms comp
#print axioms low_nm
#print axioms high_nm
#print axioms low_high
#print axioms comp_nm
#print axioms comp_eq
#print axioms norm_square
end
end SigmaGodwit

/- The seven relevant abscissas have two different ordinates. The conjugate point lies off the cubic graph. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def supp (x : ℂ) := (x+1)*(x^2+1)*(x^4+1)=0
def on (x : ℂ) := (x+1)*x^3

lemma support (b : (nm (comp j k)).eval x=0) : supp x := by
  rw [comp_nm] at b
  simp only [eval_pow,eval_mul,eval_add,lin,eval_X,eval_one] at b
  by_contra bad
  unfold supp at bad
  simp only [mul_ne_zero_iff] at bad
  exact (pow_ne_zero _ (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ bad.1.1) (pow_ne_zero _ bad.1.2))
    (pow_ne_zero _ bad.2))) b

lemma supp.place (b : supp x) : Sheet x (on x) := by
  unfold supp at b
  simp [Sheet,cyc,lin,on]
  linear_combination (x+1)*b

lemma supp.clear (b : supp x) : other x (on x)≠on x := by
  intro e
  have h : (-2:ℂ)*x^4-2*x^3-x^2-x-1=0 := by
    simp [other,cyc,on] at e
    linear_combination e
  unfold supp at b
  have f : (85:ℂ)=0 := by
    linear_combination (13*x^6-6*x^5-24*x^4+35*x^3-12*x^2+24*x-9)*h +
      (26*x^3-12*x^2-61*x+76)*b
  norm_num at f

lemma supp.model (b : supp x) (j k : ℕ) : atPt b.place.flip (comp j k)≠0 := by
  have h : atPt b.place.flip cube≠0 := by
    rw [at_def]
    change (-(X^4+X^3):ℂ[X]).eval x+(1:ℂ[X]).eval x*other x (on x)≠0
    intro e
    simp only [eval_neg,eval_add,eval_pow,eval_X,eval_one,one_mul] at e
    apply b.clear
    unfold on at *
    linear_combination e
  have v : atPt b.place.flip low * atPt b.place.flip high≠0 := by
    rw [←map_mul,low_high,map_pow]
    exact pow_ne_zero _ h
  rw [comp,map_mul,map_pow,map_pow]
  obtain ⟨l,u⟩ := mul_ne_zero_iff.mp v
  exact mul_ne_zero (pow_ne_zero _ l) (pow_ne_zero _ u)

#print axioms supp
#print axioms on
#print axioms support
#print axioms supp.place
#print axioms supp.clear
#print axioms supp.model
end
end SigmaGodwit

/- The actual equation and the model have all their zeros on the same sheet. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def Touch (P R : ℂ[X]) :=
  ∀ z : ℂ,(gap P R).eval z=0 → R.eval z=P.eval z^3

lemma from_hit (a : Sheet x y) (e : Touch P R) (w : P.eval z=x)
    (g : lin.eval x*R.eval z=y) : y=on x := by
  by_cases t : lin.eval x=0
  · rw [←g,t,zero_mul]
    simp [lin] at t
    simp [on,t]
  have r : (gap P R).eval z=0 := by
    rw [gap_eval,w]
    apply (mul_left_cancel₀ t)
    rw [mul_zero,←local_eq a,g,sub_self,zero_mul]
  rw [←g,e z r,w]
  simp [lin,on]

lemma off (p : 0< P.natDegree) (e : Touch P R) (b : supp x) :
    atPt b.place.flip (implicit P R)≠0 := by
  intro t
  obtain ⟨z,v,g⟩ := hit _ p t
  exact b.clear (from_hit b.place.flip e v g)

lemma orient (p : 0< P.natDegree) (e : Touch P R) (j k : ℕ) :
    IsCoprime (nm (comp j k)) (tr ((implicit P R)^2*comp j k)) := by
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  simp only [coe_aeval_eq_eval]
  apply or_iff_not_imp_left.mpr
  intro t
  have u := not_ne_iff.mp t
  have b := support u
  have z := b.model j k
  rw [at_nm b.place] at u
  have r := (mul_eq_zero.mp u).resolve_right z
  rw [at_tr b.place,map_mul,r,mul_zero,zero_add,map_mul,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (off p e b)) z

lemma comparison (p : 0< P.natDegree) (e : Touch P R)
    (z : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k) :
    nm (comp j k) ∣ ((implicit P R)^2).im*(comp j k).re -
      ((implicit P R)^2).re*(comp j k).im := by
  refine divides ?_ (orient p e j k)
  rw [norm_square z]
  exact dvd_mul_left _ _

#print axioms Touch
#print axioms from_hit
#print axioms off
#print axioms orient
#print axioms comparison
end
end SigmaGodwit

/- Track one specified coefficient even when that coefficient vanishes. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def Rank (P : ℂ[X]) (d : ℕ) (x : ℂ) :=
  P.natDegree≤ d ∧ P.coeff d=x

lemma Rank.add (a : Rank P i x) (b : Rank R i y) : Rank (P+R) i (x+y) :=
  ⟨(natDegree_add_le _ _).trans (max_le a.1 b.1),by rw [coeff_add,a.2,b.2]⟩

lemma Rank.sub (a : Rank P i x) (b : Rank R i y) : Rank (P-R) i (x-y) :=
  ⟨(natDegree_sub_le _ _).trans (max_le a.1 b.1),by rw [coeff_sub,a.2,b.2]⟩

lemma Rank.mul (a : Rank P i x) (b : Rank R j y) : Rank (P*R) (i+j) (x*y) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add a.1 b.1),
    by rw [coeff_mul_add_eq_of_natDegree_le a.1 b.1,a.2,b.2]⟩

lemma Rank.cut (a : Rank P i x) : Cut 1 P i :=
  Or.inr (by simpa using a.1)

lemma rank_low (a : Cut 1 P (i-1:ℤ)) : Rank P i 0 := by
  rcases a with rfl|a
  · simp [Rank]
  have l : P.natDegree< i := by simp at a;omega
  exact ⟨l.le,coeff_eq_zero_of_natDegree_lt l⟩

lemma Rank.ignore (a : Rank P i x) (b : Cut 1 R (i-1:ℤ)) : Rank (P+R) i x := by
  simpa using a.add (rank_low b)

lemma Rank.unscale (a : Rank (X^k*P) i x) : Cut 1 P (i-k:ℤ) := by
  by_cases e : P=0
  · exact Or.inl e
  have h := a.1
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) e,natDegree_X_pow] at h
  exact Or.inr (by simp;omega)

lemma Rank.force (a : Rank P i x) (b : P≠0) (d : P.natDegree=i) : x≠0 := by
  rw [←a.2,←d,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr b

lemma rank_cancel (a : Rank P i x) (b : P=0) : x=0 := by
  rw [←a.2,b,coeff_zero]

#print axioms Rank
#print axioms Rank.add
#print axioms Rank.sub
#print axioms Rank.mul
#print axioms Rank.cut
#print axioms rank_low
#print axioms Rank.ignore
#print axioms Rank.unscale
#print axioms Rank.force
#print axioms rank_cancel
end
end SigmaGodwit

/- Compute the first possible contribution of the second coordinate in products and powers. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

def Peak (h : Quad) (s d : ℕ) (a b : ℂ) :=
  Rank h.re d a ∧ Rank (X^s*h.im) d b

lemma Peak.mul (r : 2< s) (p : Peak h s i a b) (q : Peak g s j c e) :
    Peak (h*g) s (i+j) (a*c) (a*e+b*c) := by
  rw [Peak,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  constructor
  · apply (p.1.mul q.1).ignore
    exact ((((lin_cut 1).mul (cyc_cut 1)).neg.mul p.2.unscale).mul q.2.unscale).up
      (by omega)
  · rw [mul_add,mul_add,mul_left_comm _ h.re,←mul_assoc (X^s) h.im]
    apply ((p.1.mul q.2).add (p.2.mul q.1)).ignore
    have d : Cut 1 (X^s) s := Or.inr (by simp)
    exact (d.mul (((cyc_cut 1).neg.mul p.2.unscale).mul q.2.unscale)).up (by omega)

lemma unit_peak (s : ℕ) : Peak 1 s 0 1 0 := by
  change Rank 1 0 1 ∧ Rank (X^s*0) 0 0
  simp [Rank]

lemma Peak.power (r : 2< s) (p : Peak h s d 1 b) (i : ℕ) :
    Peak (h^i) s (i*d) 1 (i*b) := by
  induction i with
  | zero => simpa using unit_peak s
  | succ i ih =>
    rw [pow_succ,Nat.succ_mul]
    convert Peak.mul r ih p using 1 <;> push_cast <;> ring

lemma Peak.minus (p : Peak h s d a b) : Peak (-h) s d (-a) (-b) := by
  have l {P : ℂ[X]} {x : ℂ} (h : Rank P d x) : Rank (-P) d (-x) := by
    simpa [Rank] using h
  rw [Peak,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,mul_neg]
  exact ⟨l p.1,l p.2⟩

#print axioms Peak
#print axioms Peak.mul
#print axioms unit_peak
#print axioms Peak.power
#print axioms Peak.minus
end
end SigmaGodwit

/- The leading coefficient of the shifted second coordinate is sensitive to imbalance, then to the common multiplicity. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma rank_four : Rank (X^4:ℂ[X]) 4 1 := by simp [Rank]
lemma rank_three : Rank (X^3:ℂ[X]) 3 1 := by simp [Rank]

lemma low_peak : Peak low 3 4 1 2 := by
  change Rank (X^4+3*X^3+4*X^2+2*X) 4 1 ∧ Rank (X^3*(2*X+1)) 4 2
  constructor
  · rw [add_assoc,add_assoc]
    apply rank_four.ignore
    have l : (3*X^3+(4*X^2+2*X):ℂ[X]).natDegree≤3 := by compute_degree!
    exact Or.inr (by push_cast;omega)
  · rw [show (X^3*(2*X+1):ℂ[X])=C 2*X^4+X^3 by rw [map_ofNat];ring]
    have u : Rank (C 2*X^4:ℂ[X]) 4 2 := by
      constructor
      · compute_degree!
      · simp [coeff_C_mul]
    exact u.ignore (by simpa using rank_three.cut)

lemma high_peak : Peak high 3 4 1 (-2) := by
  change Rank (X^4-X^3-2*X) 4 1 ∧ Rank (X^3*(1-2*X)) 4 (-2)
  constructor
  · rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc]
    apply rank_four.ignore
    have l : (-X^3+-(2*X):ℂ[X]).natDegree≤3 := by compute_degree!
    exact Or.inr (by push_cast;omega)
  · rw [show (X^3*(1-2*X):ℂ[X])=C (-2)*X^4+X^3 by rw [map_neg,map_ofNat];ring]
    have u : Rank (C (-2)*X^4:ℂ[X]) 4 (-2) := by
      constructor
      · compute_degree!
      · simp [coeff_C_mul]
    exact u.ignore (by simpa using rank_three.cut)

lemma neg_cube : Peak (-cube) 4 4 1 (-1) := by
  change Rank (-(-(X^4+X^3))) 4 1 ∧ Rank (X^4*(-1)) 4 (-1)
  rw [neg_neg,mul_neg,mul_one]
  exact ⟨rank_four.ignore (by simpa using rank_three.cut),by simp [Rank]⟩

lemma at_three (j k : ℕ) : Peak (comp j k) 3 (4*(j+k)) 1 (2*(j:ℂ)-2*k) := by
  have w := Peak.mul (by decide : 2<3)
    (Peak.power (by decide) low_peak j) (Peak.power (by decide) high_peak k)
  rw [comp]
  convert w using 1 <;> ring

lemma at_four (j : ℕ) : Peak (comp j j) 4 (4*(j+j)) 1 (-(2*(j:ℂ))) := by
  have w := Peak.power (by decide) neg_cube (2*j)
  rw [pow_mul,neg_sq,←pow_mul,←comp_eq] at w
  convert w using 1 <;> push_cast <;> ring

#print axioms rank_four
#print axioms rank_three
#print axioms low_peak
#print axioms high_peak
#print axioms neg_cube
#print axioms at_three
#print axioms at_four
end
end SigmaGodwit

/- A small cross product divisible by the norm is zero. Compare the resulting leading coefficients. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma Rank.nz (a : Rank P d x) (u : x≠0) : P≠0 ∧ P.natDegree=d := by
  have b : P≠0 := fun f => u (rank_cancel a f)
  exact ⟨b,le_antisymm a.1 (not_lt.mp fun l => u (a.2.symm.trans
    (coeff_eq_zero_of_natDegree_lt l)))⟩

lemma Peak.conj (p : Peak h s d a b) (r : 2< s) : Peak (star h) s d a (-b) := by
  rw [Peak,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,mul_neg]
  refine ⟨p.1.ignore ?_,?_⟩
  · exact ((cyc_cut 1).neg.mul p.2.unscale).up (by omega)
  · simpa [Rank] using p.2

lemma Peak.norm (p : Peak h s d a b) (r : 2< s) : Rank (nm h) (d+d) (a*a) := by
  have e := (Peak.mul r p (p.conj r)).1
  rw [mul_conj] at e
  exact e

lemma small (r : 0< s) (t : Rank (X^s*P) d x)
    (_q : F≠0) (l : F.natDegree=d) (f : F ∣ P) : P=0 := by
  by_contra b
  have i := t.1
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) b,natDegree_X_pow] at i
  have := natDegree_le_of_dvd f b
  omega

theorem transfer (r : 2< s) (p : Peak h s d a b) (q : Peak g s d 1 e)
    (l : nm g ∣ h.im*g.re-h.re*g.im) (z : nm h=C x^2*nm g) (v : x≠0) :
    a≠0 ∧ b=a*e := by
  obtain ⟨i,j⟩ := (q.norm r).nz (by norm_num)
  have hne := mul_ne_zero (pow_ne_zero 2 (C_ne_zero.mpr v)) i
  have m : (nm h).natDegree=d+d := by
    rw [z,natDegree_mul (pow_ne_zero 2 (C_ne_zero.mpr v)) i,natDegree_pow,natDegree_C,j]
    omega
  have az := (p.norm r).force (z.symm ▸ hne) m
  have t : Rank (X^s*(h.im*g.re-h.re*g.im)) (d+d) (b*1-a*e) := by
    rw [mul_sub,←mul_assoc,mul_left_comm _ h.re]
    exact (p.2.mul q.1).sub (p.1.mul q.2)
  have h0 := small (by omega) t i j l
  have := rank_cancel t (by rw [h0,mul_zero])
  rw [mul_one,sub_eq_zero] at this
  exact ⟨(mul_ne_zero_iff.mp az).1,this⟩

#print axioms Rank.nz
#print axioms Peak.conj
#print axioms Peak.norm
#print axioms small
#print axioms transfer
end
end SigmaGodwit

/- A column budget forces vanishing at either of the two critical degrees. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma quiet (l : s*m < m+n) (p : 0< m)
    (a : Box m n h ((m:ℤ)*d)) :
    Peak h s d (h.re.coeff d) 0 := by
  constructor
  · refine ⟨?_,rfl⟩
    by_cases g : h.re=0
    · simp [g]
    have b := a.1.degree g
    exact_mod_cast (le_of_mul_le_mul_left b (show (0:ℤ)< m by exact_mod_cast p))
  by_cases g : h.im=0
  · simp [Rank,g]
  have b := a.2.degree g
  have k : s+h.im.natDegree< d := by
    apply lt_of_mul_lt_mul_left _ p.le
    have t : (s:ℤ)*m < (m:ℤ)+n := by exact_mod_cast l
    have f : (m:ℤ)*(s+h.im.natDegree)<(m:ℤ)*d := by
      rw [mul_add,mul_comm (m:ℤ) s]
      omega
    exact_mod_cast f
  have t : (X^s*h.im).natDegree< d := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) g,natDegree_X_pow]
    exact k
  exact ⟨t.le,coeff_eq_zero_of_natDegree_lt t⟩

lemma silence (p : 0< P.natDegree) (l : P.natDegree≤ R.natDegree)
    (v : s*P.natDegree < P.natDegree+R.natDegree)
    (z : P.natDegree+R.natDegree=2*(j+k)) :
    ∃ a : ℂ,Peak (implicit P R^2) s (4*(j+k)) a 0 := by
  have f := Box.mul l (frame l) (frame l)
  rw [←sq,←mul_add] at f
  have d : (P.natDegree:ℤ)+R.natDegree+(P.natDegree+R.natDegree)=(↑(4*(j+k):ℕ):ℤ) := by
    omega
  rw [d] at f
  exact ⟨_,quiet v p f⟩

lemma vanish (p : 0< P.natDegree) (l : P.natDegree≤ R.natDegree)
    (v : s*P.natDegree< P.natDegree+R.natDegree)
    (t : Touch P R) (z : P.natDegree+R.natDegree=2*(j+k)) (u : x≠0)
    (f : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k)
    (r : 2< s) (g : Peak (comp j k) s (4*(j+k)) 1 e) : e=0 := by
  obtain ⟨a,w⟩ := silence p l v z
  obtain ⟨b,c⟩ := transfer r w g (comparison p t f) (norm_square f) u
  exact (mul_eq_zero.mp c.symm).resolve_left b

#print axioms quiet
#print axioms silence
#print axioms vanish
end
end SigmaGodwit

/- Beyond the ratio two, the two cyclotomic multiplicities agree and the degree ratio cannot exceed three. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

theorem threshold (p : 0< P.natDegree) (l : 2*P.natDegree< R.natDegree)
    (t : Touch P R) (z : P.natDegree+R.natDegree=2*(j+k)) (u : x≠0)
    (f : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k) :
    j=k ∧ P.natDegree+R.natDegree=4*j ∧ R.natDegree≤3*P.natDegree := by
  have b := vanish p (by omega : P.natDegree≤ R.natDegree)
    (by omega : 3*P.natDegree< P.natDegree+R.natDegree)
    t z u f (by decide) (at_three j k)
  have h := mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) (sub_eq_zero.mp b)
  have e : j=k := by exact_mod_cast h
  subst k
  refine ⟨rfl,by omega,?_⟩
  by_contra! v
  have a := vanish p (by omega : P.natDegree≤ R.natDegree)
    (by omega : 4*P.natDegree< P.natDegree+R.natDegree)
    t z u f (by decide) (at_four j)
  have j0 : 0< j := by omega
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2:ℂ)≠0) (Nat.cast_ne_zero.mpr j0.ne')) a

#print axioms threshold
end
end SigmaGodwit

/- The geometric conclusion over rational parameters under the arithmetic support hypotheses. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)
open SigmaAvocet (Top Tame constraint outer proportional)
variable {a b : ℚ}

lemma lift_touch (y : Torsion (SigmaAvocet.gap P R) P R) :
    Touch (P.map ι) (R.map ι) := by
  intro z e
  rw [←map_gap,eval_map_algebraMap] at e
  rw [eval_map_algebraMap,eval_map_algebraMap]
  exact (y z e).2.2

theorem beyond (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P m a) (r : Top R n b) (d : 2*m< n) :
    n≤3*m ∧ ∃ j : ℕ, m+n=4*j ∧
      image ((SigmaAvocet.gap P R).map ι) (P.map ι) =
        lin^(2*j-m)*(X^2+1)^j*(X^4+1)^j := by
  obtain ⟨j,k,u,uz,s,_,f⟩ := norm_data w y p r (by omega)
  have t := lift_touch y
  have dp := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans p.deg
  have dr := (natDegree_map_eq_of_injective (RingHom.injective ι) R).trans r.deg
  obtain ⟨e,g,l⟩ := threshold (P:=P.map ι) (by rw [dp];exact p.hi)
    (by rw [dp,dr];exact d) t (by rw [dp,dr];exact s) uz f
  subst k
  rw [dp,dr] at g l
  refine ⟨l,j,g,?_⟩
  have h : Top (P+R) n b := by rw [add_comm];exact r.inc (p.deg.trans_lt (by omega))
  obtain ⟨_,_,q⟩ := outer p r h
  have p0 := p.hi
  have a0 : (SigmaAvocet.gap P R).map ι≠0 := mt (Polynomial.map_eq_zero ι).mp q.ne
  rw [map_gap] at a0 ⊢
  obtain ⟨v,vz,qv⟩ := norm_formula (P:=P.map ι) (by omega) a0
  rw [dp] at qv
  have x := qv.symm.trans f
  have p1 := (parts (gap (P.map ι) (R.map ι)) (P.map ι)).1
  have p2 : lin.Monic := by simpa [lin] using (monic_X_add_C (1:ℂ))
  have p3 : (X^2+1:ℂ[X]).Monic := by simpa using monic_X_pow_add_C (1:ℂ) (by decide : 2≠0)
  have p4 : (X^4+1:ℂ[X]).Monic := by simpa using monic_X_pow_add_C (1:ℂ) (by decide : 4≠0)
  have lc := congrArg leadingCoeff x
  simp only [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_C,p1.leadingCoeff,
    p2.leadingCoeff,p3.leadingCoeff,p4.leadingCoeff,one_pow,mul_one] at lc
  subst v
  apply mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr uz) (pow_ne_zero m p2.ne_zero))
  have hx : lin^(2*j) = lin^m*lin^(2*j-m) := by rw [←pow_add];congr 1;omega
  rw [x,hx]
  ring

#print axioms lift_touch
#print axioms beyond
end
end SigmaGodwit

/- A one-unit improvement for the difference of determinants with matching top terms. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

open Finset

lemma box_diff_prod {ι : Type} (l : m≤ n) (s : Finset ι) (a f : ι → Quad) (b : ι → ℤ)
    (u : ∀ i,Box m n (a i) (b i)) (v : ∀ i,Box m n (f i) (b i))
    (t : ∀ i,Box m n (a i-f i) (b i-1)) :
    Box m n ((∏ j ∈ s,a j)-(∏ j ∈ s,f j)) ((∑ j ∈ s,b j)-1) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty,sub_self]; exact box_zero
  | @insert j s jn ih =>
    rw [sum_insert jn,prod_insert jn,prod_insert jn,
      show a j*(∏ i ∈ s,a i)-f j*(∏ i ∈ s,f i)=
        a j*((∏ i ∈ s,a i)-(∏ i ∈ s,f i))+(a j-f j)*(∏ i ∈ s,f i) by ring]
    exact ((Box.mul l (u j) ih).up (by omega)).add
      ((Box.mul l (t j) (box_prod l s f b fun i _ => v i)).up (by omega))

lemma box_diff (l : m≤ n) (M N : Matrix (Fin d) (Fin d) Quad) (b : Fin d → ℤ)
    (u : ∀ i j,Box m n (M i j) (b j+j.val-i.val))
    (v : ∀ i j,Box m n (N i j) (b j+j.val-i.val))
    (t : ∀ i j,Box m n (M i j-N i j) (b j+j.val-i.val-1)) :
    Box m n (M.det-N.det) ((∑ j,b j)-1) := by
  rw [Matrix.det_apply',Matrix.det_apply',←sum_sub_distrib]
  apply box_sum
  intro e _
  rw [←mul_sub]
  have a := box_diff_prod l univ (fun j => M (e j) j) (fun j => N (e j) j)
    (fun j => b j + j.val - (e j).val) (fun j => u _ j) (fun j => v _ j) (fun j => t _ j)
  rw [sum_sub_distrib,sum_add_distrib,Equiv.sum_comp e (fun i => (i.val : ℤ)),
    add_sub_cancel_right] at a
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h
  · simpa [h] using a
  · simpa [h] using a.neg

#print axioms box_diff_prod
#print axioms box_diff
end
end SigmaGodwit

/- Replacing the top polynomial by one with the same leading coefficient preserves the initial form. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

lemma right_drop (b : k≤ n) (l : R.coeff n=F.coeff n) :
    Box m n ((rhs R).coeff k-(rhs F).coeff k) (m+n-k-1:ℤ) := by
  rw [rhs,rhs,coeff_sub,coeff_sub,sub_sub_sub_cancel_right,coeff_C_mul,
    coeff_C_mul,coeff_map,coeff_map]
  rcases eq_or_lt_of_le b with rfl|h
  · rw [l,sub_self]
    exact box_zero
  rw [←mul_sub,←map_sub]
  change Box m n (hold lin * hold (C _)) _
  rw [←map_mul]
  exact box_hold (((lin_cut m).mul (scalar _)).up (by omega))

lemma entry_drop (P : ℂ[X]) (l : R.coeff n=F.coeff n) (i j : Fin (m+n)) :
    Box m n (sylvester (lhs P) (rhs R) m n i j - sylvester (lhs P) (rhs F) m n i j)
      (allowance m n j + j.val - i.val - 1) := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_left,allowance,Fin.val_castAdd,
      j.isLt,ite_true,Set.mem_Icc]
    split
    · exact (right_drop (by omega) l).up (by omega)
    · rw [sub_self]; exact box_zero
  | right j =>
    simp only [sylvester,Matrix.of_apply,Fin.addCases_right,sub_self]
    exact box_zero

lemma drop_form (u : P.natDegree=m) (v : R.natDegree=n) (w : F.natDegree=n)
    (l : m≤ n) (a : R.leadingCoeff=F.leadingCoeff) :
    Box m n (implicit P R-implicit P F) ((m:ℤ)*(m+n)-1) := by
  have t : R.coeff n=F.coeff n := by rwa [leadingCoeff,leadingCoeff,v,w] at a
  unfold implicit
  rw [u,v,w,←total]
  exact box_diff l _ _ _ (entry P R) (entry P F) (entry_drop P t)

#print axioms right_drop
#print axioms entry_drop
#print axioms drop_form
end
end SigmaGodwit

/- Reduction modulo P−X for the square and the exact resultant of a constant. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad}

def square : Quad := hold (lin*X^2)-root
def factor (P : ℂ[X]) := C (hold lin)*(P.map base+C (hold X))

lemma exact_form (P : ℂ[X]) :
    rhs (P^2)=C square + lhs P * factor P := by
  rw [rhs,lhs,factor,square,map_sub,map_mul,map_pow,map_mul,map_pow,Polynomial.map_pow]
  ring

lemma factor_deg (P : ℂ[X]) : (factor P).natDegree≤ P.natDegree := by
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_add_le _ _).trans (max_le natDegree_map_le (by simp))

theorem exact_square (p : 0< P.natDegree) :
    implicit P (P^2)=base (P.leadingCoeff^(2*P.natDegree))*square^P.natDegree := by
  have a : (lhs P).natDegree≤ P.natDegree := by
    rw [lhs,natDegree_sub_C]
    exact natDegree_map_le
  have b : (factor P).natDegree+P.natDegree ≤ 2*P.natDegree := by
    have := factor_deg P
    omega
  have c : (lhs P).coeff P.natDegree=base P.leadingCoeff := by
    simp [lhs,coeff_C,p.ne']
  rw [implicit,natDegree_pow,exact_form,resultant_add_mul_right _ _ _ _ _ b a,
    resultant_C_right,c,map_pow]

lemma square_peak : Peak square 3 3 1 (-1) := by
  change Rank (lin*X^2-0) 3 1 ∧ Rank (X^3*(0-1)) 3 (-1)
  rw [sub_zero,zero_sub,mul_neg,mul_one,lin,add_mul,one_mul,←pow_succ']
  have q : Cut 1 (X^2) (↑(3:ℕ)-1:ℤ) := Or.inr (by simp)
  exact ⟨rank_three.ignore q,by simp [Rank]⟩

#print axioms square
#print axioms factor
#print axioms exact_form
#print axioms factor_deg
#print axioms exact_square
#print axioms square_peak
end
end SigmaGodwit
