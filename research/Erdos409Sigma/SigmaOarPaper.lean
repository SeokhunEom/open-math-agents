import SigmaDyadicAll
import SigmaRecurrencePure

/-! Arithmetic in the local ring at three. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
local instance three : Fact (Nat.Prime 3) := ⟨by decide⟩

def Int3 (x : ℚ) := padicNorm 3 x ≤ 1

lemma Int3.add (a : Int3 x) (b : Int3 y) : Int3 (x+y) :=
  padicNorm.nonarchimedean.trans (max_le a b)

lemma Int3.neg (a : Int3 x) : Int3 (-x) := by
  unfold Int3;rw [padicNorm.neg];exact a

lemma Int3.sub (a : Int3 x) (b : Int3 y) : Int3 (x-y) := by
  rw [sub_eq_add_neg];exact a.add b.neg

lemma Int3.mul (a : Int3 x) (b : Int3 y) : Int3 (x*y) := by
  unfold Int3
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) a).trans b

lemma Int3.nat (j : ℕ) : Int3 j := padicNorm.of_nat _

lemma Int3.ofInt (j : ℤ) : Int3 j := padicNorm.of_int _

lemma Int3.num (j : ℕ) [j.AtLeastTwo] : Int3 (OfNat.ofNat j) := by
  simpa only [Nat.cast_ofNat] using nat (OfNat.ofNat j)

lemma Int3.zero : Int3 0 := by simpa using nat 0
lemma Int3.one : Int3 1 := by simpa using nat 1

lemma Int3.pow (a : Int3 x) (j : ℕ) : Int3 (x^j) := by
  induction j with
  | zero => rw [pow_zero]; exact one
  | succ j ih => rw [pow_succ];exact ih.mul a

lemma cost : padicNorm 3 3=1/3 := by
  simpa using padicNorm.padicNorm_p (p:=3) (by decide)

lemma Int3.small (a : Int3 x) : padicNorm 3 (3*x)≤1/3 := by
  rw [padicNorm.mul,cost]
  exact mul_le_of_le_one_right (by norm_num) a

end
end SigmaTern

/-! A rational congruence modulo a power of three with its exact lifting rule. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three

def E (d x y : ℚ) := Int3 ((x-y)/d)

lemma E.out (h : E d x y) (n : d≠0 := by norm_num) :
    ∃ t : ℚ,Int3 t ∧ x=y+d*t := by
  exact ⟨_,h,by rw [mul_div_cancel₀ _ n];ring⟩

lemma E.symm (h : E d x y) : E d y x := by
  unfold E at *
  rw [←neg_sub,neg_div]
  exact h.neg

lemma E.trans (h : E d x y) (k : E d y z) : E d x z := by
  show Int3 _
  rw [show (x-z)/d=(x-y)/d+(y-z)/d by ring]
  exact Int3.add h k

lemma E.add (h : E d x y) (k : E d u v) : E d (x+u) (y+v) := by
  show Int3 _
  rw [show (x+u-(y+v))/d=(x-y)/d+(u-v)/d by ring]
  exact Int3.add h k

lemma E.scale (h : E d x y) (a : Int3 z) : E d (z*x) (z*y) := by
  show Int3 _
  rw [show (z*x-z*y)/d=z*((x-y)/d) by ring]
  exact a.mul h

lemma E.left (h : E d x y) (a : Int3 d) (b : Int3 y) (n : d≠0 := by norm_num) :
    Int3 x := by
  obtain ⟨t,l,rfl⟩ := h.out n
  exact b.add (a.mul l)

lemma E.eq (a : x=y) : E d x y := by
  simpa [E,a] using Int3.zero

lemma unit_of (h : E 3 x y) (e : padicNorm 3 y=1) : padicNorm 3 x=1 := by
  obtain ⟨t,p,rfl⟩ := h.out
  have b := p.small.trans_lt (by norm_num : (1:ℚ)/3<1)
  rw [padicNorm.add_eq_max_of_ne ((b.trans_eq e.symm).ne' : padicNorm 3 y≠padicNorm 3 (3*t)),e,max_eq_left b.le]

end
end SigmaTern

/-! Identifying the two units and the maximal ideal at three. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three

macro "local_three" : tactic => `(tactic|
  (with_reducible repeat' first
    | assumption
    | exact Int3.one
    | exact Int3.zero
    | exact Int3.num _
    | exact Int3.ofInt _
    | exact Int3.nat _
    | refine Int3.neg ?_
    | refine Int3.pow ?_ _
    | refine Int3.sub ?_ ?_
    | refine Int3.add ?_ ?_
    | refine Int3.mul ?_ ?_))

macro "reduce_three" : tactic => `(tactic|
  (show Int3 _
   ring_nf
   local_three))

lemma E.difference (h : E d x y) (k : E d u v) : E d (x-u) (y-v) := by
  show Int3 _
  rw [show (x-u-(y-v))/d=(x-y)/d-(u-v)/d by ring]
  exact Int3.sub h k

lemma E.div_left (h : E d (x*y) z) (a : padicNorm 3 x=1) :
    E d y (z/x) := by
  have n : x≠0 := by rintro rfl;norm_num at a
  show Int3 _
  rw [show (y-z/x)/d=((x*y-z)/d)/x by field_simp]
  unfold Int3
  rw [padicNorm.div,a,div_one]
  exact h

lemma Int3.div (h : Int3 x) (a : padicNorm 3 y=1) : Int3 (x/y) := by
  rw [Int3,padicNorm.div,a,div_one];exact h

lemma E.of_int (e : (d:ℚ)≠0) (p : (a:ℚ)-(b:ℚ)=d*(q:ℚ)) : E d a b := by
  rw [E,p,mul_div_cancel_left₀ _ e]
  exact Int3.ofInt _

lemma one (a : E 3 x 1) : padicNorm 3 x=1 := unit_of a padicNorm.one
lemma neg_one (a : E 3 x (-1)) : padicNorm 3 x=1 :=
  unit_of a (by rw [padicNorm.neg,padicNorm.one])

lemma tiny (h : E 3 x 0) : padicNorm 3 x≤1/3 := by
  obtain ⟨t,a,rfl⟩ := h.out
  rw [zero_add];exact a.small

lemma clash (h : E 3 x 0) (k : E 3 x 1) : False := by
  have y := tiny h; rw [one k] at y;norm_num at y

lemma pair (a : Int3 x) (b : Int3 y) : E 27 ((1+3*x+9*y)^3) (1+9*x) := by
  reduce_three

end
end SigmaTern

/-! Reduce a fraction with denominator prime to three and lift its residue to a rational identity. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three

lemma E.cancel (a : padicNorm 3 z=1) (h : E d (z*x) (z*y)) : E d x y := by
  have n : z≠0 := by rintro rfl;norm_num at a
  simpa only [mul_div_cancel_left₀ _ n] using h.div_left a

lemma E.solve (k : padicNorm 3 z=1) (h : E d x (z*y)) : E d (x/z) y := by
  have n : z≠0 := by rintro rfl;norm_num at k
  apply E.cancel k
  rwa [mul_div_cancel₀ _ n]

lemma at_int (h : 3∣q) : Int3 ((q:ℚ)/3) := by
  obtain ⟨t,rfl⟩ := h
  push_cast
  ring_nf
  exact Int3.ofInt _

lemma residue (h : q%3=2) : E 3 q (-1) := by
  have t := at_int (q:=q+1) (by omega)
  push_cast at t
  rwa [E,sub_neg_eq_add]

lemma residue_one (h : a%3=1) : E 3 a 1 := by
  have t := at_int (q:=a-1) (by omega)
  push_cast at t
  exact t

lemma choice {x : ℚ} (h : x*(q:ℚ)=(a:ℚ)) (y : ¬(3:ℤ)∣q) :
    E 3 x 0 ∨ E 3 x 1 ∨ E 3 x (-1) := by
  have k := (padicNorm.int_eq_one_iff (p:=3) q).mpr (by norm_num;exact y)
  rw [mul_comm] at h
  by_cases e : 3∣a
  · left
    apply E.cancel k
    rw [h,mul_zero,E,sub_zero]
    exact at_int e
  right
  have v : 3∣a-q ∨ 3∣a+q := by
    rcases (show a%3=1 ∨ a%3=2 by omega) with i|i <;>
      rcases (show q%3=1 ∨ q%3=2 by omega) with j|j <;> omega
  rcases v with p|p
  · left
    apply E.cancel k
    rw [h,mul_one]
    have t := at_int p
    push_cast at t
    exact t
  right
  apply E.cancel k
  rw [h,mul_neg_one,E,sub_neg_eq_add]
  have t := at_int p
  push_cast at t
  exact t

end
end SigmaTern

/-! The residue alternatives for a rational slope and the distinction between the two unit square classes. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three

lemma cases3 (x : ℚ) :
    E 3 x 0 ∨ E 3 x⁻¹ 0 ∨ E 3 x 1 ∨ E 3 x (-1) := by
  by_cases e : 3∣(x.den:ℤ)
  · have p : ¬3∣x.num := by
      intro y
      have t := Nat.dvd_gcd (Int.natCast_dvd.mp (show ((3:ℕ):ℤ)∣x.num by exact y))
        (Int.natCast_dvd_natCast.mp e)
      rw [x.reduced] at t
      omega
    have k := (padicNorm.int_eq_one_iff (p:=3) x.num).mpr p
    right;left
    apply E.cancel k
    have t : (x.num:ℚ)*x⁻¹=(x.den:ℚ) := by
      have n : x≠0 := fun z => p (by rw [z];simp)
      rw [←Rat.den_mul_eq_num,mul_assoc,mul_inv_cancel₀ n,mul_one]
    rw [t,mul_zero,E,sub_zero]
    simpa only [Int.cast_natCast] using at_int e
  have a : x*(↑(x.den:ℤ):ℚ)=(x.num:ℚ) := by rw [Int.cast_natCast,Rat.mul_den_eq_num]
  exact (choice a e).imp_right Or.inr

lemma unit_cases (h : padicNorm 3 x=1) : E 3 x 1 ∨ E 3 x (-1) := by
  rcases cases3 x with a|a|a
  · have p := tiny a;rw [h] at p;norm_num at p
  · have p := tiny a
    rw [←one_div,padicNorm.div,h,padicNorm.one] at p;norm_num at p
  exact a

lemma sq_unit (h : padicNorm 3 x=1) : E 3 (x^2) 1 := by
  rcases unit_cases h with y|y <;> obtain ⟨z,t,rfl⟩ := y.out <;> reduce_three

lemma minus_conflict (a : E 3 x 1) (b : E 3 x (-1)) : False := by
  have t : E 3 2 0 := by
    have h := a.symm.trans b
    rw [E,sub_neg_eq_add,one_add_one_eq_two] at h
    rwa [E,sub_zero]
  have d : padicNorm 3 2=1 := by
    simpa using (padicNorm.nat_eq_one_iff (p:=3) 2).mpr (by decide)
  have h := tiny t
  rw [d] at h
  norm_num at h

lemma incompatible (a : E 3 x 1) (b : E 3 (x*y^2) (-1)) : False := by
  have u := neg_one b
  rw [padicNorm.mul,one a,one_mul,sq,padicNorm.mul] at u
  have t := padicNorm.nonneg (p:=3) y
  have h : padicNorm 3 y=1 := by nlinarith
  apply minus_conflict _ b
  refine ((sq_unit h).scale (a.left (Int3.num _) Int3.one)).trans ?_
  rwa [mul_one]

end
end SigmaTern

/-! Use the zero of the following base to express the two quadratic charts exactly. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

def D (w : ℚ) := w^2+w+1
def S (w : ℚ) := 1/D w
def Hc (w : ℚ) := (2*w+1)/D w^2

lemma nz (w : ℚ) : D w≠0 := by unfold D;nlinarith [sq_nonneg (2*w+1)]

structure Step (P Q : ℚ[X]) (x y z m w : ℚ) : Prop where
  left : E 3 x (-1)
  right : E 3 y (-1)
  cof : E 3 z 1
  ne : m≠0
  pass : m*(x-w)=y
  lead : P.coeff 2=Q.coeff 2*m^4
  eval : z+1=P.coeff 2*(x-w)^2-Hc w*(x-w)+S w
  slope : P.coeff 1= -(2*w*P.coeff 2)-Hc w
  base : P.coeff 0=P.coeff 2*w^2+w*Hc w+S w-1
  nextSlope : Q.coeff 1*m^3=(2*w+1)*P.coeff 2-Hc w
  nextBase : Q.coeff 0*m^2=D w*P.coeff 2+S w-(2*w+1)*Hc w

lemma step (e : Transfer P Q q r a m) (l : q%3=2) (t : r%3=2) (u : a%3=1) :
    ∃ w,Step P Q q r a m w := by
  obtain ⟨p,j,o,i,h⟩ := e
  let w : ℚ := q-r/m
  have g : m*((q:ℚ)-w)=r := by simp only [w,sub_sub_cancel,mul_div_cancel₀ _ i]
  have y (x : ℚ) : nextVal P (w+x)=state Q (m*x) := by
    rw [h,show m*(w+x-q)+r=m*x by linarith]
  have k (x : ℚ) : (w+x)^2+(w+x)+1=x^2+2*(w+1/2)*x+D w := by unfold D;ring
  unfold nextVal state at y
  simp only [SigmaTurning.translate p,SigmaTurning.expansion j,k] at y
  obtain ⟨c,b,f,d⟩ := SigmaTurning.compare (by unfold D;ring) y
  have e₁ : P.eval w+1=S w := (eq_div_iff (nz w)).mpr c.value
  have e₂ : 2*P.coeff 2*w+P.coeff 1= -Hc w := by
    rw [Hc,←neg_div,eq_div_iff (pow_ne_zero 2 (nz w)),c.derive]
    ring
  refine ⟨w,residue l,residue t,residue_one u,i,g,b,?_,?_,?_,?_,?_⟩
  · have s := SigmaTurning.translate p w ((q:ℚ)-w)
    rw [add_sub_cancel,o,e₂] at s
    unfold quadEval at s
    linarith
  · linarith
  · have s := SigmaTurning.expansion p w
    unfold quadEval at s
    linear_combination e₁-s-w*e₂
  · rw [e₂] at f
    linarith
  rw [e₁,e₂] at d
  linarith

end
end SigmaTern

/-! Three possible residues of the contact point when the slope or its inverse is integral. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma E.prod (a : E d x y) (b : E d u v) (p : Int3 x) (t : Int3 v) :
    E d (x*u) (y*v) := by
  refine (b.scale p).trans ?_
  rw [mul_comm x v,mul_comm y v]
  exact a.scale t

lemma Step.point (e : Step P Q x y z m w) : w=x-y*m⁻¹ := by
  rw [←e.pass,←div_eq_mul_inv,mul_div_cancel_left₀ _ e.ne,sub_sub_cancel]

lemma Step.reverse (e : Step P Q x y z m w) (h : E 3 m⁻¹ 0) : E 3 w (-1) := by
  rw [e.point]
  simpa only [mul_zero,sub_zero] using
    e.left.difference (h.scale (e.right.left (Int3.num _) Int3.one.neg))

lemma Step.forward (e : Step P Q x y z m w) (h : E 3 m 1) : E 3 w 0 := by
  rw [e.point,←div_eq_mul_inv]
  have t : E 3 (y/m) (-1) := E.solve (one h) (by
    rw [mul_neg_one]
    obtain ⟨r,k,u⟩ := h.out
    refine e.right.trans ?_
    rw [u];reduce_three)
  simpa using e.left.difference t

lemma Step.flip (e : Step P Q x y z m w) (h : E 3 m (-1)) : E 3 w 1 := by
  rw [e.point,←div_eq_mul_inv]
  have t : E 3 (y/m) 1 := E.solve (neg_one h) (by rw [mul_one];exact e.right.trans h.symm)
  exact (e.left.difference t).trans (by reduce_three)

end
end SigmaTern

/-! A slope with inverse divisible by three forces a positive unit after rescaling. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma E.int (h : E 3 x y) (k : Int3 y) : Int3 x := h.left (Int3.num _) k

lemma E.nz (h : padicNorm 3 x=1) : x≠0 := by rintro rfl;norm_num at h

lemma E.norm (h : padicNorm 3 x=1) (n : ℕ) : padicNorm 3 (x^n)=1 := by
  induction n with
  | zero => rw [pow_zero,padicNorm.one]
  | succ n t => rw [pow_succ,padicNorm.mul,t,h,one_mul]

lemma E.inv (h : E d (x*y) 1) (e : padicNorm 3 x=1) : E d (1/x) y :=
  E.solve e h.symm

lemma standard (h : E 3 w (-1)) : E 3 (S w) 1 ∧ E 3 (Hc w) (-1) := by
  have d : E 3 (D w) 1 := by
    obtain ⟨g,a,rfl⟩ := h.out
    unfold D
    reduce_three
  refine ⟨E.solve (one d) (by rw [mul_one];exact d.symm),E.solve (E.norm (one d) 2) ?_⟩
  have p := (sq_unit (one d)).scale Int3.one.neg
  rw [mul_comm (_^2)] 
  refine E.trans ?_ p.symm
  obtain ⟨g,a,rfl⟩ := h.out
  reduce_three

lemma Step.U (e : Step P Q x y z m w) :
    P.coeff 2/m^2*y^2=z+1-S w+Hc w*(x-w) := by
  rw [e.eval]
  conv_lhs => rw [←e.pass]
  field_simp [e.ne]
  ring

lemma Step.big (e : Step P Q x y z m w) (h : E 3 m⁻¹ 0) : E 3 (P.coeff 2/m^2) 1 := by
  have j := e.reverse h
  obtain ⟨d,k⟩ := standard j
  have b := (e.left.difference j)
  rw [sub_self] at b
  have t := ((e.cof.add (E.eq (d:=3) (rfl : (1:ℚ)=1))).difference d).add
    (b.scale (k.int Int3.one.neg))
  rw [←e.U,mul_zero,add_zero,add_sub_cancel_right] at t
  apply E.cancel (E.norm (neg_one e.right) 2)
  rw [mul_one,mul_comm]
  exact t.trans (sq_unit (neg_one e.right)).symm

end
end SigmaTern

/-! A slope divisible by three forces the opposite unit after rescaling. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma Step.factor (e : Step P Q x y z m w) (h : E 3 m 0) :
    E 3 (m*w) 1 ∧ E 3 (m^2*D w) 1 := by
  have k := h.scale (e.left.int Int3.one.neg)
  rw [mul_zero,mul_comm] at k
  have t : E 3 (m*w) 1 := by
    rw [show m*w=m*x-y by linarith [e.pass]]
    simpa using k.difference e.right
  refine ⟨t,?_⟩
  rw [D,show m^2*(w^2+w+1)=(m*w)^2+m*(m*w+m) by ring]
  simpa [mul_comm] using (sq_unit (one t)).add
    (h.scale ((t.int Int3.one).add (h.int Int3.zero)))

lemma Step.small (e : Step P Q x y z m w) (h : E 3 m 0) : E 3 (P.coeff 2/m^2) (-1) := by
  obtain ⟨t,k⟩ := e.factor h
  let a := -(1/(m^2*D w))+(2*(m*w)+m)*y/(m^2*D w)^2
  have j : Int3 a :=
    (Int3.one.div (one k)).neg.add
      (((((Int3.num 2).mul (t.int Int3.one)).add (h.int Int3.zero)).mul
        (e.right.int Int3.one.neg)).div (E.norm (one k) 2))
  have b : E 3 (-S w+Hc w*(x-w)) 0 := by
    rw [show -S w+Hc w*(x-w)=m^2*a by
      unfold a S Hc
      rw [←e.pass];field_simp [e.ne,nz w]]
    have b₁ := h.scale ((h.int Int3.zero).mul j)
    rwa [mul_zero,mul_comm (m*a),←mul_assoc,←sq] at b₁
  apply E.cancel (E.norm (neg_one e.right) 2)
  rw [mul_comm _ (P.coeff 2/_),e.U,sub_eq_add_neg,add_assoc (z+1)]
  refine ((e.cof.add (E.eq rfl)).add b).trans ?_
  have i := (sq_unit (neg_one e.right)).scale Int3.one.neg
  rw [mul_comm (_^2)]
  exact E.trans (by reduce_three) i.symm

end
end SigmaTern

/-! A unit slope allows at most one factor of three in the leading denominators. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma pole {w : ℚ} (h : E 3 w 1) :
    E 3 (3*S w) 1 ∧ Int3 (3*Hc w) := by
  obtain ⟨a,p,rfl⟩ := h.out
  let y := 1+3*a+3*a^2
  have u : E 3 y 1 := by unfold y;reduce_three
  have f : D (1+3*a)=3*y := by unfold D y;ring
  rw [S,Hc,f,show 3*(1/(3*y))=1/y by field_simp [E.nz (one u)],show
    3*((2*(1+3*a)+1)/(3*y)^2)=(1+2*a)/y^2 by field_simp [E.nz (one u)];ring]
  exact ⟨E.solve (one u) (by rw [mul_one];exact u.symm),
    (Int3.one.add ((Int3.num 2).mul p)).div (E.norm (one u) 2)⟩

lemma normal (h : E 3 w 0) :
    E 27 (S w) (1-w) ∧ E 27 (Hc w) 1 := by
  have p : E 3 (D w) 1 := by
    obtain ⟨t,a,rfl⟩ := h.out
    unfold D
    reduce_three
  refine ⟨E.solve (one p) ?_,E.solve (E.norm (one p) 2) ?_⟩ <;>
    obtain ⟨t,a,rfl⟩ := h.out <;> unfold D <;> reduce_three

lemma Step.local_lead (e : Step P Q x y z m w) (h : padicNorm 3 m=1) :
    Int3 (3*P.coeff 2) ∧ Int3 (3*Q.coeff 2) := by
  have a : Int3 (x-w) := by
    rw [e.point,sub_sub_cancel,←div_eq_mul_inv]
    exact (e.right.int Int3.one.neg).div h
  have d : Int3 (3*S w) ∧ Int3 (3*Hc w) := by
    rcases unit_cases h with l|l
    · obtain ⟨y,k⟩ := normal (e.forward l)
      have v := (e.forward l).int Int3.zero
      exact ⟨(Int3.num 3).mul (y.left (Int3.num _) (Int3.one.sub v)),
        (Int3.num 3).mul (k.left (Int3.num _) Int3.one)⟩
    exact ⟨(pole (e.flip l)).1.int Int3.one,(pole (e.flip l)).2⟩
  have y₀ := (Int3.num 3).mul ((e.cof.int Int3.one).add Int3.one)
  have u₀ := ((y₀.sub d.1).add (d.2.mul a)).div (E.norm (neg_one e.right) 2)
  have i : Int3 (3*(P.coeff 2/m^2)) := by
    rw [show 3*(P.coeff 2/m^2)=(3*(z+1)-3*S w+3*Hc w*(x-w))/y^2 by
      apply (eq_div_iff (pow_ne_zero 2 (E.nz (neg_one e.right)))).mpr
      rw [mul_assoc,e.U];ring]
    exact u₀
  constructor
  · rw [←div_mul_cancel₀ (P.coeff 2) (pow_ne_zero 2 e.ne),←mul_assoc]
    exact i.mul (le_of_eq (E.norm h 2))
  rw [e.lead,show 3*(Q.coeff 2*m^4/m^2)=3*Q.coeff 2*m^2 by field_simp [e.ne]] at i
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero 2 e.ne)] using i.div (E.norm h 2)

end
end SigmaTern

/-! A nonunit slope puts a pole of order at least two at just one endpoint. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma steep (h : E 3 x 0) (a : padicNorm 3 (L*x^2)=1) : ¬Int3 (3*L) := by
  intro t
  have p := tiny h
  unfold Int3 at t
  rw [padicNorm.mul,cost] at t
  rw [padicNorm.mul,sq,padicNorm.mul] at a
  have k := mul_le_mul p p (padicNorm.nonneg _) (by norm_num)
  have y := mul_le_mul_of_nonneg_left k (padicNorm.nonneg (p:=3) L)
  linarith

lemma Step.asc (e : Step P Q x y z m w) (h : E 3 m 0) :
    Int3 (3*P.coeff 2) ∧ ¬Int3 (3*Q.coeff 2) := by
  have j := neg_one (e.small h)
  constructor
  · have k : Int3 (P.coeff 2/m^2) := j.le
    have t := k.mul ((h.int Int3.zero).pow 2)
    rw [div_mul_cancel₀ _ (pow_ne_zero _ e.ne)] at t
    exact (Int3.num _).mul t
  apply steep h
  rwa [e.lead,show Q.coeff 2*m^4/m^2=Q.coeff 2*m^2 by field_simp [e.ne]] at j

lemma Step.desc (e : Step P Q x y z m w) (h : E 3 m⁻¹ 0) :
    ¬Int3 (3*P.coeff 2) ∧ Int3 (3*Q.coeff 2) := by
  have j := one (e.big h)
  refine ⟨steep h (by rw [inv_pow,←div_eq_mul_inv];exact j),?_⟩
  have k : Int3 (P.coeff 2/m^2) := j.le
  have t := k.mul ((h.int Int3.zero).pow 2)
  rw [e.lead,show Q.coeff 2*m^4/m^2*(m⁻¹)^2=Q.coeff 2 by field_simp [e.ne]] at t
  exact (Int3.num _).mul t

end
end SigmaTern

/-! Adjacent transitions rule out nonunit interior slopes. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma turns (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m 0) (b : E 3 n⁻¹ 0) : False := by
  apply incompatible (y:=m*n) (f.big b)
  rw [show Q.coeff 2/n^2*(m*n)^2=P.coeff 2/m^2 by
    rw [e.lead];field_simp [e.ne,f.ne]]
  exact e.small a

lemma joint (e : Step P Q x y z m w) (f : Step Q R y X Y n t) :
    ¬E 3 m 0 ∧ ¬E 3 n⁻¹ 0 := by
  constructor
  · intro p
    rcases cases3 n with h|h|h|h
    · exact (e.asc p).2 (f.asc h).1
    · exact turns e f p h
    · exact (e.asc p).2 (f.local_lead (one h)).1
    exact (e.asc p).2 (f.local_lead (neg_one h)).1
  intro p
  rcases cases3 m with h|h|h|h
  · exact turns e f h p
  · exact (f.desc p).1 (e.desc h).2
  · exact (f.desc p).1 (e.local_lead (one h)).2
  exact (f.desc p).1 (e.local_lead (neg_one h)).2

end
end SigmaTern

/-! A positive unit residue gives two integral charts. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma Step.low (e : Step P Q x y z m w) (a : E 3 m 1) : E 3 (P.coeff 2) 0 := by
  have r := e.forward a
  obtain ⟨v,u⟩ := normal r
  have i := e.left.difference r
  rw [sub_zero] at i
  apply E.cancel (E.norm (neg_one i) 2)
  rw [mul_zero,mul_comm,show P.coeff 2*(x-w)^2=z+1+Hc w*(x-w)-S w by linarith [e.eval]]
  obtain ⟨A,b,b₁⟩ := v.out
  obtain ⟨B,c,c₁⟩ := u.out
  rw [b₁,c₁]
  obtain ⟨J,p,j⟩ := e.left.out
  obtain ⟨K,q,k⟩ := e.cof.out
  obtain ⟨T,t,r₁⟩ := r.out
  rw [j,k,r₁]
  reduce_three

lemma Step.integral (e : Step P Q x y z m w) (a : E 3 m 1) :
    Int3 (P.coeff 1) ∧ Int3 (Q.coeff 0) ∧ Int3 (Q.coeff 1) ∧ Int3 (P.coeff 0) := by
  have t := e.forward a
  obtain ⟨d,h⟩ := normal t
  have l := (e.low a).int Int3.zero
  have i := t.int Int3.zero
  have j := d.left (Int3.num _) (Int3.one.sub i)
  have k := h.left (Int3.num _) Int3.one
  have next (f : ℚ) (b : ℕ) (v : Int3 (f*m^b)) : Int3 f :=
    by simpa only [mul_div_cancel_right₀ _ (pow_ne_zero b e.ne)] using v.div (E.norm (one a) b)
  refine ⟨?_,next _ 2 ?_,next _ 3 ?_,?_⟩
  · rw [e.slope]; local_three
  · rw [e.nextBase,D]; local_three
  · rw [e.nextSlope]; local_three
  rw [e.base]; local_three

end
end SigmaTern

/-! A negative residue forces poles in one input and one output coefficient. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma Step.contrast (e : Step P Q x y z m w) (a : E 3 m (-1)) :
    E 3 (3*P.coeff 2) (3*Hc w-1) := by
  have r := e.flip a
  obtain ⟨s,j⟩ := pole r
  have l := (e.local_lead (neg_one a)).1
  have g : E 3 (x-w) 1 := (e.left.difference r).trans (by reduce_three)
  have b := e.cof.int Int3.one
  have y := congrArg (fun f => 3*f) e.eval
  have k : 3*P.coeff 2*(x-w)^2=3*(z+1)+3*Hc w*(x-w)-3*S w := by
    linarith only [y]
  have t := E.norm (one g) 2
  apply E.cancel t
  rw [mul_comm _ (3*P.coeff 2),k]
  obtain ⟨A,p,u⟩ := g.out
  obtain ⟨B,q,v⟩ := s.out
  rw [u,v]
  generalize 3*Hc w=K at j ⊢
  reduce_three

lemma Step.minus (e : Step P Q x y z m w) (a : E 3 m (-1)) :
    E 3 (3*P.coeff 1) (-1) ∧ E 3 (3*Q.coeff 0) 1 ∧ E 3 (3*Q.coeff 1) (3*Hc w) := by
  have r := e.flip a
  obtain ⟨s,j⟩ := pole r
  obtain ⟨A,p,u⟩ := r.out
  obtain ⟨B,q,v⟩ := s.out
  obtain ⟨C,f,o⟩ := (e.contrast a).out
  obtain ⟨J,l,i⟩ := a.out
  refine ⟨?_,E.cancel (E.norm (neg_one a) 2) ?_,E.cancel (E.norm (neg_one a) 3) ?_⟩
  · rw [e.slope,show 3*(-(2*w*P.coeff 2)-Hc w)= -(2*w*(3*P.coeff 2))-3*Hc w by ring,o]
    generalize 3*Hc w=K at j ⊢
    rw [u]
    reduce_three
  · rw [show m^2*(3*Q.coeff 0)=D w*(3*P.coeff 2)+3*S w-(2*w+1)*(3*Hc w) by
          linear_combination 3*e.nextBase,o,v]
    generalize 3*Hc w=K at j ⊢
    rw [u,i,D]
    reduce_three
  rw [show m^3*(3*Q.coeff 1)=(2*w+1)*(3*P.coeff 2)-3*Hc w by
        linear_combination 3*e.nextSlope,o]
  generalize 3*Hc w=K at j ⊢
  rw [u,i]
  reduce_three

end
end SigmaTern

/-! The contact formulas determine the constant terms and linear terms modulo twenty-seven. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma Step.plus_base (e : Step P Q x y z m w) (a : E 3 m 1) :
    E 27 (P.coeff 0) 0 ∧ E 27 (Q.coeff 0*m^2) (D w*P.coeff 2-3*w) := by
  have h := e.forward a
  obtain ⟨u,v⟩ := normal h
  obtain ⟨A,t,d⟩ := u.out
  obtain ⟨B,l,f⟩ := v.out
  obtain ⟨C,g,r⟩ := (e.low a).out
  obtain ⟨J,p,j⟩ := h.out
  rw [e.base,e.nextBase,d,f,r,j]
  constructor <;> reduce_three

lemma Step.plus_slope (e : Step P Q x y z m w) (a : E 3 m 1) (t : E 9 (P.coeff 2) 0) :
    E 27 (P.coeff 1) (-1) ∧ E 27 (Q.coeff 1*m^3) (P.coeff 2-1) := by
  have h := e.forward a
  obtain ⟨B,l,f⟩ := (normal h).2.out
  obtain ⟨C,g,r⟩ := t.out
  obtain ⟨J,p,j⟩ := h.out
  rw [e.slope,e.nextSlope,f,r,j]
  constructor <;> reduce_three

end
end SigmaTern

/-! Adjacent positive residues determine the leading coefficient to two additional digits. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma plus_level (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m 1) (b : E 3 n 1) : E 27 (P.coeff 2) (3*w) := by
  have g := (f.plus_base b).1.scale ((a.int Int3.one).pow 2)
  rw [mul_zero,mul_comm] at g
  have h := (e.plus_base a).2.symm.trans g
  obtain ⟨A,p,r⟩ := (e.forward a).out
  have i : E 3 (D w) 1 := by rw [r,D];reduce_three
  apply E.cancel (one i)
  have y : E 27 (D w*P.coeff 2) (3*w) := by
    simpa only [sub_add_cancel,zero_add] using h.add (E.eq (rfl : 3*w=3*w))
  refine y.trans ?_
  rw [r,D]
  reduce_three

lemma plus_pair (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m 1) (b : E 3 n 1) : E 9 (P.coeff 2) 0 ∧ E 9 (Q.coeff 2) 0 := by
  have h : E 9 (P.coeff 2) 0 := by
    obtain ⟨A,p,r⟩ := (e.forward a).out
    obtain ⟨B,q,u⟩ := (plus_level e f a b).out
    rw [u,r]
    reduce_three
  refine ⟨h,E.cancel (E.norm (one a) 4) ?_⟩
  rwa [mul_zero,mul_comm,←e.lead]

end
end SigmaTern

/-! Two consecutive positive slope residues force equal consecutive bases modulo nine. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma plus_stay (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m 1) (b : E 3 n 1) : E 9 y x := by
  obtain ⟨h,l⟩ := plus_pair e f a b
  have g := (f.plus_slope b l).1.symm.scale ((a.int Int3.one).pow 3)
  rw [mul_neg_one,mul_comm] at g
  have z₁ : E 27 (-(m^3)) (3*w-1) :=
    (g.trans (e.plus_slope a h).2).trans ((plus_level e f a b).difference (E.eq rfl))
  obtain ⟨A,i,r⟩ := a.out
  have t' : E 9 w (1-m) := by
    obtain ⟨B,p,y⟩ := z₁.out
    rw [show w=(1-m^3-27*B)/3 by linarith,r]
    reduce_three
  obtain ⟨B,j,v⟩ := t'.out
  obtain ⟨C,k,u⟩ := e.left.out
  rw [←e.pass,v,u,r]
  reduce_three

end
end SigmaTern

/-! Along the interior the residue sign is constant. Two negative signs fix the contact point modulo nine. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma adjacent (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (h : padicNorm 3 m=1) (j : padicNorm 3 n=1) :
    (E 3 m 1 ∧ E 3 n 1) ∨ (E 3 m (-1) ∧ E 3 n (-1)) := by
  rcases unit_cases h with a|a <;> rcases unit_cases j with b|b
  · exact Or.inl ⟨a,b⟩
  · have r := neg_one (f.minus b).1
    have l := (e.integral a).2.2.1.small
    rw [r] at l;norm_num at l
  · have r := one (e.minus a).2.1
    have l := (f.integral b).2.2.2.small
    rw [r] at l;norm_num at l
  exact Or.inr ⟨a,b⟩

lemma minus_contact (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m (-1)) (b : E 3 n (-1)) : E 3 (3*Hc w) (-1) ∧ E 9 w (-2) := by
  have p := (e.minus a).2.2.symm.trans (f.minus b).1
  refine ⟨p,?_⟩
  obtain ⟨A,i,r⟩ := (e.flip a).out
  let u := 1+3*A+3*A^2
  have g : E 3 u 1 := by unfold u;reduce_three
  have h : E 3 (1+2*A) (-1) := by
    have k : 3*Hc w*u^2=1+2*A := by
      rw [Hc,r,show D (1+3*A)=3*u by unfold D u;ring]
      field_simp [E.nz (one g)]
      ring
    rw [←k,mul_comm]
    have d := p.scale ((g.int Int3.one).pow 2)
    have l := (sq_unit (one g)).scale Int3.one.neg
    rw [mul_comm (-1:ℚ),mul_one] at l
    exact d.trans l
  obtain ⟨j,t,u₁⟩ := h.out
  have y : E 3 A (-1) := by
    apply E.cancel (by simpa using (padicNorm.nat_eq_one_iff (p:=3) 2).mpr (by decide) :
      padicNorm 3 2=1)
    rw [show 2*A= -1+3*j-1 by linarith]
    reduce_three
  obtain ⟨B,v,z₁⟩ := y.out
  rw [r,z₁]; reduce_three

end
end SigmaTern

/-! The scaled linear coefficient at a negative transition is minus one modulo nine. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma minus_height (p : E 9 w (-2)) : E 9 (3*S w) 1 := by
  obtain ⟨A,i,r⟩ := p.out
  let u := 1-9*A+27*A^2
  have s : E 3 u 1 := by unfold u;reduce_three
  rw [S,r,show D (-2+9*A)=3*u by unfold D u;ring,show
    3*(1/(3*u))=1/u by field_simp [E.nz (one s)]]
  apply E.solve (one s)
  unfold u
  reduce_three

lemma minus_reduce (e : Step P Q x y z m w) (a : E 3 m (-1))
    (p : E 9 w (-2)) (b : E 3 (3*Hc w) (-1)) :
    E 9 (3*P.coeff 2) (5+3*Hc w) := by
  have i : E 3 (x-w) 1 := (e.left.difference (e.flip a)).trans (by reduce_three)
  apply E.cancel (E.norm (one i) 2)
  rw [mul_comm _ (3*P.coeff 2),show 3*P.coeff 2*(x-w)^2=3*(z+1)+3*Hc w*(x-w)-3*S w by
    linear_combination -3*e.eval]
  obtain ⟨A,j,r⟩ := i.out
  obtain ⟨B,k,s⟩ := e.cof.out
  obtain ⟨C,l,t⟩ := (minus_height p).out
  obtain ⟨J,f,g⟩ := b.out
  rw [r,s,t,g]
  reduce_three

lemma minus_in (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (a : E 3 m (-1)) (b : E 3 n (-1)) : E 9 (3*P.coeff 1) (-1) := by
  obtain ⟨h,p⟩ := minus_contact e f a b
  obtain ⟨A,i,r⟩ := (minus_reduce e a p h).out
  obtain ⟨B,k,s⟩ := p.out
  obtain ⟨C,l,g⟩ := h.out
  rw [show 3*P.coeff 1= -2*w*(3*P.coeff 2)-3*Hc w by rw [e.slope];ring,r,g,s]
  reduce_three

end
end SigmaTern

/-! Three successive negative slopes fix the scaled leading coefficient modulo nine. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma force_lead (j : Int3 L) (p : E 9 w (-2)) (v : E 3 m (-1))
    (g : E 9 B (-1)) (h : E 9 L (5+(2*w+1)*L-B*m^3)) : E 9 L 1 := by
  have u : E 9 (4*L) 4 := by
    have t : E 9 (5+(2*w+1)*L-B*m^3) (4-3*L) := by
      obtain ⟨A,i,y⟩ := p.out
      obtain ⟨C,k,s⟩ := v.out
      obtain ⟨J,q,l⟩ := g.out
      rw [y,s,l]
      reduce_three
    have a := h.trans t
    rw [E,show (4*L-4)/9=(L-(4-3*L))/9 by ring]
    exact a
  have d : padicNorm 3 4=1 := by
    simpa using (padicNorm.nat_eq_one_iff (p:=3) 4).mpr (by decide)
  apply E.cancel d
  rwa [mul_one]

lemma minus_lead (e : Step P Q x y z m w) (f : Step Q R y X Y n t)
    (g : Step R V X T J u v) (a : E 3 m (-1)) (b : E 3 n (-1)) (c : E 3 u (-1)) :
    E 9 (3*P.coeff 2) 1 := by
  obtain ⟨h,p⟩ := minus_contact e f a b
  apply force_lead (e.local_lead (neg_one a)).1 p a (minus_in f g b c)
  rw [show 5+(2*w+1)*(3*P.coeff 2)-3*Q.coeff 1*m^3=5+3*Hc w by
    linear_combination -3*e.nextSlope]
  exact minus_reduce e a p h

end
end SigmaTern

/-! In the negative case the next base is the reflection of the current base about minus one. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)

lemma minus_slope (e : Step P Q x y z m w) (a : E 3 m (-1))
    (p : E 9 (3*P.coeff 2) 1) (t : E 9 (3*Q.coeff 2) 1) : E 9 m (-1) := by
  have h := t.scale ((a.int Int3.one.neg).pow 4)
  rw [mul_one,show m^4*(3*Q.coeff 2)=3*P.coeff 2 by rw [e.lead];ring] at h
  have j := h.symm.trans p
  have u : E 9 (-m) (m^4) := by
    obtain ⟨A,i,rfl⟩ := a.out
    reduce_three
  simpa only [zero_sub,neg_neg] using (E.eq (d:=9) (rfl : (0:ℚ)=0)).difference (u.trans j)

lemma minus_pair (e : Step P Q x y z m w) (a : E 3 m (-1)) (b : E 9 w (-2))
    (p : E 9 (3*P.coeff 2) 1) (t : E 9 (3*Q.coeff 2) 1) : E 9 y (-2-x) := by
  obtain ⟨A,i,r⟩ := (minus_slope e a p t).out
  obtain ⟨B,j,k⟩ := b.out
  have l := e.left.int Int3.one.neg
  rw [←e.pass,r,k]
  reduce_three

end
end SigmaTern

/-! The sign of the slope is the same at all interior indices. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)
variable {F : ℕ → ℚ[X]} {G f : ℕ → ℚ} {i j k N : ℕ}

def Path (k : ℕ) (F : ℕ → ℚ[X]) (f G : ℕ → ℚ) :=
  ∀ i< k,∃ z w,Step (F i) (F (i+1)) (f i) (f (i+1)) z (G i) w

variable (p : Path k F f G)
include p

lemma Path.unit (l : 0< i) (h : i+1< k) : padicNorm 3 (G i)=1 := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨_,_,a⟩ := p i (by omega)
    obtain ⟨_,_,b⟩ := p (i+1) (by omega)
    obtain ⟨_,_,c⟩ := p (i+2) h
    rcases cases3 (G (i+1)) with g|g|g|g
    · exact ((joint b c).1 g).elim
    · exact ((joint a b).2 g).elim
    · exact one g
    exact neg_one g

lemma Path.residues (l : 0< i) (h : i+2< k) :
    (E 3 (G i) 1 ∧ E 3 (G (i+1)) 1) ∨ (E 3 (G i) (-1) ∧ E 3 (G (i+1)) (-1)) := by
  obtain ⟨_,_,a⟩ := p i (by omega)
  obtain ⟨_,_,b⟩ := p (i+1) (by omega)
  exact adjacent a b (p.unit l (by omega)) (p.unit (by omega) h)

def Sign (k : ℕ) (G : ℕ → ℚ) (x : ℚ) := ∀ i,0< i → i+1< k → E 3 (G i) x

lemma Path.signs : Sign k G 1 ∨ Sign k G (-1) := by
  by_cases h : 2< k
  · rcases unit_cases (p.unit (i:=1) (by decide) h) with e|e
    · left
      intro i l b
      induction i, l using Nat.le_induction with
      | base => exact e
      | succ i u ih =>
        rcases p.residues u b with y|y
        · exact y.2
        exact (minus_conflict (ih (by omega)) y.1).elim
    right
    intro i l b
    induction i, l using Nat.le_induction with
    | base => exact e
    | succ i u ih =>
      rcases p.residues u b with y|y
      · exact (minus_conflict y.1 (ih (by omega))).elim
      exact y.2
  exact Or.inl fun i _ _ => by omega

end
end SigmaTern

/-! The two possible actions on the bases are the identity and reflection modulo nine. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)
variable {F : ℕ → ℚ[X]} {G f : ℕ → ℚ} {i j k N : ℕ}

variable (p : Path k F f G)
include p

theorem Path.actions :
    (∀ i,0< i → i+2< k → E 9 (f (i+1)) (f i)) ∨
    (∀ i,0< i → i+4< k → E 9 (f (i+1)) (-2-f i)) := by
  rcases p.signs with s|s
  · left
    intro i l h
    obtain ⟨_,_,a⟩ := p i (by omega)
    obtain ⟨_,_,b⟩ := p (i+1) (by omega)
    exact plus_stay a b (s _ l (by omega)) (s _ (by omega) h)
  right
  intro i l h
  obtain ⟨_,_,a⟩ := p i (by omega)
  obtain ⟨_,_,b⟩ := p (i+1) (by omega)
  obtain ⟨_,_,c⟩ := p (i+2) (by omega)
  obtain ⟨_,_,d⟩ := p (i+3) (by omega)
  have u := s i l (by omega)
  have v := s (i+1) (by omega) (by omega)
  have w := s (i+2) (by omega) (by omega)
  have y := s (i+3) (by omega) h
  exact minus_pair a u (minus_contact a b u v).2
    (minus_lead a b c u v w) (minus_lead b c d v w y)

theorem Path.cycle (l : 0< i) (h : i+5< k) : E 9 (f (i+2)) (f i) := by
  rcases p.actions with s|s
  · exact (s (i+1) (by omega) (by omega)).trans (s i l (by omega))
  exact (s (i+1) (by omega) h).trans
    (((E.eq (rfl : (-2:ℚ)= -2)).difference (s i l (by omega))).trans (E.eq (by ring)))

end
end SigmaTern

/-! Return from rational congruences to ordinary divisibility and combine the two local restrictions. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)
variable {F : ℕ → ℚ[X]} {G f : ℕ → ℚ} {i j k N : ℕ}
variable {a₀ q₀ T₀ : ℕ → ℕ} {Z₀ : ℕ → SigmaTurning.Frame}
variable {q₁ a₁ : ℕ → ℤ}
open SigmaTurning (Record Run Walk total)

lemma three_dvd (h : E 3 q 0) : 3∣q :=
  (padicNorm.int_lt_one_iff (p:=3) q).mp ((tiny h).trans_lt (by norm_num))

lemma nine_dvd (h : E 9 q 0) : 9∣q := by
  obtain ⟨A,k,t⟩ := h.out
  have u : E 3 q 0 := by rw [t];reduce_three
  obtain ⟨r,b⟩ := three_dvd u
  rw [b] at t ⊢
  push_cast at t
  have y : E 3 r 0 := by rw [show (r:ℚ)=3*A by linarith];reduce_three
  obtain ⟨w,e⟩ := three_dvd y
  exact ⟨w,by rw [e];ring⟩

lemma nine (h : E 9 q r) : 9∣q-r :=
  nine_dvd (by rw [Int.cast_sub,E,sub_zero];exact h)

lemma path (g : Chain k F q₁ a₁ G) (h : ∀ i≤ k,q₁ i%3=2) (p : ∀ i< k,a₁ i%3=1) :
    Path k F (fun i => q₁ i) G := by
  intro i l
  obtain ⟨w,y⟩ := step (g i l).map (h _ l.le) (h _ l) (p i l)
  exact ⟨_,w,y⟩

theorem residue36 (g : Chain k F q₁ a₁ G) (h : ∀ i≤ k,q₁ i%3=2) (p : ∀ i< k,a₁ i%3=1)
    (l : 0< i) (b : i+5< k) : q₁ (i+2)%36=q₁ i%36 := by
  have u := nine ((path g h p).cycle l b)
  have a := g.constant l (Nat.le_add_right i 2) (by omega)
  have v : 4∣q₁ (i+2)-q₁ i := by omega
  obtain ⟨z,e⟩ := v
  have r : 9∣z := (show IsCoprime (9:ℤ) 4 by norm_num).dvd_of_dvd_mul_left (e ▸ u)
  obtain ⟨t,f⟩ := r
  have j : q₁ (i+2)-q₁ i=36*t := by rw [e,f];ring
  omega

end
end SigmaTern

/-! Prime bases in a quartic walk repeat modulo thirty-six after two steps. -/

namespace SigmaTern
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
variable {P Q R V W : ℚ[X]} {q r a b s : ℤ}
variable {x y z X Y Z u v w d m n t L H : ℚ}
attribute [local instance] three
variable {A B C J K T : ℚ}
open SigmaTurning (quadEval nextVal state)
variable {F : ℕ → ℚ[X]} {G f : ℕ → ℚ} {i j k N : ℕ}
variable {a₀ q₀ T₀ : ℕ → ℕ} {Z₀ : ℕ → SigmaTurning.Frame}
variable {q₁ a₁ : ℕ → ℤ}
open SigmaTurning (Record Run Walk total)

theorem bases (n : 2≤ N) (w : Walk Z₀ T₀ k) (d : total (Z₀ 0)=4)
    (r : Run N k q₀ a₀) (y : ∀ i≤ k,Record (Z₀ i) (T₀ i) (q₀ i) (a₀ i))
    (p : ∀ i≤ k,q₀ i%3=2) (c : ∀ i< k,a₀ i%12=1)
    (a : 0< i) (b : i+5< k) : q₀ (i+2)%36=q₀ i%36 := by
  obtain ⟨G,g⟩ := SigmaDyadic.prime_chain n w d r y
    (fun i t => by have := c i t;omega)
  have z := residue36 g (fun i t => by have := p i t;omega)
    (fun i t => by have := c i t;omega) a b
  omega

end
end SigmaTern

/-! A local smoothness condition on a finite sequence using half the forward difference. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
abbrev Row := ℕ → ℚ
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def whole (a : ℚ) := padicNorm 2 a≤1
def adv (f : Row) : Row := fun i => f (i+1)
def diff (f : Row) : Row := fun i => (f (i+1)-f i)/2

def All (n : ℕ) (f : Row) := ∀ i< n,whole (f i)

def Fine : ℕ → ℕ → Row → Prop
  | 0, n, f => All n f
  | d+1,n,f => All n f ∧ Fine d (n-1) (diff f)

lemma Fine.all (h : Fine d n f) : All n f := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

lemma Fine.next (h : Fine (d+1) n f) : Fine d (n-1) (diff f) := h.2

lemma Fine.cut (h : Fine d n f) (t : m≤ n) : Fine d m f := by
  induction d generalizing f n m with
  | zero => exact fun i l => h.all i (l.trans_le t)
  | succ d ih =>
    exact ⟨fun i l => h.all i (l.trans_le t),ih h.next (Nat.sub_le_sub_right t 1)⟩

lemma Fine.lower (h : Fine (d+1) n f) : Fine d n f := by
  induction d generalizing f n with
  | zero => exact h.all
  | succ d ih => exact ⟨h.all,ih h.next⟩

lemma Fine.shift (h : Fine d n f) : Fine d (n-1) (adv f) := by
  induction d generalizing f n with
  | zero => exact fun i l => h.all (i+1) (by omega)
  | succ d ih =>
    exact ⟨fun i l => h.all (i+1) (by omega),ih h.next⟩

end
end SigmaOar

/-! Changing representatives and constant sequences preserve regularity. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma Fine.congr (h : Fine d n f) (t : ∀ i< n,f i=g i) : Fine d n g := by
  induction d generalizing f g n with
  | zero => exact fun i l => (t i l) ▸ h.all i l
  | succ d ih =>
    refine ⟨fun i l => (t i l) ▸ h.all i l,ih h.next ?_⟩
    intro i l
    rw [diff,diff,t i (by omega),t (i+1) (by omega)]

lemma whole.zero : whole 0 := by simp [whole]
lemma whole.one : whole 1 := by simp [whole]

lemma whole.add (h : whole a) (k : whole b) : whole (a+b) :=
  padicNorm.nonarchimedean.trans (max_le h k)

lemma whole.mul (h : whole a) (k : whole b) : whole (a*b) := by
  rw [whole,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans k

lemma whole.neg (h : whole a) : whole (-a) := by
  rwa [whole,padicNorm.neg]

lemma whole.nat (i : ℕ) : whole i := padicNorm.of_nat _
lemma whole.num (i : ℕ) [i.AtLeastTwo] : whole (OfNat.ofNat i) := by
  simpa only [Nat.cast_ofNat] using nat (OfNat.ofNat i)

lemma const (a : ℚ) (h : whole a) : Fine d n (fun _ => a) := by
  induction d generalizing a n with
  | zero => exact fun _ _ => h
  | succ d ih =>
    refine ⟨fun _ _ => h,?_⟩
    exact (ih _ whole.zero).congr fun _ _ => by simp [diff]

lemma Fine.zero : Fine d n 0 := const _ whole.zero
lemma Fine.one : Fine d n 1 := const _ whole.one
lemma Fine.num (i : ℕ) [i.AtLeastTwo] : Fine d n (OfNat.ofNat i) := const _ (whole.num i)

end
end SigmaOar

/-! A half-difference product rule gives a ring of regular sequences. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma Fine.add (t : Fine d n f) (u : Fine d n g) : Fine d n (f+g) := by
  have v : All n (f+g) := fun i l => (t.all i l).add (u.all i l)
  induction d generalizing f g n with
  | zero => exact v
  | succ d ih =>
    refine ⟨v,(ih t.next u.next (fun i l => (t.next.all i l).add (u.next.all i l))).congr ?_⟩
    intro i _
    simp only [Pi.add_apply,diff]
    ring

lemma Fine.neg (t : Fine d n f) : Fine d n (-f) := by
  induction d generalizing f n with
  | zero => exact fun i l => (t.all i l).neg
  | succ d ih =>
    refine ⟨fun i l => (t.all i l).neg,(ih t.next).congr ?_⟩
    intro i _
    simp only [Pi.neg_apply,diff]
    ring

lemma Fine.sub (t : Fine d n f) (u : Fine d n g) : Fine d n (f-g) := by
  rw [sub_eq_add_neg]
  exact t.add u.neg

lemma Fine.mul (t : Fine d n f) (u : Fine d n g) : Fine d n (f*g) := by
  induction d generalizing f g n with
  | zero => exact fun i l => (t.all i l).mul (u.all i l)
  | succ d ih =>
    refine ⟨fun i l => (t.all i l).mul (u.all i l),?_⟩
    refine ((ih t.next (u.lower.cut (Nat.sub_le n 1))).add
      (ih t.lower.shift u.next)).congr ?_
    intro i _
    simp only [Pi.mul_apply,Pi.add_apply,adv,diff]
    ring

lemma Fine.pow (t : Fine d n f) (j : ℕ) : Fine d n (f^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (Fine.one : Fine d n 1)
  | succ j ih => rw [pow_succ];exact ih.mul t

end
end SigmaOar

/-! Inverting local units preserves regularity. Multiplication by two raises the order. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def UnitsOn (n : ℕ) (f : Row) := ∀ i< n,padicNorm 2 (f i)=1

lemma invert (h : padicNorm 2 a=1) : whole a⁻¹ := by
  simp only [whole,←one_div,padicNorm.div,padicNorm.one,h,div_one,le_refl]

lemma nonzero (h : padicNorm 2 a=1) : a≠0 := by intro z;simp [z] at h

lemma Fine.inv (t : Fine d n f) (u : UnitsOn n f) : Fine d n f⁻¹ := by
  induction d generalizing f n with
  | zero => exact fun i l => invert (u i l)
  | succ d ih =>
    refine ⟨fun i l => invert (u i l),?_⟩
    have g := ih (t.lower.cut (Nat.sub_le n 1)) (fun i l => u i (by omega))
    have j := ih t.lower.shift (fun i l => u (i+1) (by omega))
    refine ((t.next.neg.mul g).mul j).congr ?_
    intro i l
    have a := nonzero (u i (by omega))
    have b := nonzero (u (i+1) (by omega))
    simp only [Pi.inv_apply,Pi.mul_apply,Pi.neg_apply,adv,diff]
    field_simp
    ring

lemma Fine.twice (t : Fine d n f) : Fine (d+1) n (2*f) := by
  refine ⟨fun i l => (whole.num 2).mul (t.all i l),?_⟩
  refine (t.shift.sub (t.cut (Nat.sub_le n 1))).congr ?_
  intro i _
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.ofNat_apply,adv,diff]
  ring

end
end SigmaOar

/-! Local odds, their ratios and their halves after subtraction. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma whole.int (z : ℤ) : whole z := padicNorm.of_int _

lemma whole.sub (h : whole a) (k : whole b) : whole (a-b) := by
  rw [sub_eq_add_neg];exact h.add k.neg

lemma whole.pow (h : whole a) (j : ℕ) : whole (a^j) := by
  induction j with
  | zero => rw [pow_zero];exact one
  | succ j ih => rw [pow_succ];exact ih.mul h

lemma whole.small (h : whole a) : padicNorm 2 (2*a)<1 := by
  have t : padicNorm 2 2=1/2 := by simpa using padicNorm.padicNorm_p (p:=2) (by decide)
  rw [padicNorm.mul,t]
  exact (mul_le_of_le_one_right (by norm_num) h).trans_lt (by norm_num)

macro "over_two" : tactic => `(tactic|
  (with_reducible repeat' first
    | assumption
    | exact whole.one
    | exact whole.zero
    | exact whole.num _
    | exact whole.int _
    | exact whole.nat _
    | refine whole.neg ?_
    | refine whole.pow ?_ _
    | refine whole.sub ?_ ?_
    | refine whole.add ?_ ?_
    | refine whole.mul ?_ ?_))

macro "fine_ops" : tactic => `(tactic|
  (with_reducible repeat' first
    | assumption
    | exact Fine.one
    | exact Fine.zero
    | exact Fine.num _
    | refine Fine.neg ?_
    | refine Fine.pow ?_ _
    | refine Fine.sub ?_ ?_
    | refine Fine.add ?_ ?_
    | refine Fine.mul ?_ ?_))

def UnitTwo (a : ℚ) := whole ((a-1)/2)

lemma UnitTwo.of_shape (w : whole b) (e : a=1+2*b) : UnitTwo a := by
  rw [UnitTwo,e,show (1+2*b-1)/2=b by ring]
  exact w

lemma UnitTwo.out (h : UnitTwo a) : ∃ b, whole b ∧ a=1+2*b :=
  ⟨_,h,by ring⟩

lemma UnitTwo.unit (h : UnitTwo a) : padicNorm 2 a=1 := by
  obtain ⟨b,t,rfl⟩ := h.out
  rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one];exact t.small.ne'),
    padicNorm.one,max_eq_left t.small.le]

lemma UnitTwo.ratio (h : UnitTwo a) (k : UnitTwo b) : UnitTwo (a/b) := by
  have w := invert k.unit
  refine of_shape ((whole.sub h k).mul w) ?_
  have n := nonzero k.unit
  field_simp
  ring

lemma UnitTwo.int {v : ℤ} (o : Odd v) : UnitTwo v := by
  obtain ⟨j,h⟩ := o
  exact of_shape (whole.int j) (by rw [h];push_cast;ring)

lemma UnitTwo.normal (h : Odd a.num) (t : Odd (a.den:ℤ)) : UnitTwo a := by
  simpa only [Int.cast_natCast,Rat.num_div_den] using (UnitTwo.int h).ratio (UnitTwo.int t)

end
end SigmaOar

/-! Normalize the reciprocal and its derivative at an even argument. -/

namespace SigmaOar
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern (D S Hc nz)
variable {P Q : ℚ[X]} {s t u : ℤ}
variable {L E x y z b c g m w : ℚ}

def J (c : ℚ) := 2*c^3*(D (2*c))⁻¹
def K (c : ℚ) := -(3*c^2+4*c^3+4*c^4)*((D (2*c))⁻¹)^2

lemma denominator (h : whole c) : UnitTwo (D (2*c)) :=
  UnitTwo.of_shape (b:=c+2*c^2) (by over_two) (by unfold D;ring)

lemma expand_S (c : ℚ) : S (2*c)=1-2*c+4*J c := by
  have e := nz (2*c)
  unfold S J
  field_simp
  unfold D
  ring

lemma expand_H (c : ℚ) : Hc (2*c)=1+4*K c := by
  have e := nz (2*c)
  unfold Hc K
  field_simp
  unfold D
  ring

lemma whole.J (h : whole c) : whole (J c) := by
  have := invert (denominator h).unit
  unfold SigmaOar.J
  over_two

lemma whole.K (h : whole c) : whole (K c) := by
  have := invert (denominator h).unit
  unfold SigmaOar.K
  over_two

lemma leading (y : UnitTwo x) (a : UnitTwo z) (t : whole c)
    (e : z+1=L*x^2-Hc (2*c)*x+S (2*c)) : whole (L/2) := by
  have r := invert y.unit
  have q : whole x := y.unit.le
  have s : whole ((z-1)/2+1+(x-1)/2+2*K c*x+c-2*J c) := by
    have v := t.K
    have u := t.J
    unfold UnitTwo at y a
    over_two
  rw [expand_S,expand_H] at e
  have d := nonzero y.unit
  convert s.mul (r.pow 2) using 1
  field_simp
  linarith

end
end SigmaOar

/-! Read the Taylor data of a chart without a congruence hypothesis at three. -/

namespace SigmaOar
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern (D S Hc nz)
variable {P Q : ℚ[X]} {s t u : ℤ}
variable {L E x y z b c g m w : ℚ}
variable {q r a : ℤ}
open SigmaTurning (quadEval nextVal state)

structure Step (P Q : ℚ[X]) (x y z m w : ℚ) : Prop where
  ne : m≠0
  pass : m*(x-w)=y
  lead : P.coeff 2=Q.coeff 2*m^4
  eval : z+1=P.coeff 2*(x-w)^2-Hc w*(x-w)+S w
  slope : P.coeff 1= -(2*w*P.coeff 2)-Hc w
  base : P.coeff 0=P.coeff 2*w^2+w*Hc w+S w-1
  nextSlope : Q.coeff 1*m^3=(2*w+1)*P.coeff 2-Hc w
  nextBase : Q.coeff 0*m^2=D w*P.coeff 2+S w-(2*w+1)*Hc w

lemma step (e : Transfer P Q q r a m) :
    Step P Q q r a m (q-r/m) := by
  obtain ⟨p,j,o,i,h⟩ := e
  let w : ℚ := q-r/m
  have g : m*((q:ℚ)-w)=r := by simp only [w,sub_sub_cancel,mul_div_cancel₀ _ i]
  have y (x : ℚ) : nextVal P (w+x)=state Q (m*x) := by
    rw [h,show m*(w+x-q)+r=m*x by linarith]
  have k (x : ℚ) : (w+x)^2+(w+x)+1=x^2+2*(w+1/2)*x+D w := by unfold D;ring
  unfold nextVal state at y
  simp only [SigmaTurning.translate p,SigmaTurning.expansion j,k] at y
  obtain ⟨c,b,f,d⟩ := SigmaTurning.compare (by unfold D;ring) y
  have e₁ : P.eval w+1=S w := (eq_div_iff (nz w)).mpr c.value
  have e₂ : 2*P.coeff 2*w+P.coeff 1= -Hc w := by
    rw [Hc,←neg_div,eq_div_iff (pow_ne_zero 2 (nz w)),c.derive]
    ring
  refine ⟨i,g,b,?_,?_,?_,?_,?_⟩
  · have s := SigmaTurning.translate p w ((q:ℚ)-w)
    rw [add_sub_cancel,o,e₂] at s
    unfold quadEval at s
    linarith
  · linarith
  · have s := SigmaTurning.expansion p w
    unfold quadEval at s
    linear_combination e₁-s-w*e₂
  · rw [e₂] at f
    linarith
  rw [e₁,e₂] at d
  linarith

end
end SigmaOar

/-! Each interior transition has integral normalized parameters at two. -/

namespace SigmaOar
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern (D S Hc nz)
variable {P Q : ℚ[X]} {s t u : ℤ}
variable {L E x y z b c g m w : ℚ}

structure Seed (P Q : ℚ[X]) (x y z E b c : ℚ) : Prop where
  raw : Step P Q x y z (1+2*b) (2*c)
  leadingEq : P.coeff 2=2*E
  normE : whole E
  normB : whole b
  normC : whole c
  normX : whole x

lemma seed (h : Edge P Q s t u m) (a : Odd m.num) (v : Odd (m.den:ℤ)) :
    Seed P Q s t u (P.coeff 2/2) ((m-1)/2) ((s-t/m)/2) := by
  have l := UnitTwo.normal a v
  have q := UnitTwo.int h.left
  have r := (UnitTwo.int h.right).ratio l
  have p := UnitTwo.int (v:=u) (by have := h.residue;rw [Int.odd_iff];omega)
  let c := ((s:ℚ)-t/m)/2
  have w : whole c := by
    convert whole.sub q r using 1
    unfold c
    ring
  have e : Step P Q s t u (1+2*((m-1)/2)) (2*c) := by
    rw [show 1+2*((m-1)/2)=m by ring,show 2*c=s-t/m by unfold c;ring]
    exact step h.map
  have f : UnitTwo ((s:ℚ)-2*c) := by
    rw [show (s:ℚ)-2*c=t/m by unfold c;ring]
    exact r
  exact ⟨e,by ring,leading f p w e.eval,l,w,q.unit.le⟩

end
end SigmaOar

/-! The leading and base coordinates change by twice an integral expression. -/

namespace SigmaOar
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern (D S Hc nz)
variable {P Q : ℚ[X]} {s t u : ℤ}
variable {L E x y z b c g m w : ℚ}
variable {R : ℚ[X]} {Z V B W : ℚ}
variable (h : Seed P Q x y z E b c) (t' : Seed Q R y g Z V B W)

def lin (E c : ℚ) := -2*c*E-K c
def bottom (E c : ℚ) := 2*E*c^2+2*c*K c+J c
def cof (x E c : ℚ) := 2*E*(x-2*c)^2-(1+4*K c)*(x-2*c)-2*c+4*J c

def deltaE (V b : ℚ) := -V*(4*b+12*b^2+16*b^3+8*b^4)
def deltaQ (x b c : ℚ) := b*x-c*(1+2*b)

include h

lemma Seed.cof : z=SigmaOar.cof x E c := by
  have j := h.raw.eval
  rw [h.leadingEq,expand_H,expand_S] at j
  unfold SigmaOar.cof
  linarith

lemma Seed.lin : P.coeff 1= -1+4*SigmaOar.lin E c := by
  rw [h.raw.slope,h.leadingEq,expand_H]
  unfold SigmaOar.lin
  ring

lemma Seed.bottom : P.coeff 0=4*SigmaOar.bottom E c := by
  rw [h.raw.base,h.leadingEq,expand_S,expand_H]
  unfold SigmaOar.bottom
  ring

lemma Seed.deltaQ : (y-x)/2=SigmaOar.deltaQ x b c := by
  rw [←h.raw.pass]
  unfold SigmaOar.deltaQ
  ring

include t' in
lemma Seed.deltaE : (V-E)/2=SigmaOar.deltaE V b := by
  have j := h.raw.lead
  rw [h.leadingEq,t'.leadingEq] at j
  unfold SigmaOar.deltaE
  linarith

end
end SigmaOar

/-! The remaining coordinates are implicit functions with an extra factor two. -/

namespace SigmaOar
noncomputable section
open Polynomial
open SigmaDyadic (Edge Transfer Chain)
open SigmaTern (D S Hc nz)
variable {P Q : ℚ[X]} {s t u : ℤ}
variable {L E x y z b c g m w : ℚ}
variable {R : ℚ[X]} {Z V B W : ℚ}
variable (h : Seed P Q x y z E b c) (t' : Seed Q R y g Z V B W)

def remB (E b c V W : ℚ) :=
  lin V W*(1+2*b)^3-(b+3*b^2+2*b^3)-(2*c*E-K c)
def remC (E b c V W : ℚ) :=
  (c+2*c^2)*E-c+J c-(1+4*c)*K c-bottom V W*(1+2*b)^2

include h t'

lemma Seed.solveB : b= -E+2*remB E b c V W := by
  have j := h.raw.nextSlope
  rw [t'.lin,h.leadingEq,expand_H] at j
  unfold remB
  linarith

lemma Seed.solveC : c=E+2*remC E b c V W := by
  have j := h.raw.nextBase
  rw [t'.bottom,h.leadingEq,expand_H,expand_S] at j
  unfold remC D at *
  linarith

end
end SigmaOar

/-! Local analytic expressions of the current chart preserve regularity. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}

lemma Fine.mapD (c : Fine d n C) : Fine d n (fun i => D (2*C i)) := by
  change Fine d n ((2*C)^2+2*C+1)
  fine_ops

lemma Fine.recip (c : Fine d n C) : Fine d n (fun i => (D (2*C i))⁻¹) :=
  c.mapD.inv (fun i t => (denominator (c.all i t)).unit)

lemma Fine.mapJ (c : Fine d n C) : Fine d n (fun i => J (C i)) := by
  have j := c.recip
  change Fine d n (2*C^3*(fun i => (D (2*C i))⁻¹))
  fine_ops

lemma Fine.mapK (c : Fine d n C) : Fine d n (fun i => K (C i)) := by
  have j := c.recip
  change Fine d n (-(3*C^2+4*C^3+4*C^4)*(fun i => (D (2*C i))⁻¹)^2)
  fine_ops

lemma Fine.lin (p : Fine d n E) (c : Fine d n C) :
    Fine d n (fun i => lin (E i) (C i)) := by
  have u := c.mapK
  change Fine d n (-2*C*E-(fun i => K (C i)))
  fine_ops

lemma Fine.bottom (p : Fine d n E) (c : Fine d n C) :
    Fine d n (fun i => bottom (E i) (C i)) := by
  have u := c.mapK
  have v := c.mapJ
  change Fine d n (2*E*C^2+2*C*(fun i => K (C i))+(fun i => J (C i)))
  fine_ops

lemma Fine.cof (q : Fine d n x) (p : Fine d n E) (c : Fine d n C) :
    Fine d n (fun i => cof (x i) (E i) (C i)) := by
  have u := c.mapK
  have v := c.mapJ
  change Fine d n (2*E*(x-2*C)^2-(1+4*(fun i => K (C i)))*(x-2*C)-2*C+4*(fun i => J (C i)))
  fine_ops

end
end SigmaOar

/-! Lift the four expressions occurring in the implicit transition. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}

lemma Fine.deltaE (r : Fine d n V) (b : Fine d n B) :
    Fine d n (fun i => deltaE (V i) (B i)) := by
  change Fine d n (-V*(4*B+12*B^2+16*B^3+8*B^4))
  fine_ops

lemma Fine.deltaQ (p : Fine d n x) (b : Fine d n B) (c : Fine d n C) :
    Fine d n (fun i => deltaQ (x i) (B i) (C i)) := by
  change Fine d n (B*x-C*(1+2*B))
  fine_ops

lemma Fine.remB (p : Fine d n E) (b : Fine d n B) (c : Fine d n C)
    (r : Fine d n V) (w : Fine d n W) :
    Fine d n (fun i => remB (E i) (B i) (C i) (V i) (W i)) := by
  have j := r.lin w
  have t := c.mapK
  change Fine d n ((fun i => SigmaOar.lin (V i) (W i))*(1+2*B)^3-
    (B+3*B^2+2*B^3)-(2*C*E-(fun i => K (C i))))
  fine_ops

lemma Fine.remC (p : Fine d n E) (b : Fine d n B) (c : Fine d n C)
    (r : Fine d n V) (w : Fine d n W) :
    Fine d n (fun i => remC (E i) (B i) (C i) (V i) (W i)) := by
  have j := r.bottom w
  have t := c.mapK
  have u := c.mapJ
  change Fine d n ((C+2*C^2)*E-C+(fun i => J (C i))-(1+4*C)*(fun i => K (C i))-
    (fun i => SigmaOar.bottom (V i) (W i))*(1+2*B)^2)
  fine_ops

end
end SigmaOar

/-! One chart of spare length buys another order of regularity simultaneously. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}

def Track (k : ℕ) (F : ℕ → ℚ[X]) (x z E B C : Row) :=
  ∀ i< k, Seed (F i) (F (i+1)) (x i) (x (i+1)) (z i) (E i) (B i) (C i)

lemma Track.regular (h : Track k F x z E B C) (t : n+d≤ k) :
    Fine d n E ∧ Fine d n B ∧ Fine d n C ∧ Fine d n x := by
  induction d generalizing n with
  | zero =>
    exact ⟨fun i l => (h i (by omega)).normE,fun i l => (h i (by omega)).normB,
      fun i l => (h i (by omega)).normC,fun i l => (h i (by omega)).normX⟩
  | succ d ih =>
    obtain ⟨e,b,c,q⟩ := ih (n:=n+1) (by omega)
    have r : Fine d n (adv E) := e.shift
    have w : Fine d n (adv C) := c.shift
    have p := e.cut (Nat.le_succ n)
    have l := b.cut (Nat.le_succ n)
    have u := c.cut (Nat.le_succ n)
    have v := q.cut (Nat.le_succ n)
    have g : Fine (d+1) n E := by
      refine ⟨p.all,((r.deltaE l).cut (Nat.sub_le n 1)).congr ?_⟩
      intro i a
      exact ((h i (by omega)).deltaE (h (i+1) (by omega))).symm
    refine ⟨g,(g.neg.add (p.remB l u r w).twice).congr ?_,
      (g.add (p.remC l u r w).twice).congr ?_,v.all,
      ((v.deltaQ l u).cut (Nat.sub_le n 1)).congr ?_⟩
    · intro i a
      exact ((h i (by omega)).solveB (h (i+1) (by omega))).symm
    · intro i a
      exact ((h i (by omega)).solveC (h (i+1) (by omega))).symm
    intro i a
    exact (h i (by omega)).deltaQ.symm

theorem Track.pair (h : Track k F x z E B C) (t : n+d≤ k) : Fine d n x ∧ Fine d n z := by
  obtain ⟨e,_,c,q⟩ := h.regular t
  exact ⟨q,(q.cof e c).congr (fun i a => (h i (by omega)).cof.symm)⟩

end
end SigmaOar

/-! Except for the ends of the walk, both integer sequences have controlled differences. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}

theorem interior {A Q : ℕ → ℤ} {G : ℕ → ℚ} (y : SigmaDyadic.Chain k F Q A G)
    (t : n+d+2≤ k) :
    Fine d n (fun i => (Q (i+1):ℚ)) ∧ Fine d n (fun i => (A (i+1):ℚ)) := by
  let x : Row := fun i => Q (i+1)
  let z : Row := fun i => A (i+1)
  let B : Row := fun i => (G (i+1)-1)/2
  let C : Row := fun i => (Q (i+1)-Q (i+2)/G (i+1))/2
  let E : Row := fun i => (F (i+1)).coeff 2/2
  have w : Track (n+d) (fun i => F (i+1)) x z E B C := by
    intro i h
    have b := y.unit (Nat.succ_pos i) (by omega)
    exact seed (y (i+1) (by omega)) b.1 b.2
  exact w.pair le_rfl

end
end SigmaOar

/-! Two ordinary half-differences control one stride-two difference divided by four. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def skip (f : Row) : Row := fun i => (f (i+2)-f i)/4

def iter : ℕ → Row → Row
  | 0,f => f
  | d+1,f => iter d (skip f)

lemma Fine.skip (h : Fine (d+2) n f) : Fine d (n-2) (skip f) := by
  have u : Fine d (n-2) (diff (diff f)) := h.next.next
  refine ((h.next.lower.cut (show n-2≤ n-1 by omega)).add u).congr ?_
  intro i _
  simp only [Pi.add_apply,diff,SigmaOar.skip]
  ring

lemma Fine.iter (h : Fine (2*d) n f) (l : i+2*d< n) : whole (iter d f i) := by
  induction d generalizing f n with
  | zero => exact h.all _ (by omega)
  | succ d ih =>
    rw [Nat.mul_succ] at h
    exact ih h.skip (by omega)

def Solid (f : Row) := ∀ i,∃ z : ℤ,(z:ℚ)=f i

lemma Solid.iter (h : Solid f) (d i : ℕ) :
    ∃ z : ℤ,(z:ℚ)=2^(2*d)*iter d f i := by
  induction d generalizing i with
  | zero => simpa [SigmaOar.iter] using h i
  | succ d ih =>
    have a (j : ℕ) : SigmaOar.iter (d+1) f j=skip (SigmaOar.iter d f) j := by
      clear ih h
      induction d generalizing f with
      | zero => rfl
      | succ d t => exact t (f:=skip f)
    obtain ⟨x,s⟩ := ih (i+2)
    obtain ⟨y,t⟩ := ih i
    refine ⟨x-y,?_⟩
    rw [Int.cast_sub,s,t,a,skip,Nat.mul_succ,pow_add]
    ring

end
end SigmaOar

/-! A dyadic rational integral at two is an ordinary integer. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma integral (h : whole a) (t : ∃ z : ℤ,(z:ℚ)=2^d*a) :
    ∃ z : ℤ,(z:ℚ)=a := by
  induction d with
  | zero => simpa using t
  | succ d ih =>
    obtain ⟨z,e⟩ := t
    have u : padicNorm 2 (z:ℚ)<1 := by
      rw [e,pow_succ',mul_assoc]
      exact (((whole.num 2).pow d).mul h).small
    obtain ⟨w,r⟩ := (padicNorm.int_lt_one_iff (p:=2) z).mp u
    rw [r,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,pow_succ'] at e
    exact ih ⟨w,by linarith⟩

lemma tiny (h : whole a) (t : ∃ z : ℤ,(z:ℚ)=2^d*a) (g : |a|<1) : a=0 := by
  obtain ⟨z,rfl⟩ := integral h t
  have q : |z|<1 := by exact_mod_cast g
  obtain ⟨l,u⟩ := abs_lt.mp q
  simp [show z=0 by omega]

lemma vanish (h : Fine (2*d) n f) (a : Solid f) (l : i+2*d< n)
    (e : |iter d f i|<1) : iter d f i=0 :=
  tiny (h.iter l) (a.iter d i) e

end
end SigmaOar

/-! Compared with their archimedean size, sufficiently high differences have too many factors of two. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma decay (z : ∀ i< n,|f i|<2^d) (l : i+2*d< n) : |iter d f i|<1 := by
  induction d generalizing f n with
  | zero => simpa [iter] using z i (by omega)
  | succ d ih =>
    refine ih (f:=skip f) (n:=n-2) ?_ (by omega)
    intro j w
    rw [skip,abs_div,abs_of_pos (by norm_num : (0:ℚ)<4)]
    apply (div_lt_iff₀ (by norm_num : (0:ℚ)<4)).mpr
    apply (abs_sub _ _).trans_lt
    have e := add_lt_add (z (j+2) (by omega)) (z j (by omega))
    rw [pow_succ] at e
    linarith

theorem zero (h : Fine (2*d) n f) (a : Solid f)
    (z : ∀ i< n,|f i|<2^d) (l : i+2*d< n) : iter d f i=0 :=
  vanish h a l (decay z l)

end
end SigmaOar

/-! The stride-two Newton polynomial sums a fourfold multiple of its normalized difference. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

def co (f : Row) (i d : ℕ) := 4^d*iter d f i
def fit (f : Row) (d i : ℕ) := expandAt d (co f i)

lemma co_succ (f : Row) (i d : ℕ) : co f i (d+1)=4*co (skip f) i d := by
  rw [co,co,iter,pow_succ',mul_assoc]

lemma fit_start (f : Row) (i d : ℕ) : (fit f (d+1) i).eval 0=f i := by
  rw [fit,← Nat.cast_zero (R:=ℚ),expand_eval,sum_range_succ']
  simp [co,iter]

lemma fit_step (f : Row) (i d n : ℕ) :
    (fit f (d+1) i).eval ((n+1:ℕ):ℚ)-(fit f (d+1) i).eval (n:ℚ)=
      4*(fit (skip f) d i).eval (n:ℚ) := by
  simp only [fit,expand_eval]
  rw [sum_range_succ',sum_range_succ',Nat.choose_zero_right,Nat.choose_zero_right,
    add_sub_add_right_eq_sub,←sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [Nat.choose_succ_succ,Nat.cast_add,co_succ]
  ring

end
end SigmaOar

/-! Interpolation recovers the whole observed window including the final difference stencil. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

lemma fit_eval (h : ∀ i,i+2*d< n → iter d f i=0)
    (l : i+2*j< n) : (fit f d i).eval (j:ℚ)=f (i+2*j) := by
  induction d generalizing f j n with
  | zero =>
    have a : f (i+2*j)=0 := h _ (by omega)
    simp [fit,expandAt,a]
  | succ d ih =>
    induction j with
    | zero => simp [fit_start]
    | succ j step =>
      have r := fit_step f i d j
      have u := ih (f:=skip f) (j:=j) (n:=n-2) (fun w z => h w (by omega)) (by omega)
      rw [step (by omega),u,skip,← show i+2*(j+1)=i+2*j+2 by omega] at r
      linarith

lemma table (h : Fine (2*d) n (fun i => (A i:ℚ)))
    (t : ∀ i< n,A i<2^d) (e : horizon 0 d 2< n) :
    ∃ G,Table d 2 0 A G := by
  let f : Row := fun i => A i
  have u : Solid f := fun j => ⟨A j,by simp [f]⟩
  have v : ∀ i< n,|f i|<2^d := by
    intro i r
    rw [show f i=(A i:ℚ) by rfl,abs_of_nonneg (by positivity)]
    exact_mod_cast t i r
  refine ⟨fit f d,fun i => expand_degree d (co f i),?_⟩
  intro i a j b
  rw [Nat.zero_add]
  apply fit_eval (f:=f) (n:=n) (fun _ l => zero h u v l)
  unfold horizon at e
  omega

end
end SigmaOar

/-! A prime path whose half-differences are integral must break quickly. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

theorem obstruction (a : Fine (2*d) n (fun i => (A i:ℚ)))
    (q : Fine (2*d) n (fun i => (Q i:ℚ)))
    (t : ∀ i< n,A i<2^d ∧ Q i<2^d)
    (p : ∀ i< n,(A i).Prime ∧ (Q i).Prime ∧ 3< A i ∧ 3< Q i)
    (s : ∀ i< n-1,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)) :
    n≤6*d+8 := by
  by_contra! l
  have b : horizon 0 d 2< n := by unfold horizon;omega
  obtain ⟨R,h⟩ := table a (fun i w => (t i w).1) b
  obtain ⟨S,y⟩ := table q (fun i w => (t i w).2) b
  have c (i : ℕ) (l : i<2) :
      SigmaTranslatedPrimePure.Large 2 (R i) ∧ SigmaTranslatedPrimePure.Large 2 (S i) :=
    ⟨h.big (fun j w => ⟨(p j (w.trans_lt b)).1,(p j (w.trans_lt b)).2.2.1⟩) l.le,
      y.big (fun j w => ⟨(p j (w.trans_lt b)).2.1,(p j (w.trans_lt b)).2.2.2⟩) l.le⟩
  have u := fun j w => h.rule y (fun i r => s i (by omega)) (i:=j) w
  have e : 0<(2:ℕ) := by decide
  exact SigmaTranslatedPrimePure.impossible
    ⟨e,c,u,h.back y,SigmaRecurrencePure.active e c u (h.back y)⟩

end
end SigmaOar

/-! A chain of quadratic charts cannot outlast eight bit lengths plus ten transitions. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

theorem bound (g : SigmaDyadic.Chain k F (fun i => (Q i:ℤ)) (fun i => (A i:ℤ)) E)
    (t : ∀ i≤ k,A i<2^d ∧ Q i<2^d)
    (p : ∀ i≤ k,(A i).Prime ∧ (Q i).Prime ∧ 3< A i ∧ 3< Q i)
    (s : ∀ i< k,A (i+1)*Q (i+1)^2+1=(A i+1)*(Q i^2+Q i+1)) :
    k≤8*d+10 := by
  by_contra! u
  have v := interior (n:=6*d+9) (d:=2*d) g (by omega)
  simp only [Int.cast_natCast] at v
  have z := obstruction (A:=fun i => A (i+1)) (Q:=fun i => Q (i+1)) v.2 v.1
    (fun i h => t (i+1) (by omega))
    (fun i h => p (i+1) (by omega))
    (fun i h => s (i+1) (by omega))
  omega

end
end SigmaOar

/-! An explicit logarithmic bound for quartic walks, independent of all coefficient heights. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
open SigmaTern (D S Hc nz)
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}
open SigmaTurning (Record Run Walk total)
variable {N : ℕ} {T : ℕ → ℕ} {Z : ℕ → SigmaTurning.Frame}

lemma coords {q a : ℕ} (l : 3≤ N) (h : SigmaTurning.Row N q a) :
    a≤ N^3 ∧ q≤ N^3 := by
  have p : 0< N := by omega
  have e : a*N^2≤ N^3*N^2 := by
    rw [←pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lowQ.le _)).trans h.size
  have t : q*N^2≤ N^3*N^2 := by
    rw [←pow_add,mul_comm q,sq N,mul_assoc]
    have j := h.size
    rw [sq] at j
    exact (Nat.mul_le_mul h.lowA.le (Nat.mul_le_mul_right _ h.lowQ.le)).trans j
  exact ⟨Nat.le_of_mul_le_mul_right e (pow_pos p 2),Nat.le_of_mul_le_mul_right t (pow_pos p 2)⟩

theorem logarithmic (l : 3≤ N) (w : Walk Z T k) (d : total (Z 0)=4)
    (r : Run N k Q A) (y : ∀ i≤ k,Record (Z i) (T i) (Q i) (A i))
    (c : ∀ i< k,A i%4=1) :
    k≤8*Nat.log 2 (N^3)+18 := by
  obtain ⟨G,g⟩ := SigmaDyadic.prime_chain (by omega) w d r y c
  have e := Nat.lt_pow_succ_log_self (by decide : 1<2) (N^3)
  have v := bound (d:=Nat.log 2 (N^3)+1) g
    (fun i h => let a := coords l (r.row i h)
                ⟨a.1.trans_lt e,a.2.trans_lt e⟩)
    (fun i h => let a := r.row i h
                ⟨a.primeA,a.primeQ,l.trans_lt a.lowA,l.trans_lt a.lowQ⟩)
    r.step
  omega

end
end SigmaOar

#print axioms SigmaTern.bases
#print axioms SigmaOar.interior
#print axioms SigmaOar.zero
#print axioms SigmaOar.fit_eval
#print axioms SigmaOar.obstruction
#print axioms SigmaOar.bound
#print axioms SigmaOar.logarithmic
