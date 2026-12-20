import SigmaHingePaper

/-! A quadratic base after a linear one must satisfy two exact cyclotomic residue equations. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def J₀ (f g : ℚ) := g^2-f^2
def K₀ (f g : ℚ) := 2*f*g-f^2

structure Residue (m t f g : ℚ) : Prop where
  base : t*J₀ f g-m*K₀ f g= -1
  lin : m*J₀ f g+(t-m)*K₀ f g=0

lemma reduce (h : ∀ X : ℚ,(m*X+t)*(L*D X+f*X+g)^2+1=
    (cub A B C H X+1)*D X) : Residue m t f g := by
  let p := m*L^2-A
  let q := 2*m*L*(L+f)+t*L^2-A-B
  let r := m*((L+f)^2+2*L*(L+g))+2*t*L*(L+f)-A-B-C
  let s := 2*m*(L+f)*(L+g)+t*((L+f)^2+2*L*(L+g))-B-C-(H+1)
  let u := m*(L+g)^2+2*t*(L+f)*(L+g)-C-(H+1)
  let v := t*(L+g)^2+1-(H+1)
  have eqn (X : ℚ) : p*X^5+q*X^4+r*X^3+s*X^2+u*X+v=0 := by
    have z := h X
    simp only [p,q,r,s,u,v,cub,D] at z ⊢
    linear_combination z
  obtain ⟨a,b,c,d,e,j⟩ := zero5 _ _ _ _ _ _ eqn
  unfold p q r s u v at *
  constructor
  · unfold J₀ K₀
    linear_combination -a+c-d+j
  unfold J₀ K₀
  linear_combination -a+b-d+e

end
end SigmaBend

/-! A square in the unramified quadratic algebra is integral only if its two coordinates are integral. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma whole_of_square (h : whole (x^2)) : whole x := by
  by_contra g
  rw [whole,sq,padicNorm.mul] at h
  unfold whole at g
  push Not at g
  nlinarith

lemma integral (a : whole (J₀ f g)) (b : whole (K₀ f g)) : whole f ∧ whole g := by
  suffices u : whole f by
    refine ⟨u,whole_of_square ?_⟩
    rw [show g^2=J₀ f g+f^2 by unfold J₀;ring]
    exact a.add (u.pow 2)
  rcases cases2 f with l|l|l
  · exact l.reg
  · exact l.unit.le
  have n := l.1
  have v := l.2.reg.pow 2
  have w : whole (f⁻¹*g) := by
    apply whole_of_square
    rw [show (f⁻¹*g)^2=1+f⁻¹^2*J₀ f g by unfold J₀;field_simp;ring]
    exact whole.one.add (v.mul a)
  have z := (Low.twice w).sub ((l.2.mul l.2.reg).mul b)
  rw [show 2*(f⁻¹*g)-f⁻¹*f⁻¹*K₀ f g=1 by unfold K₀;field_simp;ring] at z
  exact (z.bad one).elim

def norm (m t : ℚ) := t^2-m*t+m^2

lemma den₁ (a : UnitTwo m) (b : whole t) : UnitTwo (norm m t) := by
  have h := product (power a 2) (den (b.neg.mul (invert a.unit)))
  convert h using 1
  have k := nonzero a.unit
  unfold norm D
  field_simp
  ring

lemma den₂ (a : Low m) (b : UnitTwo t) : UnitTwo (norm m t) := by
  have v := (a.mul b.unit.le).take (power b 2)
  rw [norm,add_comm,sq m]
  exact (a.mul a.reg).plus v

lemma Residue.normJ (z : Residue m t f g) : norm m t*J₀ f g=m-t := by
  unfold norm
  linear_combination (t-m)*z.base+m*z.lin

lemma Residue.normK (z : Residue m t f g) : norm m t*K₀ f g=m := by
  unfold norm
  linear_combination -m*z.base+t*z.lin

end
end SigmaBend

/-! The reduction coordinates of an incoming quadratic are locally integral for any slope. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma recover (h : UnitTwo x) (k : whole (x*y)) : whole y := by
  rwa [whole,padicNorm.mul,h.unit,one_mul] at k

lemma Residue.scaled (e : Residue m t f g) (b : whole d) (u : whole (d*m))
    (v : whole (d*t)) (j : UnitTwo (norm (d*m) (d*t))) : whole f ∧ whole g := by
  apply integral (recover j _) (recover j _)
  · rw [show norm (d*m) (d*t)*J₀ f g=d*(d*m-d*t) by
         have z := e.normJ;unfold norm at z ⊢;linear_combination d^2*z]
    exact b.mul (u.sub v)
  rw [show norm (d*m) (d*t)*K₀ f g=d*(d*m) by
       have z := e.normK;unfold norm at z ⊢;linear_combination d^2*z]
  exact b.mul u

lemma Residue.usual (e : Residue m t f g) (u : whole m) (v : whole t)
    (j : UnitTwo (norm m t)) : whole f ∧ whole g := by
  refine integral (recover j ?_) (recover j ?_)
  · rw [e.normJ]
    exact u.sub v
  rwa [e.normK]

lemma Residue.regular (e : Residue m t f g) (a' : UnitTwo a) (q' : whole q)
    (h : m*q+t=a) : whole f ∧ whole g := by
  rcases cases2 m with l|l|l
  · have y := (l.mul q').take a'
    rw [←h,add_sub_cancel_left] at y
    exact e.usual l.reg y.unit.le (den₂ l y)
  · have y : whole t := by
      rw [show t=a-m*q by linarith]
      exact (show whole a from a'.unit.le).sub ((show whole m from l.unit.le).mul q')
    exact e.usual l.unit.le y (den₁ l y)
  have z : UnitTwo (m⁻¹*m) := by rw [inv_mul_cancel₀ l.1];exact one
  have k : whole (m⁻¹*t) := by
    rw [show m⁻¹*t=m⁻¹*a-q by rw [←h,mul_add,←mul_assoc,inv_mul_cancel₀ l.1];ring]
    exact (l.2.reg.mul a'.unit.le).sub q'
  exact e.scaled l.2.reg z.unit.le k (den₁ z k)

end
end SigmaBend

/-! Lift the two residue coordinates by one additional bit. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def Four (x : ℚ) := whole (x/4)

lemma Four.add (h : Four x) (k : Four y) : Four (x+y) := by
  rw [Four,add_div]
  exact whole.add h k

lemma Four.sub (h : Four x) (k : Four y) : Four (x-y) := by
  rw [Four,sub_div]
  exact whole.sub h k

lemma Four.mul (h : Four x) (k : whole y) : Four (x*y) := by
  rw [Four,←div_mul_eq_mul_div]
  exact whole.mul h k

lemma Four.left (h : Four x) (k : whole y) : Four (y*x) := by rw [mul_comm];exact h.mul k

lemma Four.cancel (h : Four (x*y)) (k : UnitTwo x) : Four y := by
  have z := h.left (invert k.unit)
  rwa [←mul_assoc,inv_mul_cancel₀ (nonzero k.unit),one_mul] at z

lemma Four.half (h : Four x) : Low (x/2) := by
  rwa [Low,show x/2/2=x/4 by ring]

lemma two_low (h : Low x) (k : Low y) : Four (x*y) := by
  rw [Four,show x*y/4=x/2*(y/2) by ring]
  exact whole.mul h k

lemma four_sq (h : Low x) : Four (x^2) := by rw [sq];exact two_low h h

lemma unit_sq (h : UnitTwo x) : Four (x^2-1) := by
  rw [show x^2-1=(x-1)*(x- -1) by ring]
  exact two_low (odd_sub h one) (odd_sub h (odd_neg one))

lemma low_root (h : whole x) (k : Low (x^2)) : Low x :=
  (split2 h).resolve_right fun g => k.bad (power g 2)

lemma K_low (h : whole f) (u : whole g) (k : Low (K₀ f g)) : Low f := by
  have z := ((Low.twice h).mul u).sub k
  rw [K₀,sub_sub_cancel] at z
  exact low_root h z

end
end SigmaBend

/-! The incoming affine slope cannot be even. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (e : Residue m t f g) (v₀ : UnitTwo ((a+1)/2))
variable (h : m*q+t=a) (o : UnitTwo q)

include e v₀ h o

lemma Residue.no_low (l : Low m) : False := by
  have av := parity v₀
  have y := (l.mul o.unit.le).take av
  rw [←h,add_sub_cancel_left] at y
  have j := den₂ l y
  obtain ⟨a₀,b₀⟩ := e.regular av o.unit.le h
  have b : Low (K₀ f g) := cancel_odd j (by rw [e.normK];exact l)
  have u := K_low a₀ b₀ b
  have w : UnitTwo g := by
    apply (split2 b₀).resolve_left
    intro k
    have z := (((k.mul b₀).sub (u.mul a₀)).left y.unit.le).sub (l.mul b.reg)
    rw [←sq,←sq,←J₀,e.base] at z
    exact z.bad (odd_neg one)
  have i : Four (J₀ f g-1) := by
    rw [J₀,sub_right_comm]
    exact (unit_sq w).sub (four_sq u)
  have p : Four (K₀ f g) := by
    have t : Low (2:ℚ) := by simpa using Low.twice whole.one
    exact ((two_low t u).mul b₀).sub (four_sq u)
  have c : Four m := e.normK ▸ p.left j.unit.le
  have d : Four (a+1) := by
    convert ((c.mul o.unit.le).add (p.left l.reg)).sub (i.left y.unit.le) using 1
    linear_combination -h+e.base
  exact d.half.bad v₀

end
end SigmaBend

/-! At a unit entry the slope and the previous prime must both be minus one modulo four. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (e : Residue m t f g) (v₀ : UnitTwo ((a+1)/2))
variable (h : m*q+t=a) (o : UnitTwo q)

lemma four_input (p : UnitTwo ((a+1)/2)) : Four (a-1) := by
  rw [Four,show (a-1)/4=((a+1)/2-1)/2 by ring]
  exact p

include e v₀ h o

lemma Residue.orientation (l : UnitTwo m) :
    UnitTwo f ∧ Low g ∧ Four t ∧ Four (m+1) ∧ Four (q+1) := by
  have av := parity v₀
  have y := odd_sub av (product l o)
  rw [←h,add_sub_cancel_left] at y
  have j := den₁ l y.reg
  obtain ⟨a₀,b₀⟩ := e.regular av o.unit.le h
  have b : UnitTwo (K₀ f g) := by
    have z : UnitTwo (norm m t*K₀ f g) := by rwa [e.normK]
    have p := z.ratio j
    rwa [mul_div_cancel_left₀ _ (nonzero j.unit)] at p
  have u : UnitTwo f := by
    apply (split2 a₀).resolve_left
    exact fun t => (((Low.twice a₀).mul b₀).sub (show Low (f^2) by rw [sq];exact t.mul a₀)).bad b
  have z : Low (J₀ f g-K₀ f g) := by
    apply cancel_odd j
    rw [mul_sub,e.normJ,e.normK,show m-t-m= -t by ring]
    exact y.neg
  have w : Low g := by
    apply low_root b₀
    unfold J₀ K₀ at z
    convert z.add ((Low.twice a₀).mul b₀) using 1
    ring
  have d := two_low (Low.twice a₀) w
  have v : Four (J₀ f g-K₀ f g) := by
    convert (four_sq w).sub d using 1
    unfold J₀ K₀
    ring
  have c : Four t := by
    apply Four.cancel _ b
    convert v.mul (show whole (-m) from whole.neg l.unit.le) using 1
    linear_combination e.lin
  have k : Four (K₀ f g+1) := by
    convert d.sub (unit_sq u) using 1
    unfold K₀
    ring
  have s : Four (m+1) := by
    convert (k.left l.unit.le).sub (c.mul ((b₀.pow 2).sub (a₀.pow 2))) using 1
    have e₀ := e.base
    unfold J₀ at e₀
    linear_combination e₀
  refine ⟨u,w,c,s,?_⟩
  convert ((s.mul o.unit.le).add c).sub (four_input v₀) using 1
  linear_combination -h

end
end SigmaBend

/-! Keep the two leading terms as well as the reduction modulo the cyclotomic factor. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {a₀ a₁ a₂ a₃ : ℚ}

def raw (Q : ℚ[X]) (m : ℚ) := Q.coeff 2*m^2
def first (Q : ℚ[X]) (m t : ℚ) :=
  (Q.coeff 1+2*t*Q.coeff 2)*m-raw Q m
def last (Q : ℚ[X]) (m t : ℚ) := Q.eval t-raw Q m

lemma expand₂ (o : Q.natDegree=2) (m t x : ℚ) :
    Q.eval (m*x+t)=raw Q m*D x+first Q m t*x+last Q m t := by
  rw [raw,first,last,raw,SigmaTurning.expansion o,SigmaTurning.expansion o]
  unfold SigmaTurning.quadEval D
  ring

structure Input (P Q : ℚ[X]) (q a r m t : ℚ) : Prop where
  old : UnitTwo q
  one : UnitTwo ((a+1)/2)
  base : UnitTwo r
  read : Q.eval a=r
  step : m*q+t=a
  cubic : P.natDegree=3
  quad : Q.natDegree=2
  map : ∀ x : ℚ,(m*x+t)*Q.eval (m*x+t)^2+1=(P.eval x+1)*D x

lemma Input.res (e : Input P Q q a r m t) :
    Residue m t (first Q m t) (last Q m t) := by
  apply reduce (L:=raw Q m) (A:=P.coeff 3) (B:=P.coeff 2) (C:=P.coeff 1) (H:=P.coeff 0)
  intro x
  rw [←expand₂ e.quad,←expand e.cubic,e.map]

lemma Input.reg (e : Input P Q q a r m t) :
    whole (raw Q m) ∧ whole (first Q m t) ∧ whole (last Q m t) := by
  obtain ⟨u,v⟩ := e.res.regular (parity e.one) e.old.unit.le e.step
  refine ⟨?_,u,v⟩
  have a₀ := expand₂ e.quad m t q
  rw [e.step,e.read] at a₀
  apply recover (den e.old.unit.le)
  rw [show D q*raw Q m=r-first Q m t*q-last Q m t by linarith]
  exact ((show whole r from e.base.unit.le).sub (u.mul e.old.unit.le)).sub v

end
end SigmaBend

/-! The previous leading coefficient and its neighbor in the affine coordinates. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma high_terms (h : ∀ X : ℚ,(m*X+t)*(L*D X+f*X+g)^2+1=
    (cub A B C H X+1)*D X) : A=m*L^2 ∧ B=(t+m)*L^2+2*m*L*f := by
  let p := m*L^2-A
  let q := 2*m*L*(L+f)+t*L^2-A-B
  let r := m*((L+f)^2+2*L*(L+g))+2*t*L*(L+f)-A-B-C
  let s := 2*m*(L+f)*(L+g)+t*((L+f)^2+2*L*(L+g))-B-C-(H+1)
  let u := m*(L+g)^2+2*t*(L+f)*(L+g)-C-(H+1)
  let v := t*(L+g)^2+1-(H+1)
  have eqn (X : ℚ) : p*X^5+q*X^4+r*X^3+s*X^2+u*X+v=0 := by
    have z := h X
    simp only [p,q,r,s,u,v,cub,D] at z ⊢
    linear_combination z
  obtain ⟨a,b,_⟩ := zero5 _ _ _ _ _ _ eqn
  unfold p q at *
  exact ⟨by linarith,by linarith⟩

lemma Input.top (e : Input P Q q a r m t) :
    P.coeff 3=m*raw Q m^2 ∧
    P.coeff 2=(t+m)*raw Q m^2+2*m*raw Q m*first Q m t := by
  apply high_terms (C:=P.coeff 1) (H:=P.coeff 0) (g:=last Q m t)
  intro x
  rw [←expand₂ e.quad,←expand e.cubic,e.map]

end
end SigmaBend

/-! The outgoing double root fixes a contact with the quadratic base. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def tangent₂ (Q : ℚ[X]) (w : ℚ) := 2*w*Q.coeff 2+Q.coeff 1

lemma shift (o : Q.natDegree=2) (w x : ℚ) :
    Q.eval (w+x)=Q.coeff 2*x^2+tangent₂ Q w*x+Q.eval w := by
  rw [SigmaTurning.translate o]
  unfold SigmaTurning.quadEval tangent₂
  ring

structure Output (Q R : ℚ[X]) (a p n w : ℚ) : Prop where
  base : UnitTwo p
  ne : n≠0
  pass : n*(a-w)=p
  quad : Q.natDegree=2
  cubic : R.natDegree=3
  map : ∀ x : ℚ,(x+1)*D (Q.eval x)=R.eval (n*(x-w))*(n*(x-w))^2+1

structure Compare (w L b s n A B C H : ℚ) : Prop where
  lead : L^2=A*n^5
  quad : 2*L*b+(w+1)*L^2=B*n^4
  lin : b^2+(2*s+1)*L+(w+1)*2*L*b=C*n^3
  base : (2*s+1)*b+(w+1)*(b^2+(2*s+1)*L)=H*n^2
  slope : D s+(w+1)*(2*s+1)*b=0
  contact : (w+1)*D s=1

lemma outgoing (e : ∀ x : ℚ,(w+x+1)*D (L*x^2+b*x+s)=
    cub A B C H (n*x)*(n*x)^2+1) : Compare w L b s n A B C H := by
  have u : ∀ x : ℚ,(L^2-A*n^5)*x^5+(2*L*b+(w+1)*L^2-B*n^4)*x^4+
      (b^2+(2*s+1)*L+(w+1)*2*L*b-C*n^3)*x^3+
      ((2*s+1)*b+(w+1)*(b^2+(2*s+1)*L)-H*n^2)*x^2+
      (D s+(w+1)*(2*s+1)*b)*x+((w+1)*D s-1)=0 := by
    intro x
    have t := e x
    unfold D cub at *
    linear_combination t
  obtain ⟨a,b,c,d,t,g⟩ := zero5 _ _ _ _ _ _ u
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b,sub_eq_zero.mp c,sub_eq_zero.mp d,t,sub_eq_zero.mp g⟩

lemma Output.terms (h : Output Q R a p n w) :
    Compare w (Q.coeff 2) (tangent₂ Q w) (Q.eval w) n
      (R.coeff 3) (R.coeff 2) (R.coeff 1) (R.coeff 0) := by
  apply outgoing
  intro x
  have s := h.map (w+x)
  rw [add_sub_cancel_left,shift h.quad,expand h.cubic] at s
  exact s

end
end SigmaBend

/-! Contact excludes zero reduction of the derivative and rules out a pole on entry. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include j

lemma Output.value : w+1=S (Q.eval w) := (eq_div_iff (nz _)).mpr j.terms.contact

lemma Output.reg : whole w := by
  have z := (global_S (Q.eval w)).1.sub whole.one
  rwa [←j.value,add_sub_cancel_right] at z

lemma Output.nonsingular : ¬Low (tangent₂ Q w) := by
  intro h
  have t : tangent₂ Q w*Hc (Q.eval w)= -1 := by
    rw [Hc,←mul_div_assoc,div_eq_iff (pow_ne_zero 2 (nz _))]
    linear_combination D (Q.eval w)*j.terms.slope-
      (2*Q.eval w+1)*tangent₂ Q w*j.terms.contact
  have u := h.mul (global_H (Q.eval w)).1
  rw [t] at u
  exact u.bad (odd_neg one)

include i

lemma standardize (h : whole m⁻¹) :
    whole (m*tangent₂ Q w) ∧ whole (Q.eval w) := by
  have z : m≠0 := by
    intro u
    have e := i.top.1
    rw [u,zero_mul] at e
    exact lead_ne i.cubic e
  let x := (w-a)*m⁻¹+q
  have k : whole x := ((j.reg.sub (parity i.one).unit.le).mul h).add i.old.unit.le
  have b : m*x+t=w := by
    unfold x
    rw [mul_add,add_assoc _ (m*q),i.step]
    field_simp
    ring
  obtain ⟨p₁,p₂,p₃⟩ := i.reg
  constructor
  · have e := p₂.add (p₁.mul ((Low.twice k).reg.add whole.one))
    convert e using 1
    unfold tangent₂ first raw
    linear_combination -2*m*Q.coeff 2*b
  rw [←b,expand₂ i.quad]
  exact ((p₁.mul (den k).unit.le).add (p₂.mul k)).add p₃

theorem entry : UnitTwo m := by
  rcases cases2 m with u|u|u
  · exact (i.res.no_low i.one i.step i.old u).elim
  · exact u
  have e := u.2.mul (standardize i j u.2.reg).1
  rw [←mul_assoc,inv_mul_cancel₀ u.1,one_mul] at e
  exact (j.nonsingular e).elim

end
end SigmaBend

/-! The two adjacent slopes are units. The reversing quadratic has even leading coefficient. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma even_root : Low w := by
  have s := (standardize i j (invert (entry i j).unit)).2
  have u := odd_sub (S_unit s) one
  rw [←j.value,add_sub_cancel_right] at u
  exact u

lemma exit : UnitTwo n := by
  have t := (even_root i j).take (parity i.one)
  have s := j.base.ratio t
  rwa [←j.pass,mul_div_cancel_right₀ _ (nonzero t.unit)] at s

lemma turn :
    Low (Q.coeff 2) ∧ UnitTwo (Q.coeff 1) ∧ UnitTwo (first Q m t) ∧
    Low (last Q m t) ∧ Four t ∧ Four (m+1) ∧ Four (q+1) := by
  have b := entry i j
  have h := recover b (standardize i j (invert b.unit)).1
  have v := (split2 h).resolve_left j.nonsingular
  have t₀ : whole (Q.coeff 2) := by
    apply recover (power b 2)
    rw [mul_comm];exact i.reg.1
  have u := ((Low.twice j.reg).mul t₀).take v
  rw [tangent₂,add_sub_cancel_left] at u
  obtain ⟨f,g,c,e,z⟩ := i.res.orientation i.one i.step i.old b
  have k : whole t := by
    rw [show t=a-m*q by linarith [i.step]]
    exact (show whole a from (parity i.one).unit.le).sub (product b i.old).unit.le
  have y := product (((Low.twice k).mul t₀).plus u) b
  rw [add_comm] at y
  have l := odd_sub y f
  rw [first,sub_sub_cancel,raw,mul_comm] at l
  exact ⟨cancel_odd (power b 2) l,u,f,g,c,e,z⟩

end
end SigmaBend

/-! Integrality of the two highest coefficients forbids an expanding departure or a contracting arrival. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def Stable (P : ℚ[X]) := whole (P.coeff 3) ∧ whole (P.coeff 2)

lemma no_up (j : Move P Q q r m w) (a : Stable P) (h : High m) : False := by
  have l : Low (q-w) := by
    have g := h.2.mul j.r₀.unit.le
    rwa [←j.pass,←mul_assoc,inv_mul_cancel₀ h.1,one_mul] at g
  have v : UnitTwo w := by
    have t := l.take j.l
    rwa [sub_sub_cancel] at t
  have y := a.2.add (((whole.num 3).mul v.unit.le).mul a.1)
  have p : Low (level P q m w) := by
    rw [level,middle,div_eq_mul_inv,←inv_pow,sq]
    exact (h.2.mul h.2.reg).left (y.add (l.reg.mul a.1))
  have z := p.left (power j.r₀ 2).unit.le
  rw [j.input] at z
  have g := Low.shape (x:=P.eval q+1) j.a.unit.le (by ring)
  have t := (g.add (l.left (global_H w).1)).sub z
  rw [sub_sub_cancel] at t
  exact t.bad (S_unit v.unit.le)

lemma no_down (j : Move P Q q r m w) (a : Stable Q) (h : Low m) : False := by
  have k : whole ((q-3*w-1)*m) := by
    rw [show (q-3*w-1)*m=3*r-(2*q+1)*m by rw [←j.pass];ring]
    exact ((whole.num 3).mul j.r₀.unit.le).sub (((Low.twice j.l.unit.le).reg.add whole.one).mul h.reg)
  have v : level P q m w=m^2*(Q.coeff 2+(q-3*w-1)*m*Q.coeff 3) := by
    rw [level,div_eq_iff (pow_ne_zero _ j.ne),j.lead]
    have p := j.quad
    rw [j.lead] at p
    linear_combination p
  have g := (four_sq h).mul (a.2.add (k.mul a.1))
  rw [←v] at g
  exact g.half.bad (j.precise h)

end
end SigmaBend

/-! Separate the marked states from the even normalized quadratic coefficient. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

structure Quiet (P : ℚ[X]) (u : ℚ) : Prop where
  nz : u≠0
  low : Low u
  lead : UnitTwo (head P u)
  middle : Low (P.coeff 2/u)

lemma unscale (n : u≠0) (p : whole (x/u)) (a : whole u) : whole x := by
  simpa only [div_mul_cancel₀ _ n] using p.mul a

lemma Quiet.stable (a : Quiet P u) : Stable P :=
  ⟨unscale (pow_ne_zero _ a.nz) a.lead.unit.le (a.low.reg.pow 2),
    unscale a.nz a.middle.reg a.low.reg⟩

lemma Marked_stable (h : Mark P q) (z : whole q) : Stable P := by
  obtain ⟨a,b,c,d⟩ := h
  have n : a≠0 := by rintro rfl;simpa using nonzero d.unit
  have p : P.coeff 3≠0 := by intro e;have := nonzero c.unit;simp [head,e] at this
  have v : whole (P.coeff 3) := unscale (pow_ne_zero _ n) c.unit.le (b.reg.pow 2)
  refine ⟨v,?_⟩
  have y : whole (head P a) := c.unit.le
  have t : whole (a*center P q) := d.unit.le
  convert ((t.mul y).mul b.reg).sub (((whole.num 5).mul z).mul v) using 1
  unfold center head
  field_simp
  ring

lemma Quiet.clear (a : Quiet P u) (z : whole q) : ¬Mark P q := by
  rintro ⟨b,_,v,d⟩
  have n : b≠0 := by rintro rfl;simpa using nonzero d.unit
  have p : P.coeff 3≠0 := by intro e;have := nonzero v.unit;simp [head,e] at this
  have k := a.nz
  have l : UnitTwo ((u/b)^2) := by
    convert v.ratio a.lead using 1
    unfold head
    field_simp
  have t := product (root l) d
  rw [←mul_assoc,div_mul_cancel₀ _ n] at t
  have w := a.middle.mul (invert a.lead.unit)
  have x := a.low.mul ((whole.num 5).mul z)
  apply (w.add x).bad
  convert t using 1
  unfold center head
  field_simp

end
end SigmaBend

/-! Every slope between two turning points is a unit. A terminal quadratic excludes a mark. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {Z : ℚ[X]} {N i l k : ℕ}

inductive Passage : ℕ → ℚ[X] → ℚ → ℚ[X] → ℚ → Prop
  | done (P : ℚ[X]) (q : ℚ) : Passage 0 P q P q
  | step {k : ℕ} {P Q R : ℚ[X]} {q r p m w : ℚ} (h : Move P Q q r m w)
    (j : Passage k Q r R p) : Passage (k+1) P q R p

lemma Passage.no_mark (z : Passage k P q R p) (a : Quiet R u) (b : whole p) : ¬Mark P q := by
  induction z with
  | done => exact a.clear b
  | @step k P Q R q r p m w h j ih =>
    intro t
    rcases cases2 m with e|e|e
    · cases j with
      | done => exact no_down h a.stable e
      | step g _ => exact h.block g t e
    · exact ih a b (h.carry e t)
    exact no_up h (Marked_stable t h.l.unit.le) e

lemma Passage.unit (h : Move P Q q r m w) (j : Passage k Q r R p)
    (a : Quiet R u) (b : whole p) (s : Stable P) : UnitTwo m := by
  rcases cases2 m with e|e|e
  · cases j with
    | done => exact (no_down h a.stable e).elim
    | step g t => exact (t.no_mark a b (h.mark g e)).elim
  · exact e
  exact (no_up h s e).elim

end
end SigmaBend

/-! Control the linear coefficient at a normal step modulo twice the incoming scale. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def Agree (u x y : ℚ) := Low ((x-y)/u)

lemma Agree.refl (x : ℚ) : Agree u x x := by
  unfold Agree Low;simp [whole]

lemma Agree.trans (e : Agree u x y) (o : Agree u y z) : Agree u x z := by
  rw [Agree,show (x-z)/u=(x-y)/u+(y-z)/u by ring]
  exact Low.add e o

lemma Agree.scale (e : Agree u x y) (o : whole z) : Agree u (x*z) (y*z) := by
  rw [Agree,show (x*z-y*z)/u=(x-y)/u*z by ring]
  exact Low.mul e o

lemma Quiet.small (c : Quiet P u) : Low (P.coeff 3/u) := by
  convert c.low.mul (show whole (head P u) from c.lead.unit.le) using 1
  unfold head
  have z := c.nz
  field_simp

lemma Quiet.carry (c : Quiet P u) (j : Move P Q q r m w) (l : UnitTwo m) :
    Quiet Q u := by
  refine ⟨c.nz,c.low,?_,?_⟩
  · rw [j.next_head];exact c.lead.ratio (power l 5)
  apply cancel_odd (power l 4)
  rw [←mul_div_assoc,mul_comm _ (Q.coeff 2),←j.quad,SigmaHinge.middle]
  have t := (j.even_root l).reg
  have f := ((whole.num 5).mul t).add whole.one
  convert c.middle.add (c.small.left f) using 1
  ring

lemma Quiet.agree (c : Quiet P u) (j : Move P Q q r m w) (l : UnitTwo m) :
    Agree u (P.coeff 1) (Q.coeff 1*m^3) := by
  have g := j.lin
  have v := j.slope
  rw [SigmaHinge.middle,D] at g
  rw [tangent] at v
  have t := (j.even_root l).reg
  have e : whole (4*w+1) := by over_two
  have f : whole (10*w^2+4*w+1) := by over_two
  rw [Agree,show P.coeff 1-Q.coeff 1*m^3=
       -((4*w+1)*P.coeff 2+(10*w^2+4*w+1)*P.coeff 3) by linarith]
  convert ((c.middle.left e).add (c.small.left f)).neg using 1
  ring

end
end SigmaBend

/-! Compare both ends of a normal passage at the initial scale. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {Z : ℚ[X]} {N i l k : ℕ}

lemma Passage.trace (z : Passage k P q R p) (c : Quiet P u) (a : Quiet R v) (b : whole p) :
    ∃ d : ℚ, UnitTwo d ∧ P.coeff 3=R.coeff 3*d^5 ∧ Agree u (P.coeff 1) (R.coeff 1*d^3) := by
  induction z with
  | done =>
    refine ⟨1,one,by ring,?_⟩
    rw [one_pow,mul_one]
    exact Agree.refl _
  | @step k P Q R q r p m w h j ih =>
    have l := Passage.unit h j a b c.stable
    obtain ⟨d,x,y,z⟩ := ih (c.carry h l) a b
    refine ⟨d*m,product x l,by rw [h.lead,y,mul_pow,mul_assoc],?_⟩
    rw [mul_pow,←mul_assoc]
    exact (c.agree h l).trans (z.scale (power l 3).unit.le)

end
end SigmaBend

/-! Compare the coefficient of degree three before reversing the chart. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma third (h : ∀ X : ℚ,(m*X+t)*(L*D X+f*X+g)^2+1=
    (cub A B C H X+1)*D X) : A+B+C=m*((L+f)^2+2*L*(L+g))+2*t*L*(L+f) := by
  let p := m*L^2-A
  let q := 2*m*L*(L+f)+t*L^2-A-B
  let r := m*((L+f)^2+2*L*(L+g))+2*t*L*(L+f)-A-B-C
  let s := 2*m*(L+f)*(L+g)+t*((L+f)^2+2*L*(L+g))-B-C-(H+1)
  let u := m*(L+g)^2+2*t*(L+f)*(L+g)-C-(H+1)
  let v := t*(L+g)^2+1-(H+1)
  have eqn (X : ℚ) : p*X^5+q*X^4+r*X^3+s*X^2+u*X+v=0 := by
    have z := h X
    simp only [p,q,r,s,u,v,cub,D] at z ⊢
    linear_combination z
  obtain ⟨_,_,c,_⟩ := zero5 _ _ _ _ _ _ eqn
  unfold r at c
  linarith

lemma Input.third_term (e : Input P Q q a r m t) :
    P.coeff 3+P.coeff 2+P.coeff 1 =
      m*((raw Q m+first Q m t)^2+2*raw Q m*(raw Q m+last Q m t))+
      2*t*raw Q m*(raw Q m+first Q m t) := by
  apply third (H:=P.coeff 0)
  intro x
  rw [←expand₂ e.quad,←expand e.cubic,e.map]

lemma Four.low (h : Four x) : Low x := unscale (by norm_num : (2:ℚ)≠0) h.half (whole.num 2)

lemma tan_unit (i : Input P Q q a r m t) (j : Output Q R a p n w) :
    UnitTwo (tangent₂ Q w) := by
  have l := entry i j
  exact (split2 (recover l (standardize i j (invert l.unit)).1)).resolve_left j.nonsingular

end
end SigmaBend

/-! A reversal controls the two neighboring cubic charts at its own scale. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma before : Quiet P (Q.coeff 2) := by
  have u := SigmaTurning.nz i.quad
  have l := entry i j
  obtain ⟨e,_,f,_,g,_⟩ := turn i j
  refine ⟨u,e,?_,?_⟩
  · rw [head,i.top.1,raw]
    convert power l 5 using 1
    field_simp
  have h : whole (t+m) := g.low.reg.add l.unit.le
  have k := e.left (h.mul (power l 4).unit.le)
  have d := Low.twice (show whole (m^3*first Q m t) from (product (power l 3) f).unit.le)
  rw [i.top.2,raw]
  convert k.add d using 1
  field_simp

lemma after : Quiet R (Q.coeff 2) := by
  have u := SigmaTurning.nz i.quad
  have l := exit i j
  have e := (turn i j).1
  refine ⟨u,e,?_,?_⟩
  · rw [head,j.terms.lead]
    have z := lead_ne j.cubic
    have y := j.ne
    convert recip (power l 5) using 1
    field_simp
  apply cancel_odd (power l 4)
  rw [←mul_div_assoc,mul_comm _ (R.coeff 2),←j.terms.quad]
  convert (Low.twice (x:=tangent₂ Q w) (tan_unit i j).unit.le).add
    (e.left (j.reg.add whole.one)) using 1
  field_simp

end
end SigmaBend

/-! The linear coefficient agrees with a weighted square before entry and misses after exit. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma before_linear : Agree (Q.coeff 2) (P.coeff 1) (Q.coeff 1^2*m^3) := by
  have l := entry i j
  have c := before i j
  have h := c.nz
  have a : whole m := l.unit.le
  have b : whole t := (turn i j).2.2.2.2.1.low.reg
  have d : whole (Q.coeff 2) := c.low.reg
  have e : whole (Q.coeff 1) := (turn i j).2.1.unit.le
  have o := i.reg.2.2
  have g : Low ((P.coeff 3+P.coeff 2+P.coeff 1-Q.coeff 1^2*m^3)/Q.coeff 2) := by
    rw [i.third_term,first,raw]
    apply Low.shape (y:=m^3*(Q.coeff 2*m^2+last Q m t+3*t*Q.coeff 1+4*t^2*Q.coeff 2))
    · over_two
    field_simp
    ring
  unfold Agree
  convert (g.sub c.small).sub c.middle using 1
  ring

lemma after_linear :
    UnitTwo ((R.coeff 1*n^3-tangent₂ Q w^2)/Q.coeff 2) := by
  have l := entry i j
  have s := (standardize i j (invert l.unit)).2
  have u := SigmaTurning.nz i.quad
  have b : whole (tangent₂ Q w) := (tan_unit i j).unit.le
  rw [←j.terms.lin]
  convert ((Low.twice s).add ((Low.twice b).left (j.reg.add whole.one))).plus one using 1
  field_simp
  ring

end
end SigmaBend

/-! The difference of any two unit squares is a multiple of eight locally. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

def Eight (x : ℚ) := whole (x/8)

lemma Eight.low (h : Eight x) : Low (x/4) := by
  rwa [Low,show x/4/2=x/8 by ring]

lemma Eight.four (h : Eight x) : Four x := h.low.reg

lemma Eight.mul (h : Eight x) (k : whole y) : Eight (x*y) := by
  rw [Eight,←div_mul_eq_mul_div]
  exact whole.mul h k

lemma sq_one (h : UnitTwo x) : Eight (x^2-1) := by
  obtain ⟨t,u,rfl⟩ := h.out
  unfold Eight
  rw [show ((1+2*t)^2-1)/8=t*(t+1)/2 by ring]
  rcases split2 u with a|a
  · exact a.mul (u.add whole.one)
  have c := odd_sub a (odd_neg one)
  rw [sub_neg_eq_add] at c
  exact c.left u

lemma sq_sub (h : UnitTwo x) (k : UnitTwo y) : Eight (x^2-y^2) := by
  rw [Eight,show (x^2-y^2)/8=(x^2-1)/8-(y^2-1)/8 by ring]
  exact whole.sub (sq_one h) (sq_one k)

lemma Agree.change (e : Agree v x y) (h : UnitTwo (u/v)) (a : u≠0) (b : v≠0) :
    Agree u x y := by
  rw [Agree,show (x-y)/u=(x-y)/v*(u/v)⁻¹ by field_simp]
  exact Low.mul e (invert h.unit)

end
end SigmaBend

/-! Absorb the fifth power into a unit square and transfer divisibility to both scales. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma bridge (b : v≠0) (l : UnitTwo T) (g : u^2=v^2*T^5) :
    (u/v)^2=T^5 ∧ UnitTwo (u/v) := by
  have e : (u/v)^2=T^5 := by rw [div_pow,g,mul_div_cancel_left₀ _ (pow_ne_zero 2 b)]
  have q : UnitTwo (u/v) := root (e.symm ▸ power l 5 : UnitTwo ((u/v)^2))
  exact ⟨e,q⟩

lemma two_ends (a : u≠0) (b : v≠0) (l : UnitTwo T) (g : u^2=v^2*T^5)
    (y : UnitTwo V) (z : UnitTwo B)
    (c : UnitTwo ((C-B^2)/u)) (e : Agree u C (V^2*T^3)) :
    Eight u ∧ Eight v ∧ UnitTwo (u/v) := by
  obtain ⟨h,t⟩ := bridge b l g
  have f : (V*(u/v)/T)^2=V^2*T^3 := by
    rw [div_pow,mul_pow,h]
    have n := nonzero l.unit
    field_simp
  have d : UnitTwo ((V^2*T^3-B^2)/u) := by
    convert Low.take e c using 1
    ring
  have p := sq_sub ((product y t).ratio l) z
  rw [f] at p
  have m : Eight u := by
    convert p.mul (invert d.unit) using 1
    have x := nonzero d.unit
    have z₀ := (div_ne_zero_iff.mp x).1
    field_simp
  refine ⟨m,?_,t⟩
  convert m.mul (invert t.unit) using 1
  field_simp

end
end SigmaBend

/-! Two separated reversals force the same valuation on both quadratic coefficients, at least three. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')

include i j z i' j'

theorem repeated :
    Eight (Q.coeff 2) ∧ Eight (Q'.coeff 2) ∧ UnitTwo (Q.coeff 2/Q'.coeff 2) := by
  obtain ⟨d,l,e,g⟩ := z.trace (after i j) (before i' j') i'.old.unit.le
  have o := exit i j
  have u := SigmaTurning.nz i.quad
  have v := SigmaTurning.nz i'.quad
  have b := product (entry i' j') (product l o)
  have h : Q.coeff 2^2=Q'.coeff 2^2*(m'*(d*n))^5 := by
    rw [j.terms.lead,e,i'.top.1,raw]
    ring
  apply two_ends u v b h (turn i' j').2.1 (tan_unit i j) (after_linear i j)
  have c := (before_linear i' j').change (bridge v b h).2 u v
  have s := g.trans (c.scale (power l 3).unit.le)
  convert s.scale (power o 3).unit.le using 1
  ring

end
end SigmaBend

/-! Track the unit left after dividing the middle coefficient by twice the leading scale. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

structure Strong (P : ℚ[X]) (u : ℚ)  : Prop extends Quiet P u where
  eight : Eight u
  odd : UnitTwo (P.coeff 2/(2*u))

lemma Strong.thin (h : Strong P u) : Low (P.coeff 3/(4*u)) := by
  have n := h.nz
  convert h.eight.low.mul (show whole (head P u) from h.lead.unit.le) using 1
  unfold head
  field_simp

lemma Strong.keep (h : Strong P u) (j : Move P Q q r m w) (l : UnitTwo m) :
    Strong Q u := by
  refine ⟨h.toQuiet.carry j l,h.eight,?_⟩
  have t := (j.even_root l).reg
  have f : whole (2*(5*w+1)) := by over_two
  have b := (h.thin.left f).plus h.odd
  have g := j.quad
  unfold middle at g
  have v : Q.coeff 2/(2*u)*m^4=2*(5*w+1)*(P.coeff 3/(4*u))+P.coeff 2/(2*u) := by
    rw [div_mul_eq_mul_div,←g]
    ring
  rw [←v] at b
  have e := b.ratio (power l 4)
  rwa [mul_div_cancel_right₀ _ (pow_ne_zero 4 j.ne)] at e

def delta (P : ℚ[X]) (u : ℚ) := (P.coeff 1-P.coeff 2^2/(4*P.coeff 3))/u

end
end SigmaBend

/-! After completing the square, each intervening ordinary step changes one bit. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}

lemma delta_step (j : Move P Q q r m w) (u : ℚ) :
    delta Q u*m^3-delta P u =
      (15*w^2+6*w+3)*(P.coeff 3/(4*u))+(3*w+1)*(P.coeff 2/(2*u)) := by
  have g := j.lin
  have v := j.slope
  rw [SigmaHinge.middle,D] at g
  rw [tangent] at v
  have a : Q.coeff 1*m^3=P.coeff 1+(4*w+1)*P.coeff 2+(10*w^2+4*w+1)*P.coeff 3 := by
    linarith
  have b : Q.coeff 2*m^4=P.coeff 2+(5*w+1)*P.coeff 3 := by
    rw [←j.quad,middle]
    ring
  have c : Q.coeff 2^2/(4*Q.coeff 3)*m^3=(Q.coeff 2*m^4)^2/(4*P.coeff 3) := by
    rw [j.lead]
    have n := j.ne
    have z := lead_ne j.rp
    field_simp
  rw [delta,div_mul_eq_mul_div,sub_mul,a,c,b,delta]
  by_cases e : u=0
  · simp [e]
  have f := lead_ne j.lp
  field_simp
  ring

lemma Strong.flip (h : Strong P u) (j : Move P Q q r m w) (l : UnitTwo m) :
    UnitTwo (delta Q u*m^3-delta P u) := by
  have s := j.even_root l
  have t := s.reg
  rw [delta_step j]
  refine (h.thin.left ?_).plus (product ((s.left (whole.num 3)).plus one) h.odd)
  over_two

end
end SigmaBend

/-! The cubic leaving a reversal starts with even normalized error. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

lemma Compare.source (h : Compare w L b s n A B C H) (x : n≠0) (y : L≠0) :
    (C-B^2/(4*A))/L*n^3 =
    2*s+1+(w+1)*b-(w+1)^2*(L/4) := by
  have z : A≠0 := by intro u;have g := h.lead;simp [u,y] at g
  have c : B^2/(4*A)*n^3=(B*n^4)^2/(4*L^2) := by
    rw [h.lead]
    field_simp
  rw [div_mul_eq_mul_div,sub_mul,c,←h.quad,←h.lin]
  field_simp
  ring

include i j

theorem out_strong (e : Eight (Q.coeff 2)) : Strong R (Q.coeff 2) := by
  refine ⟨after i j,e,?_⟩
  have l := exit i j
  have u := SigmaTurning.nz i.quad
  have t := (e.four.half.left (j.reg.add whole.one)).plus (tan_unit i j)
  convert t.ratio (power l 4) using 1
  have g := j.ne
  rw [eq_div_iff (pow_ne_zero _ g)]
  rw [div_mul_eq_mul_div,←j.terms.quad]
  field_simp
  ring

lemma out_delta (e : Eight (Q.coeff 2)) : Low (delta R (Q.coeff 2)) := by
  have l := entry i j
  have s := (standardize i j (invert l.unit)).2
  have t := product ((even_root i j).plus one) (tan_unit i j)
  apply cancel_odd (power (exit i j) 3)
  rw [mul_comm,delta,j.terms.source j.ne (SigmaTurning.nz i.quad)]
  have k := odd_sub ((Low.twice s).plus one) (odd_neg t)
  rw [sub_neg_eq_add] at k
  exact k.sub (e.low.left ((j.reg.add whole.one).pow 2))

end
end SigmaBend

/-! The normalized error is odd immediately before a reversal. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

lemma Input.disc (h : Input P Q q a r m t) (_z : m≠0) :
    delta P (Q.coeff 2) = (P.coeff 1-Q.coeff 1^2*m^3)/Q.coeff 2 -
    ((Q.coeff 2/4)*(m^3*(5*t-m)^2)+m^3*(5*t-m)*Q.coeff 1) := by
  have g := SigmaTurning.nz h.quad
  rw [delta,h.top.1,h.top.2,first,raw]
  field_simp
  ring

include i j

lemma in_delta (e : Eight (Q.coeff 2)) : UnitTwo (delta P (Q.coeff 2)) := by
  have l := entry i j
  obtain ⟨_,f,_,_,g,_⟩ := turn i j
  have x := (g.low.left (whole.num 5)).plus (odd_neg l)
  rw [←sub_eq_add_neg] at x
  have u := power l 3
  have h := (e.low.mul (product u (power x 2)).unit.le).plus (product (product u x) f)
  rw [i.disc (nonzero l.unit),sub_eq_add_neg]
  exact Low.plus (before_linear i j) (odd_neg h)

end
end SigmaBend

/-! Sum the changes through any ordinary passage without choosing an explicit sequence of slopes. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {Z : ℚ[X]} {N i l k : ℕ}

lemma next_bit (l : UnitTwo m) (h : UnitTwo (x*m^3-y)) (e : Low (y-d))
    (v : whole d) : Low (x-(d+1)) := by
  apply cancel_odd (power l 3)
  have a := (odd_sub h one).add e
  have b := (odd_sub (power l 3) one).mul (v.add whole.one)
  convert a.sub b using 1
  ring

lemma Passage.count (z : Passage k P q R p) (c : Strong P u) (a : Quiet R v) (b : whole p)
    (e : Low (delta P u-d)) (h : whole d) : Low (delta R u-(d+k)) := by
  induction z generalizing d with
  | done => simpa using e
  | @step k P Q R q r p m w g j ih =>
    have l := Passage.unit g j a b c.toQuiet.stable
    have t := ih (c.keep g l) a b (next_bit l (c.flip g l) e h) (h.add whole.one)
    convert t using 1
    push_cast
    ring

lemma of_unit (h : UnitTwo (k:ℚ)) : Odd k := by
  by_contra e
  have b : 2 ∣ (k:ℤ) := by rw [Nat.odd_iff] at e;omega
  exact (Low.int b).bad (by simpa using h)

end
end SigmaBend

/-! Successive internal quadratic bases are separated by an even number of cubic cofactors. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')

include i j z i' j'

theorem odd_steps : Odd k := by
  obtain ⟨g,h,l⟩ := repeated i j z i' j'
  have w := out_delta i j g
  have y := z.count (out_strong i j g) (before i' j') i'.old.unit.le
    (d:=0) (by rwa [sub_zero]) whole.zero
  rw [zero_add] at y
  have d : UnitTwo (delta P' (Q.coeff 2)) := by
    convert (in_delta i' j' h).ratio l using 1
    have e := SigmaTurning.nz i.quad
    have f := SigmaTurning.nz i'.quad
    unfold delta
    field_simp
  have c := y.take d
  rw [sub_sub_cancel] at c
  exact of_unit c

end
end SigmaBend

/-! Package a quintic walk with the prime observations and the residue restriction. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run total Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}

structure Path (N k : ℕ) (F : ℕ → Frame) (T q a : ℕ → ℕ) : Prop where
  lower : 22≤ N
  walk : SigmaTurning.Walk F T k
  five : total (F 0)=5
  run : Run N k q a
  observe : ∀ i≤ k,Record (F i) (T i) (q i) (a i)
  mod4 : ∀ i< k,a i%4=1

lemma either (p : Path N k F T q a) (h : i≤ k) : Cubic (F i) ∨ Back (F i) :=
  (p.walk.model i h).five ((p.walk.degree h).symm.trans p.five)

lemma conflict {f : Frame} (c : Cubic f) (b : Back f) : False := by
  have t := b.2
  rw [c.1,natDegree_X] at t
  omega

lemma Path.base (p : Path N k F T q a) (h : i≤ k) : UnitTwo (q i:ℚ) :=
  odd_prime (p.run.row i h).primeQ ((show 5≤ N by have := p.lower;omega).trans_lt
    (p.run.row i h).lowQ)

lemma Path.x (p : Path N k F T q a) (h : i≤ k) (c : Cubic (F i)) :
    (T i:ℚ)=q i := by
  have b := (p.observe i h).1
  rwa [c.1,eval_X] at b

lemma Path.y (p : Path N k F T q a) (h : i≤ k) (b : Back (F i)) :
    (T i:ℚ)=a i := by
  have c := (p.observe i h).2
  rwa [b.1,eval_X] at c

lemma Path.adjacent (p : Path N k F T q a) (h : i< k) (b : Back (F i)) : Cubic (F (i+1)) := by
  have w := p.run.row i h.le
  have s := p.lower.trans_lt w.lowA
  have e : T i=a i := by exact_mod_cast p.y h.le b
  have g : q i≤(a i)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    apply Nat.le_of_mul_le_mul_left _ w.primeA.pos
    rw [←pow_mul,←pow_succ']
    exact w.size.trans (Nat.pow_le_pow_left w.lowA.le 5)
  apply Or.resolve_left ((p.walk.step i h).cubic (p.walk.model i h.le)
    (p.walk.model (i+1) h) ((p.walk.degree h.le).symm.trans p.five) (by omega) ?_ ?_)
    (fun c => conflict c b)
  · rw [(p.observe i h.le).1]
    exact_mod_cast w.primeQ.pos
  rw [(p.observe i h.le).1,e]
  exact_mod_cast g

end
end SigmaBend

/-! Convert observed affine links to the three local polynomial identities. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run total Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)

include p

lemma Path.normal (h : i< k) (c : Cubic (F i)) (b : Cubic (F (i+1))) :
    ∃ m w,Move (F i).2 (F (i+1)).2 (q i) (q (i+1)) m w := by
  obtain ⟨_,m,t,u,l,g⟩ := (p.walk.step i h).line (p.walk.model i h.le)
    (p.walk.model (i+1) h)
  have z (x : ℚ) : m*(x-(-t/m))=m*x+t := by field_simp;ring
  refine ⟨m,-t/m,move (p.base h.le) (p.base h) ?_ u ?_ c.2 b.2 ?_⟩
  · rw [←p.x h.le c,(p.observe i h.le).2]
    exact residue (p.mod4 i h)
  · rw [z,←p.x h.le c,←p.x h b];exact l
  intro x
  have e := g x
  rw [z]
  simp only [finish,start,c.1,b.1,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one] at e
  exact sub_eq_iff_eq_add.mp e

lemma Path.input (h : i+1< k) (c : Cubic (F i)) (b : Back (F (i+1))) :
    ∃ m t,Input (F i).2 (F (i+1)).1 (q i) (a (i+1)) (q (i+1)) m t := by
  obtain ⟨_,m,t,_,l,g⟩ := (p.walk.step i (by omega)).line (p.walk.model i (by omega))
    (p.walk.model (i+1) h.le)
  have v : i≤ k := by omega
  refine ⟨m,t,p.base v,residue (p.mod4 _ h),p.base h.le,?_,?_,c.2,b.2,?_⟩
  · rw [←p.y h.le b];exact (p.observe _ h.le).1
  · rw [←p.x v c,←p.y h.le b];exact l
  intro x
  have e := g x
  simp only [finish,start,c.1,b.1,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one] at e
  exact (sub_eq_iff_eq_add.mp e).symm

lemma Path.output (h : i< k) (b : Back (F i)) :
    ∃ n w,Output (F i).1 (F (i+1)).2 (a i) (q (i+1)) n w := by
  have c := p.adjacent h b
  obtain ⟨_,m,t,u,l,g⟩ := (p.walk.step i h).line (p.walk.model i h.le)
    (p.walk.model (i+1) h)
  have z (x : ℚ) : m*(x-(-t/m))=m*x+t := by field_simp;ring
  refine ⟨m,-t/m,p.base h,u,?_,b.2,c.2,?_⟩
  · rw [z,←p.y h.le b,←p.x h c];exact l
  intro x
  have e := g x
  rw [z]
  simp only [finish,start,b.1,c.1,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one] at e
  exact sub_eq_iff_eq_add.mp e

end
end SigmaBend

/-! Extract the ordinary passage bounded by consecutive internal reversals. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run total Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)

include p

lemma Path.previous (h : i+1≤ k) (b : Back (F (i+1))) : Cubic (F i) :=
  (either p (Nat.le_of_succ_le h)).resolve_right fun e => conflict (p.adjacent h e) b

lemma Path.segment (h : i+l≤ k) (s : ∀ j,i≤ j → j≤ i+l → Cubic (F j)) :
    Passage l (F i).2 (q i) (F (i+l)).2 (q (i+l)) := by
  induction l generalizing i with
  | zero => exact .done _ _
  | succ l ih =>
    obtain ⟨m,w,e⟩ := p.normal (i:=i) (by omega) (s _ le_rfl (by omega))
      (s _ (by omega) (by omega))
    rw [show i+l.succ=i+1+l by omega]
    exact .step e (ih (i:=i+1) (by omega) (fun j a b => s j (by omega) (by omega)))

theorem Path.pair (h : i+1+l+1< k) (b : Back (F (i+1))) (c : Back (F (i+1+l+1)))
    (s : ∀ j,i+1< j → j< i+1+l+1 → Cubic (F j)) :
    Even l ∧ Eight ((F (i+1)).1.coeff 2) ∧ Eight ((F (i+1+l+1)).1.coeff 2) ∧
      UnitTwo ((F (i+1)).1.coeff 2/(F (i+1+l+1)).1.coeff 2) := by
  obtain ⟨m,t,g⟩ := p.input (i:=i) (by omega) (p.previous (by omega) b) b
  obtain ⟨n,w,e⟩ := p.output (i:=i+1) (by omega) b
  cases l with
  | zero => exact (conflict (p.adjacent (by omega : i+1< k) b) c).elim
  | succ l =>
    have x : i+1+l.succ=i+1+1+l := by omega
    obtain ⟨m',t',g'⟩ := p.input h (p.previous h.le c) c
    obtain ⟨n',w',e'⟩ := p.output h c
    have z := p.segment (i:=i+1+1) (l:=l) (by omega)
      (fun j a b => s j (by omega) (by omega))
    rw [←x] at z
    have d := odd_steps g e z g' e'
    exact ⟨by rw [Nat.even_iff];rw [Nat.odd_iff] at d;omega,repeated g e z g' e'⟩

end
end SigmaBend

/-! Any two successive interior quadratic bases are at odd distance at least three. -/

namespace SigmaBend
noncomputable section
open Polynomial SigmaOar SigmaHinge
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run total Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)

include p

theorem Path.gap (a₀ : 0< i) (b₀ : i< j) (c₀ : j< k) (b : Back (F i)) (c : Back (F j))
    (s : ∀ l,i< l → l< j → ¬Back (F l)) :
    3≤ j-i ∧ Odd (j-i) ∧ Eight ((F i).1.coeff 2) ∧ Eight ((F j).1.coeff 2) ∧
      UnitTwo ((F i).1.coeff 2/(F j).1.coeff 2) := by
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show i.succ+1≤ j by omega)
    rw [show i.succ+1+l=i+1+l+1 by omega] at *
    have g : 0< l := by
      by_contra! t
      have z : l=0 := by omega
      subst l
      exact conflict (p.adjacent (by omega : i.succ< k) b) c
    obtain ⟨u,d⟩ := p.pair (i:=i) (l:=l) c₀ b c
      (fun l v y => (either p (i:=l) (by omega)).resolve_right (s l v y))
    rw [Nat.even_iff] at u
    exact ⟨by omega,by rw [Nat.odd_iff];omega,d⟩

end
end SigmaBend

#print axioms SigmaBend.turn
#print axioms SigmaBend.Passage.trace
#print axioms SigmaBend.repeated
#print axioms SigmaBend.Strong.flip
#print axioms SigmaBend.odd_steps
#print axioms SigmaBend.Path.pair
#print axioms SigmaBend.Path.gap
