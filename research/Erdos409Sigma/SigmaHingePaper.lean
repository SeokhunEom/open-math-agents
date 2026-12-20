import SigmaOarPaper

/-! Arithmetic of the maximal ideal at two. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

def Low (x : ℚ) := whole (x/2)

lemma Low.out (a : Low x) : ∃ y,whole y ∧ x=2*y := ⟨_,a,by ring⟩

lemma Low.shape (h : whole y) (k : x=2*y) : Low x := by
  rw [Low,k,mul_div_cancel_left₀ _ (by norm_num : (2:ℚ)≠0)]
  exact h

lemma Low.bound (a : Low x) : padicNorm 2 x<1 := by
  obtain ⟨y,h,rfl⟩ := a.out
  exact h.small

lemma Low.reg (a : Low x) : whole x := a.bound.le

lemma Low.bad (a : Low x) (b : UnitTwo x) : False := a.bound.ne b.unit

lemma Low.add (a : Low x) (b : Low y) : Low (x+y) := by
  rw [Low,add_div];exact whole.add a b

lemma Low.sub (a : Low x) (b : Low y) : Low (x-y) := by
  rw [Low,sub_div];exact whole.sub a b

lemma Low.neg (a : Low x) : Low (-x) := by
  rw [Low,neg_div];exact whole.neg a

lemma Low.mul (a : Low x) (b : whole y) : Low (x*y) := by
  rw [Low,show x*y/2=x/2*y by ring];exact whole.mul a b

lemma Low.left (a : Low x) (b : whole y) : Low (y*x) := by
  rw [mul_comm];exact a.mul b

lemma Low.twice (a : whole x) : Low (2*x) := shape a rfl

lemma Low.plus (a : Low x) (b : UnitTwo y) : UnitTwo (x+y) := by
  rw [UnitTwo,show (x+y-1)/2=x/2+(y-1)/2 by ring]
  exact whole.add a b

lemma Low.take (a : Low x) (b : UnitTwo y) : UnitTwo (y-x) := by
  rw [sub_eq_add_neg,add_comm]
  exact a.neg.plus b

lemma odd_sub (a : UnitTwo x) (b : UnitTwo y) : Low (x-y) := by
  rw [Low,show (x-y)/2=(x-1)/2-(y-1)/2 by ring]
  exact whole.sub a b

lemma one : UnitTwo 1 := UnitTwo.of_shape whole.zero (by ring)

lemma odd_neg (a : UnitTwo x) : UnitTwo (-x) := by
  rw [UnitTwo,show (-x-1)/2= -((x-1)/2)-1 by ring]
  exact (whole.neg a).sub whole.one

end
end SigmaHinge

/-! Local alternatives for a rational number. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

def High (x : ℚ) := x≠0 ∧ Low x⁻¹

lemma High.bad (h : High x) (e : whole x) : False := by
  have t := h.2.mul e
  rw [inv_mul_cancel₀ h.1] at t
  exact t.bad one

lemma Low.div (h : Low x) (e : UnitTwo y) : Low (x/y) := by
  rw [div_eq_mul_inv];exact h.mul (invert e.unit)

lemma Low.int {z : ℤ} (h : 2∣z) : Low z := by
  obtain ⟨y,rfl⟩ := h
  push_cast
  exact twice (whole.int _)

lemma cases2 (x : ℚ) : Low x ∨ UnitTwo x ∨ High x := by
  by_cases e : 2∣(x.den:ℤ)
  · have p : ¬2∣x.num := by
      intro y
      have t := Nat.dvd_gcd (Int.natCast_dvd.mp (show ((2:ℕ):ℤ)∣x.num by exact y))
        (Int.natCast_dvd_natCast.mp e)
      rw [x.reduced] at t
      omega
    have b := UnitTwo.int (v:=x.num) (by rw [Int.odd_iff];omega)
    have n : x≠0 := fun z => p (by rw [z];simp)
    right;right
    refine ⟨n,?_⟩
    have y : ((x.den:ℤ):ℚ)/x.num=x⁻¹ := by
      rw [Int.cast_natCast,← inv_div, Rat.num_div_den]
    rw [←y]
    exact (Low.int e).div b
  have k : Odd (x.den:ℤ) := by rw [Int.odd_iff];omega
  by_cases a : 2∣x.num
  · left
    simpa only [Int.cast_natCast,Rat.num_div_den] using (Low.int a).div (UnitTwo.int k)
  exact .inr (.inl (UnitTwo.normal (by rw [Int.odd_iff];omega) k))

lemma split2 (a : whole x) : Low x ∨ UnitTwo x := by
  rcases cases2 x with h|h|h
  · exact .inl h
  · exact .inr h
  exact (h.bad a).elim

lemma isUnit (a : padicNorm 2 x=1) : UnitTwo x := by
  exact (split2 a.le).resolve_left fun t => t.bound.ne a

lemma product (a : UnitTwo x) (b : UnitTwo y) : UnitTwo (x*y) := by
  apply isUnit
  rw [padicNorm.mul,a.unit,b.unit,one_mul]

lemma recip (a : UnitTwo x) : UnitTwo x⁻¹ := by
  rw [←one_div];exact one.ratio a

lemma ratio_back (h : UnitTwo x⁻¹) : UnitTwo x := by
  have a := one.ratio h
  rw [div_inv_eq_mul,one_mul] at a
  exact a

end
end SigmaHinge

/-! Taylor expansion and coefficient comparison through degree five. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable {b₀ b₁ b₂ b₃ a₀ a₁ a₂ a₃ : ℚ}

def cub (l b c h x : ℚ) := l*x^3+b*x^2+c*x+h

lemma expand (j : P.natDegree=3) (x : ℚ) :
    P.eval x=cub (P.coeff 3) (P.coeff 2) (P.coeff 1) (P.coeff 0) x := by
  have w : P.natDegree<4 := by omega
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' w]
  simp [Finset.sum_range_succ,cub]
  ring

def middle (P : ℚ[X]) (w : ℚ) := P.coeff 2+3*w*P.coeff 3
def tangent (P : ℚ[X]) (w : ℚ) := 3*w^2*P.coeff 3+2*w*P.coeff 2+P.coeff 1

lemma translate (j : P.natDegree=3) (w x : ℚ) :
    P.eval (w+x)=cub (P.coeff 3) (middle P w) (tangent P w) (P.eval w) x := by
  rw [expand j,expand j]
  unfold cub middle tangent
  ring

lemma zero5 (a b c d e f : ℚ)
    (h : ∀ x : ℚ,a*x^5+b*x^4+c*x^3+d*x^2+e*x+f=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have p := h 0
  have v := h 1
  have w := h (-1)
  have j := h 2
  have k := h (-2)
  have s := h 3
  norm_num at p v w j k s
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,p⟩

lemma compare (e : ∀ x : ℚ,(cub a₃ a₂ a₁ a₀ x+1)*(x^2+(2*w+1)*x+D w)=
    cub b₃ b₂ b₁ b₀ (m*x)*(m*x)^2+1) :
    a₃=b₃*m^5 ∧ a₂+(2*w+1)*a₃=b₂*m^4 ∧
    a₁+(2*w+1)*a₂+D w*a₃=b₁*m^3 ∧
    (a₀+1)+(2*w+1)*a₁+D w*a₂=b₀*m^2 ∧
    (a₀+1)*(2*w+1)+a₁*D w=0 ∧ (a₀+1)*D w=1 := by
  have y : ∀ x : ℚ,(a₃-b₃*m^5)*x^5+(a₂+(2*w+1)*a₃-b₂*m^4)*x^4+
      (a₁+(2*w+1)*a₂+D w*a₃-b₁*m^3)*x^3+
      ((a₀+1)+(2*w+1)*a₁+D w*a₂-b₀*m^2)*x^2+
      ((a₀+1)*(2*w+1)+a₁*D w)*x+((a₀+1)*D w-1)=0 := by
    intro x
    have f := e x
    unfold cub at f
    linear_combination f
  obtain ⟨a,b,c,d,f,g⟩ := zero5 _ _ _ _ _ _ y
  exact ⟨sub_eq_zero.mp a,sub_eq_zero.mp b,sub_eq_zero.mp c,sub_eq_zero.mp d,
    f,sub_eq_zero.mp g⟩

end
end SigmaHinge

/-! Transport a cubic cofactor over an affine base and record the contact equations. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

structure Move (P Q : ℚ[X]) (q r m w : ℚ) : Prop where
  l : UnitTwo q
  r₀ : UnitTwo r
  a : UnitTwo ((P.eval q+1)/2)
  ne : m≠0
  pass : m*(q-w)=r
  lp : P.natDegree=3
  rp : Q.natDegree=3
  lead : P.coeff 3=Q.coeff 3*m^5
  quad : middle P w+(2*w+1)*P.coeff 3=Q.coeff 2*m^4
  lin : -Hc w+(2*w+1)*middle P w+D w*P.coeff 3=Q.coeff 1*m^3
  base : S w+(2*w+1)*(-Hc w)+D w*middle P w=Q.coeff 0*m^2
  slope : tangent P w= -Hc w
  contact : P.eval w+1=S w

lemma move (l : UnitTwo q) (b : UnitTwo r) (a : UnitTwo ((P.eval q+1)/2))
    (g : m≠0) (y : m*(q-w)=r) (u : P.natDegree=3) (v : Q.natDegree=3)
    (z : ∀ x : ℚ,(P.eval x+1)*D x=Q.eval (m*(x-w))*(m*(x-w))^2+1) :
    Move P Q q r m w := by
  have eqn (x : ℚ) : (cub (P.coeff 3) (middle P w) (tangent P w) (P.eval w) x+1)*
      (x^2+(2*w+1)*x+D w)=cub (Q.coeff 3) (Q.coeff 2) (Q.coeff 1)
      (Q.coeff 0) (m*x)*(m*x)^2+1 := by
    have h := z (w+x)
    rw [add_sub_cancel_left,translate u,expand v,
      show D (w+x)=x^2+(2*w+1)*x+D w by unfold D;ring] at h
    exact h
  obtain ⟨c,d,e,f,h,j⟩ := compare eqn
  have o : P.eval w+1=S w := (eq_div_iff (nz w)).mpr j
  have k : tangent P w= -Hc w := by
    rw [Hc,← neg_div,eq_div_iff (pow_ne_zero 2 (nz w))]
    linear_combination D w*h-(2*w+1)*j
  rw [k] at e
  rw [k,o] at f
  exact ⟨l,b,a,g,y,u,v,c,d,e,f,k,o⟩

end
end SigmaHinge

/-! Write the transported cubic as an affine function times the old cyclotomic factor plus an affine remainder. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

def level (P : ℚ[X]) (q m w : ℚ) := (middle P w+(q-w)*P.coeff 3)/m^2
def head (P : ℚ[X]) (m : ℚ) := P.coeff 3/m^2
def tilt (m w : ℚ) := Hc w/m^2
def offset (q m w : ℚ) := (S w-(q+w+1)*Hc w)/m^2

include j

lemma Move.input : r^2*level P q m w=P.eval q+1+Hc w*(q-w)-S w := by
  have u := translate j.lp w (q-w)
  rw [add_sub_cancel,j.slope] at u
  unfold cub at u
  rw [←j.pass,mul_pow,level,mul_comm (m^2),mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ j.ne)]
  linarith [j.contact]

lemma Move.evaluation (v : ℚ) :
    Q.eval (r+m*v)=(level P q m w+head P m*v)*D (q+v)+offset q m w-tilt m w*v := by
  rw [expand j.rp,←j.pass]
  have t := pow_ne_zero 2 j.ne
  apply mul_right_cancel₀ t
  unfold cub level head offset tilt
  have z := j.lin
  have g := j.base
  unfold D at z g ⊢
  have hn := j.ne
  field_simp
  linear_combination -(q-w+v)^3*j.lead-(q-w+v)^2*j.quad-(q-w+v)*z-g

lemma Move.gradient (v : ℚ) :
    m*tangent Q (r+m*v)=head P m*D (q+v)+
      (level P q m w+head P m*v)*(2*(q+v)+1)-tilt m w := by
  rw [←j.pass]
  apply mul_right_cancel₀ (pow_ne_zero 2 j.ne)
  unfold tangent level head tilt
  have z := j.lin
  unfold D at z ⊢
  have hn := j.ne
  field_simp
  linear_combination -3*(q-w+v)^2*j.lead-2*(q-w+v)*j.quad-z

end
end SigmaHinge

/-! A second contact recovers the first affine intercept from the two displacements. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

def weight (q v : ℚ) := v*(2*(q+v)+1)*S (q+v)

structure Join (q r y v U V A B : ℚ) : Prop where
  value : (U+V*v)*D (q+v)=S y-1-A+B*v
  balance : U=S (q+v)*((S y-1-A)*(1+weight q v)+(y-r)*Hc y)+
    v*S (q+v)*B*weight q v

lemma join_of (g : y=r+m*v)
    (l : (U+V*v)*D (q+v)=S y-1-A+B*v)
    (p : V*D (q+v)+(U+V*v)*(2*(q+v)+1)=B-m*Hc y) :
    Join q r y v U V A B := by
  refine ⟨l,?_⟩
  have a := nz (q+v)
  have c : (y-r)*Hc y=m*v*Hc y := by rw [g];ring
  rw [c,weight,show S (q+v)=1/D (q+v) by rfl]
  field_simp
  linear_combination (D (q+v)+v*(2*(q+v)+1))*l-v*D (q+v)*p

include j k in
lemma joined (h : y=r+m*v) :
    Join q r y v (level P q m w) (head P m) (offset q m w) (tilt m w) := by
  have a := j.evaluation v
  have b := j.gradient v
  rw [←h] at a b
  refine join_of h ?_ ?_
  · linarith [k.contact]
  rw [k.slope] at b
  linarith

end
end SigmaHinge

/-! The cyclotomic denominator has no root modulo two. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

lemma den (h : whole x) : UnitTwo (D x) := by
  have a : Low (x^2+x) := by
    rw [show x^2+x=x*(x+1) by ring]
    rcases split2 h with t|t
    · exact t.mul (h.add whole.one)
    rw [←sub_neg_eq_add]
    exact (odd_sub t (odd_neg one)).left h
  exact a.plus one

lemma S_unit (h : whole x) : UnitTwo (S x) := one.ratio (den h)

lemma H_unit (h : whole x) : UnitTwo (Hc x) := by
  unfold Hc
  rw [sq]
  exact ((Low.twice h).plus one).ratio (product (den h) (den h))

lemma S_rev (u : x≠0) : S x=(x⁻¹)^2*S x⁻¹ := by
  have p := nz x
  have q := nz x⁻¹
  unfold S
  rw [←mul_div_assoc,div_eq_div_iff p q]
  unfold D
  field_simp
  ring

lemma global_S (x : ℚ) : whole (S x) ∧ whole (x*S x) := by
  rcases cases2 x with t|t|t
  · have u : whole (S x) := (S_unit t.reg).unit.le
    exact ⟨u,t.reg.mul u⟩
  · have u : whole (S x) := (S_unit t.unit.le).unit.le
    exact ⟨u,(show whole x from t.unit.le).mul u⟩
  rw [S_rev t.1,show x*((x⁻¹)^2*S x⁻¹)=x⁻¹*S x⁻¹ by have := t.1;field_simp]
  have g : whole (S x⁻¹) := (S_unit t.2.reg).unit.le
  exact ⟨(t.2.reg.pow 2).mul g,t.2.reg.mul g⟩

lemma global_H (x : ℚ) : whole (Hc x) ∧ whole (x*Hc x) := by
  obtain ⟨u,v⟩ := global_S x
  rw [show Hc x=(2*(x*S x)+S x)*S x by unfold Hc S;ring,
    show x*((2*(x*S x)+S x)*S x)=(2*(x*S x)+S x)*(x*S x) by ring]
  exact ⟨by over_two,by over_two⟩

end
end SigmaHinge

/-! A large displacement forces the reciprocal and the logarithmic slope to gain powers of two. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

lemma high_gap (a : whole q) (g : High v) :
    Low (S (q+v)/2) ∧ Low (v*S (q+v)) ∧ Low (weight q v) := by
  have h := g.2
  have b := (h.mul a).plus one
  have k := nonzero b.unit
  have j : q+v=(v⁻¹*q+1)*v := by have := g.1;field_simp
  have u : Low (q+v)⁻¹ := by
    rw [j,mul_inv_rev]
    exact h.mul (invert b.unit)
  have z : q+v≠0 := j.symm ▸ mul_ne_zero k g.1
  have p : whole (v*(q+v)⁻¹) := by
    have e : v*(q+v)⁻¹=(v⁻¹*q+1)⁻¹ := by rw [j,mul_inv_rev,←mul_assoc,mul_inv_cancel₀ g.1,one_mul]
    rw [e]
    exact invert b.unit
  have t : whole (S (q+v)⁻¹) := (S_unit u.reg).unit.le
  rw [weight,S_rev z]
  constructor
  · rw [show (q+v)⁻¹^2*S (q+v)⁻¹/2=((q+v)⁻¹/2)*((q+v)⁻¹*S (q+v)⁻¹) by ring]
    exact (u.mul t).left u
  constructor
  · rw [show v*((q+v)⁻¹^2*S (q+v)⁻¹)=v*(q+v)⁻¹*((q+v)⁻¹*S (q+v)⁻¹) by ring]
    exact (u.mul t).left p
  rw [show v*(2*(q+v)+1)*((q+v)⁻¹^2*S (q+v)⁻¹)=
    (2+(q+v)⁻¹)*(v*(q+v)⁻¹)*S (q+v)⁻¹ by field_simp]
  have two : Low 2 := by simpa using Low.twice whole.one
  exact (((two.add u).mul p).mul t)

lemma fee (a : whole r) (y : ℚ) : whole ((y-r)*Hc y) := by
  rw [sub_mul]
  exact (global_H y).2.sub (a.mul (global_H y).1)

end
end SigmaHinge

/-! The two strict size inequalities imply opposite parity obstructions. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}

lemma Join.far (j : Join q r y v U V A B) (a : whole q) (b : whole r)
    (c : whole A) (d : whole B) (h : High v) : Low (U/2) := by
  obtain ⟨l,t,w⟩ := high_gap a h
  have u := (global_S y).1
  have f := fee b y
  let z := (S y-1-A)*(1+weight q v)+(y-r)*Hc y
  have e : whole z := by unfold z;have := w.reg;over_two
  rw [j.balance,add_div,←div_mul_eq_mul_div,←div_mul_eq_mul_div,
    ←div_mul_eq_mul_div (v*S (q+v)) 2 B]
  exact (l.mul e).add (w.left (whole.mul t d))

lemma Join.near (j : Join q r y v U V A B) (a : whole q) (b : whole y)
    (c : whole A) (d : whole B) (h : Low v) (w : Low (y-r)) :
    Low (U+S (q+v)*A) := by
  have s : whole (q+v) := a.add h.reg
  have p : whole (S (q+v)) := (global_S _).1
  have g := odd_sub (S_unit b) one
  have z : Low (weight q v) :=
    (h.mul ((Low.twice s).reg.add whole.one)).mul p
  have t : Low (S y-1+(S y-1-A)*weight q v+(y-r)*Hc y) :=
    (g.add (z.left (g.reg.sub c))).add (w.mul (global_H _).1)
  convert (t.left p).add (((h.mul p).mul d).mul z.reg) using 1
  rw [j.balance]
  ring

lemma Join.same (j : Join q r y v U V A B) (a : whole q) (b : whole y)
    (c : UnitTwo A) (d : whole B) (h : Low v) (w : Low (y-r)) (u : Low U) :
    False := by
  have z := (j.near a b c.unit.le d h w).sub u
  rw [add_sub_cancel_left] at z
  exact z.bad (product (S_unit (a.add h.reg)) c)

end
end SigmaHinge

/-! Evaluate at the prime to test the two constant terms. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

lemma parity (a : UnitTwo ((x+1)/2)) : UnitTwo x := by
  have v : whole ((x+1)/2) := a.unit.le
  rw [UnitTwo,show (x-1)/2=(x+1)/2-1 by ring]
  exact v.sub whole.one

lemma cancel_odd (a : UnitTwo x) (b : Low (x*y)) : Low y := by
  have w := b.left (invert a.unit)
  rwa [←mul_assoc,inv_mul_cancel₀ (nonzero a.unit),one_mul] at w

lemma low_offset (q' : whole q) (t : UnitTwo (U*D q+A))
    (g : Low U) : UnitTwo A := by
  have b := (g.mul (den q').unit.le).take t
  rwa [add_sub_cancel_left] at b

lemma Join.clash (j : Join q r y v U V A B) (a : whole q) (b : whole y)
    (c : whole U) (d : whole B) (h : Low v) (w : Low (y-r)) (k : UnitTwo (U*D q+A)) :
    False := by
  rcases split2 c with u|u
  · exact j.same a b (low_offset a k u) d h w u
  have g := odd_sub k (product u (den a))
  rw [add_sub_cancel_left] at g
  have z := (j.near a b g.reg d h w).sub (g.left (global_S (q+v)).1)
  rw [add_sub_cancel_right] at z
  exact z.bad u

include j k in
lemma output : UnitTwo (level P q m w*D q+offset q m w) := by
  have a := j.evaluation 0
  simp only [mul_zero,add_zero,sub_zero] at a
  rw [←a]
  exact parity k.a

end
end SigmaHinge

/-! The two normalized coefficients are integral at two for every nonzero slope. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

lemma cost (a : whole q) (w : ℚ) :
    whole (Hc w*(q-w)) ∧ whole (Hc w*(q-w)^2) := by
  obtain ⟨u,v⟩ := global_S w
  have t : whole ((q-w)*S w) := by
    rw [sub_mul]
    exact (a.mul u).sub v
  constructor
  · rw [mul_sub,mul_comm _ w]
    exact ((global_H w).1.mul a).sub (global_H w).2
  have b : whole (2*w+1) ∨ High w := by
    rcases cases2 w with r|r|r
    · exact .inl ((Low.twice r.reg).reg.add whole.one)
    · exact .inl ((Low.twice r.unit.le).reg.add whole.one)
    exact .inr r
  rw [show Hc w*(q-w)^2=((2*(w*S w)+S w)*(q-w))*((q-w)*S w) by unfold Hc S;ring]
  rcases b with c|c
  · rw [show (2*(w*S w)+S w)*(q-w)=(2*w+1)*((q-w)*S w) by ring]
    exact (c.mul t).mul t
  obtain ⟨l,h,g⟩ := high_gap (q:=0) whole.zero c
  rw [weight,zero_add] at g
  have i : whole ((2*(w*S w)+S w)*(q-w)) := by
    rw [mul_sub,show (2*(w*S w)+S w)*w=w*(2*w+1)*S w by ring]
    have := g.reg
    over_two
  exact i.mul t

include j

lemma Move.level_reg : whole (level P q m w) := by
  have a : whole (r^2*level P q m w) := by
    rw [j.input]
    have h : whole (P.eval q) := (parity j.a).unit.le
    exact ((h.add whole.one).add (cost j.l.unit.le w).1).sub (global_S w).1
  rwa [whole,padicNorm.mul,sq,padicNorm.mul,j.r₀.unit,one_mul,one_mul] at a

lemma Move.tilt_reg : whole (tilt m w) := by
  have u : tilt m w*r^2=Hc w*(q-w)^2 := by
    rw [tilt,←j.pass,mul_pow]
    have := j.ne
    field_simp
  have b := (cost j.l.unit.le w).2
  rw [←u,whole,padicNorm.mul,sq,padicNorm.mul,j.r₀.unit,one_mul,mul_one] at b
  exact b

end
end SigmaHinge

/-! At a contracting slope the normalized intercept is exactly twice a unit. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

lemma high_fee (a : whole q) (b : High w) :
    Low ((Hc w*(q-w)-S w)/2) := by
  obtain ⟨u,v,_⟩ := high_gap (q:=0) whole.zero b
  rw [zero_add] at u v
  have p : whole ((q-w)*S w) := by
    rw [sub_mul]
    exact (a.mul (global_S w).1).sub v.reg
  convert ((v.add u).mul p).sub u using 1
  unfold Hc S
  ring

include j

lemma Move.pole (h : Low m) : High w := by
  rcases cases2 w with u|u|u
  · have a := h.mul ((show whole q from j.l.unit.le).sub u.reg)
    rw [j.pass] at a
    exact (a.bad j.r₀).elim
  · have a := h.mul ((show whole q from j.l.unit.le).sub u.unit.le)
    rw [j.pass] at a
    exact (a.bad j.r₀).elim
  exact u

lemma Move.precise (h : Low m) : UnitTwo (level P q m w/2) := by
  have v := (high_fee j.l.unit.le (j.pole h)).plus j.a
  rw [show (Hc w*(q-w)-S w)/2+(P.eval q+1)/2=r^2*(level P q m w/2) by
    linear_combination -j.input/2] at v
  rw [sq] at v
  apply isUnit
  have e := v.unit
  rwa [padicNorm.mul,padicNorm.mul,j.r₀.unit,one_mul,one_mul] at e

lemma Move.level_low (h : Low m) : Low (level P q m w) := (j.precise h).unit.le

end
end SigmaHinge

/-! A pole at the old contact suppresses the affine slope. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

lemma weight_low (a : whole q) (b : High w) :
    Low (Hc w*(q-w)^2) := by
  obtain ⟨u,v,t⟩ := high_gap (q:=0) whole.zero b
  rw [zero_add] at u v
  rw [weight,zero_add] at t
  have y := Low.shape (x:=S w) u.reg (by ring)
  have p : Low ((q-w)*S w) := by
    rw [sub_mul]
    exact (y.left a).sub v
  have r := ((Low.twice v.reg).add y).mul a
  convert p.left (r.sub t).reg using 1
  rw [show Hc w=(2*w+1)*S w^2 by unfold Hc S;ring]
  ring

include j in
lemma Move.tilt_low (h : Low m) : Low (tilt m w) := by
  apply cancel_odd (product j.r₀ j.r₀)
  rw [←sq,←j.pass,tilt,mul_pow]
  convert weight_low j.l.unit.le (j.pole h) using 1
  have := j.ne
  field_simp

lemma Join.scale (j : Join q r y v U V A B) (h : whole q) (g : whole y)
    (a : Low U) (b : UnitTwo A) (c : Low B) (l : UnitTwo v) :
    UnitTwo V := by
  have t := c.mul l.unit.le
  have e := ((odd_sub (S_unit g) one).plus (odd_neg b))
  have w := t.plus e
  rw [add_comm (B*v),←sub_eq_add_neg,j.value.symm] at w
  have d := den (h.add l.unit.le)
  have p := w.ratio d
  rw [mul_div_cancel_right₀ _ (nonzero d.unit)] at p
  have o := a.take p
  rw [add_sub_cancel_left] at o
  have z := o.ratio l
  rwa [mul_div_cancel_right₀ _ (nonzero l.unit)] at z

end
end SigmaHinge

/-! Each contraction is immediately balanced, and every expansion has a contracting predecessor. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

include j k

omit k in
lemma centers : y=r+m*((y-r)/m) := by
  rw [mul_div_cancel₀ _ j.ne];ring

lemma balance (h : Low m) : UnitTwo ((y-r)/m) := by
  have g := joined j k (centers j)
  have a := j.level_low h
  have b := low_offset j.l.unit.le (output j k) a
  rcases cases2 ((y-r)/m) with t|t|t
  · have v := h.mul t.reg
    rw [mul_div_cancel₀ _ j.ne] at v
    have z := v.plus j.r₀
    rw [sub_add_cancel] at z
    exact (g.same j.l.unit.le z.unit.le b j.tilt_reg t v a).elim
  · exact t
  exact ((g.far j.l.unit.le j.r₀.unit.le b.unit.le j.tilt_reg t).bad (j.precise h)).elim

lemma shrink (h : Low m) : UnitTwo (m*n) ∧ UnitTwo (head P m) := by
  have a := balance j k h
  have z := h.mul a.unit.le
  rw [mul_div_cancel₀ _ j.ne] at z
  have e := z.plus j.r₀
  rw [sub_add_cancel] at e
  have u := j.level_low h
  have g := joined j k (centers j)
  refine ⟨?_,g.scale j.l.unit.le e.unit.le u
    (low_offset j.l.unit.le (output j k) u) (j.tilt_low h) a⟩
  have t := product k.r₀ (recip (odd_neg a))
  have d : m*n*(-((y-r)/m))=p := by
    rw [←k.pass];have := j.ne;field_simp;ring
  rw [←d,mul_assoc,mul_inv_cancel₀ (nonzero (odd_neg a).unit),mul_one] at t
  exact t

lemma expand_back (h : High n) : Low m := by
  have z : Low (y-r) := by
    rw [show y-r=n⁻¹*(-p) by rw [←k.pass];have := k.ne;field_simp;ring]
    exact h.2.mul (odd_neg k.r₀).unit.le
  have e := z.plus j.r₀
  rw [sub_add_cancel] at e
  have g := joined j k (centers j)
  have t (w : whole m⁻¹) : False := by
    have a : Low ((y-r)/m) := by rw [div_eq_mul_inv];exact z.mul w
    exact g.clash j.l.unit.le e.unit.le j.level_reg j.tilt_reg a z (output j k)
  rcases cases2 m with a|a|a
  · exact a
  · exact (t (invert a.unit)).elim
  exact (t a.2.reg).elim

end
end SigmaHinge

/-! The center of the state quintic obeys a first-order affine recurrence. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

def center (P : ℚ[X]) (q : ℚ) := P.coeff 2/P.coeff 3+5*q

lemma lead_ne (h : P.natDegree=3) : P.coeff 3≠0 := by
  rw [←h]
  exact leadingCoeff_ne_zero.mpr (by intro w;simp [w] at h)

include j

lemma Move.advance : center Q r=m*(center P q+1) := by
  have e := j.quad
  unfold middle at e
  have a := lead_ne j.rp
  have t := j.ne
  rw [center,center,j.lead,←j.pass]
  rw [j.lead] at e
  field_simp
  linear_combination -e

lemma Move.charge : head P m*(m*center P q)=
    m*level P q m w+2*head P m*(m*q+r) := by
  rw [center,level,head,middle,←j.pass]
  have t := j.ne
  have e := lead_ne j.lp
  field_simp
  ring

include k

lemma Move.before (a : Low m) : Low (m*center P q) := by
  have c := (shrink j k a).2
  apply cancel_odd c
  rw [j.charge]
  have v := ((a.mul j.l.unit.le).reg.add j.r₀.unit.le)
  exact (a.mul j.level_reg).add (((Low.twice c.unit.le).mul v))

lemma Move.after (a : Low m) : UnitTwo (m*center R p) := by
  have c := (shrink j k a).1
  rw [k.advance,j.advance,
    show m*(n*(m*(center P q+1)+1))=(m*center P q+m+1)*(m*n) by ring]
  exact product (((j.before k a).add a).plus one) c

end
end SigmaHinge

/-! A local witness survives every ordinary step and obstructs another contraction. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

def Mark (P : ℚ[X]) (q : ℚ) :=
  ∃ a : ℚ,Low a ∧ UnitTwo (head P a) ∧ UnitTwo (a*center P q)

lemma power (u : UnitTwo x) (d : ℕ) : UnitTwo (x^d) := by
  induction d with
  | zero => rw [pow_zero];exact one
  | succ d ih => rw [pow_succ];exact product ih u

lemma root (a : UnitTwo (x^2)) : UnitTwo x := by
  apply isUnit
  have p := a.unit
  rw [sq,padicNorm.mul] at p
  nlinarith [padicNorm.nonneg (p:=2) x]

include j

lemma Move.next_head (a : ℚ) : head Q a=head P a/m^5 := by
  rw [head,head,j.lead,div_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero 5 j.ne)]

lemma Move.carry (u : UnitTwo m) (h : Mark P q) : Mark Q r := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨a,b,?_,?_⟩
  · rw [j.next_head]
    exact c.ratio (power u 5)
  rw [j.advance,show a*(m*(center P q+1))=m*(a+a*center P q) by ring]
  exact product u (b.plus d)

include k

lemma Move.mark (u : Low m) : Mark R p := by
  obtain ⟨a,b⟩ := shrink j k u
  refine ⟨m,u,?_,j.after k u⟩
  rw [k.next_head,j.next_head,div_div,←mul_pow]
  exact b.ratio (power a 5)

lemma Move.block (h : Mark P q) (u : Low m) : False := by
  obtain ⟨a,_,c,d⟩ := h
  have b := (shrink j k u).2
  have a₀ : a≠0 := by rintro rfl;simpa using nonzero d.unit
  have v : UnitTwo ((m/a)^2) := by
    have t := c.ratio b
    have z := lead_ne j.lp
    have p := j.ne
    rw [head,head] at t
    rw [div_pow]
    convert t using 1
    field_simp
  have e := product (root v) d
  rw [←mul_assoc,div_mul_cancel₀ _ a₀] at e
  exact (j.before k u).bad e

end
end SigmaHinge

/-! After a balanced pair, every subsequent slope except possibly the last is a unit. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable {F : ℕ → ℚ[X]} {X Y W : Row} {K i l b₀ a₀ : ℕ}

def Walk (K : ℕ) (F : ℕ → ℚ[X]) (X Y W : Row) :=
  ∀ i< K, Move (F i) (F (i+1)) (X i) (X (i+1)) (Y i) (W i)

lemma Walk.stay (h : Walk K F X Y W)
    (a : Mark (F (i+1)) (X (i+1))) (p : ¬Low (Y i))
    (b : i+1≤ l) (e : l+1< K) :
    Mark (F (l+1)) (X (l+1)) ∧ UnitTwo (Y l) := by
  induction l, b using Nat.le_induction with
  | base =>
    have f := h (i+1) (by omega)
    have v : UnitTwo (Y (i+1)) := by
      rcases cases2 (Y (i+1)) with u|u|u
      · exact (f.block (h _ e) a u).elim
      · exact u
      exact (p (expand_back (h i (by omega)) f u)).elim
    exact ⟨f.carry v a,v⟩
  | succ l _ ih =>
    obtain ⟨m,t⟩ := ih (by omega)
    have f := h (l+1) (by omega)
    have v : UnitTwo (Y (l+1)) := by
      rcases cases2 (Y (l+1)) with u|u|u
      · exact (f.block (h _ e) m u).elim
      · exact u
      exact ((expand_back (h l (by omega)) f u).bad t).elim
    exact ⟨f.carry v m,v⟩

lemma Walk.tail (h : Walk K F X Y W) (u : Low (Y i)) (b : i+2≤ l)
    (e : l+1< K) : UnitTwo (Y l) := by
  have f := h i (by omega)
  have g := h (i+1) (by omega)
  have p : ¬Low (Y (i+1)) := fun a => (u.mul a.reg).bad (shrink f g u).1
  exact (h.stay (f.mark g u) p b e).2

end
end SigmaHinge

/-! Half the chain, up to a constant, has only local units as slopes. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable {F : ℕ → ℚ[X]} {X Y W : Row} {K i l b₀ a₀ : ℕ}

def Clean (K : ℕ) (F : ℕ → ℚ[X]) (X Y W : Row) :=
  Walk K F X Y W ∧ ∀ i< K, UnitTwo (Y i)

lemma Walk.cut (h : Walk K F X Y W) (b : i+l≤ K) :
    Walk l (fun j => F (i+j)) (fun j => X (i+j))
      (fun j => Y (i+j)) (fun j => W (i+j)) := by
  intro j t
  exact h (i+j) (by omega)

theorem Walk.stretch (h : Walk K F X Y W) (a : 2*l+3≤ K) :
    ∃ i, i+l≤ K ∧ Clean l (fun j => F (i+j)) (fun j => X (i+j))
      (fun j => Y (i+j)) (fun j => W (i+j)) := by
  by_cases s : ∃ i≤ l, Low (Y i)
  · obtain ⟨i,b,t⟩ := s
    refine ⟨i+2,by omega,h.cut (by omega),?_⟩
    intro j e
    exact h.tail t (l:=i+2+j) (by omega) (by omega)
  refine ⟨1,by omega,h.cut (by omega),?_⟩
  intro j e
  change UnitTwo (Y (1+j))
  rw [Nat.add_comm]
  rcases cases2 (Y (j+1)) with t|t|t
  · exact (s ⟨j+1,by omega,t⟩).elim
  · exact t
  exact (s ⟨j,e.le,expand_back (h j (by omega)) (h (j+1) (by omega)) t⟩).elim

end
end SigmaHinge

/-! Two unit slopes force even cubic and quadratic coefficients. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g h e d A B C L V U T H : ℚ}
variable (j : Move P Q q r m w) (k : Move Q R r p n y)

include j

lemma Move.even_root (h : UnitTwo m) : Low w := by
  have u := j.r₀.ratio h
  rw [←j.pass,mul_div_cancel_left₀ _ j.ne] at u
  have t := odd_sub j.l u
  rwa [sub_sub_cancel] at t

lemma Move.even_level (h : UnitTwo m) :
    Low (P.coeff 2+(q+2*w)*P.coeff 3) := by
  have u := j.even_root h
  have b := product (H_unit u.reg) (u.take j.l)
  have f := odd_sub b (S_unit u.reg)
  have a := Low.shape (x:=P.eval q+1) j.a.unit.le (by ring)
  have p := a.add f
  rw [←add_sub_assoc,←j.input,sq] at p
  have z := (cancel_odd (product j.r₀ j.r₀) p).mul (power h 2).unit.le
  rw [level,div_mul_cancel₀ _ (pow_ne_zero _ j.ne),middle] at z
  convert z using 1
  ring

include k

lemma Move.even_top (h : UnitTwo m) (e : UnitTwo n) :
    Low (P.coeff 3) ∧ Low (P.coeff 2) := by
  have d := j.even_root h
  have f := k.even_root e
  have z := j.even_level h
  have g := ((k.even_level e).mul (power h 4).unit.le).sub z
  have o := (((Low.twice d.reg).add (Low.twice (f.reg.mul (invert h.unit)))).plus one)
  have p : Low ((2*w+2*(y*m⁻¹)+1)*P.coeff 3) := by
    convert g using 1
    have t := j.quad
    unfold middle at t
    have l := j.ne
    simp only [j.lead,←j.pass] at t ⊢
    field_simp
    linear_combination t
  have a := cancel_odd o p
  have b := z.sub (a.left ((show whole q from j.l.unit.le).add (Low.twice d.reg).reg))
  rw [add_sub_cancel_right] at b
  exact ⟨a,b⟩

end
end SigmaHinge

/-! Every pair of ordinary transitions yields one normalized cubic tile. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g e d A B C L V U T H : ℚ}
variable {E G E₁ G₁ b₁ c₁ c : ℚ}

structure Tile (P Q : ℚ[X]) (q r E G b c : ℚ) : Prop where
  mv : Move P Q q r (1+2*b) (2*c)
  top : P.coeff 3=2*E
  mid : P.coeff 2=2*G
  e : whole E
  g : whole G
  sb : whole b
  sc : whole c

lemma tile (j : Move P Q q r m w) (k : Move Q R r p n y)
    (h : UnitTwo m) (e : UnitTwo n) :
    Tile P Q q r (P.coeff 3/2) (P.coeff 2/2) ((m-1)/2) (w/2) := by
  obtain ⟨a,b⟩ := j.even_top k h e
  exact ⟨by rw [show 1+2*((m-1)/2)=m by ring,show 2*(w/2)=w by ring];exact j,
    by ring,by ring,a,b,h,j.even_root h⟩

def rate (E G c : ℚ) := -K c-6*c^2*E-2*c*G
def flat (E G c : ℚ) := J c+2*c*K c+8*c^3*E+2*c^2*G

variable (h : Tile P Q q r E G b c)
include h

lemma Tile.rate : P.coeff 1= -1+4*SigmaHinge.rate E G c := by
  have e := h.mv.slope
  rw [tangent,h.top,h.mid,expand_H] at e
  unfold SigmaHinge.rate
  linarith

lemma Tile.flat : P.coeff 0=4*SigmaHinge.flat E G c := by
  have e := h.mv.contact
  rw [expand h.mv.lp,cub,h.top,h.mid,h.rate,expand_S] at e
  unfold SigmaHinge.flat
  unfold SigmaHinge.rate at e
  linarith

lemma Tile.eval : P.eval q=cub (2*E) (2*G) (-1+4*SigmaHinge.rate E G c)
    (4*SigmaHinge.flat E G c) q := by
  rw [expand h.mv.lp,h.top,h.mid,h.rate,h.flat]

end
end SigmaHinge

/-! The two leading coordinates form a shear modulo two. The remaining parameters lift from them. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g e d A B C L V U T H : ℚ}
variable {E G E₁ G₁ b₁ c₁ c : ℚ}
variable (h : Tile P Q q r E G b c) (j : Tile Q R r p E₁ G₁ b₁ c₁)

def dE (u b : ℚ) := -u*(5*b+20*b^2+40*b^3+40*b^4+16*b^5)
def dG (E v b c : ℚ) := 5*c*E+deltaE v b

def liftB (E G b c u v w : ℚ) :=
  rate u v w*(1+2*b)^3-(b+3*b^2+2*b^3)-(2*c*G+4*c*E+14*c^2*E-K c)

def liftC (E G b c u v w : ℚ) :=
  (c+2*c^2)*G+3*c*D (2*c)*E-c+J c-(1+4*c)*K c-flat u v w*(1+2*b)^2

include h

lemma Tile.baseEq : (r-q)/2=deltaQ q b c := by
  rw [←h.mv.pass,deltaQ];ring

include j

lemma Tile.leading : (E₁-E)/2=dE E₁ b := by
  have k := h.mv.lead
  rw [h.top,j.top] at k
  unfold dE
  linarith

lemma Tile.shear : (G₁-G-E)/2=dG E G₁ b c := by
  have k := h.mv.quad
  rw [middle,h.top,h.mid,j.mid] at k
  unfold dG deltaE
  linarith

lemma Tile.solveB : b= -G-E+2*liftB E G b c E₁ G₁ c₁ := by
  have k := h.mv.lin
  rw [expand_H,middle,h.top,h.mid,j.rate,D] at k
  unfold liftB
  linarith

lemma Tile.solveC : c=G+2*liftC E G b c E₁ G₁ c₁ := by
  have k := h.mv.base
  rw [expand_S,expand_H,middle,h.top,h.mid,j.flat,D] at k
  unfold liftC D
  linarith

end
end SigmaHinge

/-! The normalized lower coefficients and the prime cofactor preserve the order of regularity. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}

lemma smoothRate (u : Fine d n E) (v : Fine d n G) (w : Fine d n C) :
    Fine d n (fun i => rate (E i) (G i) (C i)) := by
  have a := w.mapK
  change Fine d n (-(fun i => K (C i))-6*C^2*E-2*C*G)
  fine_ops

lemma smoothFlat (u : Fine d n E) (v : Fine d n G) (w : Fine d n C) :
    Fine d n (fun i => flat (E i) (G i) (C i)) := by
  have a := w.mapK
  have b := w.mapJ
  change Fine d n ((fun i => J (C i))+2*C*(fun i => K (C i))+8*C^3*E+2*C^2*G)
  fine_ops

lemma smoothEval (u : Fine d n E) (v : Fine d n G) (w : Fine d n C) (q : Fine d n X) :
    Fine d n (fun i => cub (2*E i) (2*G i) (-1+4*rate (E i) (G i) (C i))
      (4*flat (E i) (G i) (C i)) (X i)) := by
  have p := smoothRate u v w
  have s := smoothFlat u v w
  change Fine d n (2*E*X^3+2*G*X^2+
    (-1+4*(fun i => rate (E i) (G i) (C i)))*X+
      4*(fun i => flat (E i) (G i) (C i)))
  fine_ops

lemma smoothDE (u : Fine d n U) (b : Fine d n B) :
    Fine d n (fun i => dE (U i) (B i)) := by
  change Fine d n (-U*(5*B+20*B^2+40*B^3+40*B^4+16*B^5))
  fine_ops

lemma smoothDG (e : Fine d n E) (v : Fine d n V) (b : Fine d n B) (c : Fine d n C) :
    Fine d n (fun i => dG (E i) (V i) (B i) (C i)) := by
  have j := v.deltaE b
  change Fine d n (5*C*E+(fun i => deltaE (V i) (B i)))
  fine_ops

end
end SigmaHinge

/-! Each correction to a slope or a root gains an order after doubling. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}

variable (e : Fine d n E) (g : Fine d n G) (b : Fine d n B) (c : Fine d n C)
  (u : Fine d n U) (v : Fine d n V) (w : Fine d n W)

include e g b c u v w

lemma smoothB :
    Fine d n (fun i => liftB (E i) (G i) (B i) (C i) (U i) (V i) (W i)) := by
  have p := smoothRate u v w
  have s := c.mapK
  change Fine d n ((fun i => rate (U i) (V i) (W i))*(1+2*B)^3-(B+3*B^2+2*B^3)-
    (2*C*G+4*C*E+14*C^2*E-(fun i => K (C i))))
  fine_ops

lemma smoothC :
    Fine d n (fun i => liftC (E i) (G i) (B i) (C i) (U i) (V i) (W i)) := by
  have p := smoothFlat u v w
  have r := c.mapD
  have s := c.mapK
  have t := c.mapJ
  change Fine d n ((C+2*C^2)*G+3*C*(fun i => D (2*C i))*E-C+(fun i => J (C i))-
    (1+4*C)*(fun i => K (C i))-(fun i => flat (U i) (V i) (W i))*(1+2*B)^2)
  fine_ops

end
end SigmaHinge

/-! Two successive shear steps yield one ordinary half-difference along either phase. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
variable {Z : Row}

def phase (t : ℕ) (X : Row) : Row := fun i => X (t+2*i)
def jump (t : ℕ) (X : Row) : Row := fun i => (X (t+2*i+1)-X (t+2*i))/2
def shear (t : ℕ) (E G : Row) : Row :=
  fun i => (G (t+2*i+1)-G (t+2*i)-E (t+2*i))/2

lemma raise (q : Fine d n (phase t X))
    (a : Fine d (n-1) (jump t X)) (b : Fine d (n-1) (jump (t+1) X)) :
    Fine (d+1) n (phase t X) := by
  refine ⟨q.all,(a.add b).congr ?_⟩
  intro i _
  simp only [Pi.add_apply,jump,diff,phase]
  rw [show t+1+2*i=t+2*i+1 by omega,show t+2*(i+1)=t+2*i+1+1 by omega]
  ring

lemma raiseG (q : Fine d n (phase t G)) (p : Fine d n (phase t E))
    (a : Fine d (n-1) (jump t E)) (u : Fine d (n-1) (shear t E G))
    (v : Fine d (n-1) (shear (t+1) E G)) : Fine (d+1) n (phase t G) := by
  refine ⟨q.all,((((p.cut (Nat.sub_le n 1)).add a).add u).add v).congr ?_⟩
  intro i _
  simp only [Pi.add_apply,shear,jump,diff,phase]
  rw [show t+1+2*i=t+2*i+1 by omega,show t+2*(i+1)=t+2*i+1+1 by omega]
  ring

def Band (k : ℕ) (F : ℕ → ℚ[X]) (X E G B C : Row) :=
  ∀ i< k, Tile (F i) (F (i+1)) (X i) (X (i+1)) (E i) (G i) (B i) (C i)

structure Order (d n t : ℕ) (X E G B C : Row) : Prop where
  x : Fine d n (phase t X)
  e : Fine d n (phase t E)
  g : Fine d n (phase t G)
  b : Fine d n (phase t B)
  c : Fine d n (phase t C)

end
end SigmaHinge

/-! On a short segment, one-step increments retain the regularity of the two phases. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
variable {Z : Row}
variable (h : Band k F X E G B C)
variable (a : Order d n t X E G B C) (u : Order d n (t+1) X E G B C)

include h

lemma Band.init (p : t+2*n≤ k) : Order 0 n t X E G B C := by
  constructor
  · exact fun i l => (h (t+2*i) (by omega)).mv.l.unit.le
  · exact fun i l => (h (t+2*i) (by omega)).e
  · exact fun i l => (h (t+2*i) (by omega)).g
  · exact fun i l => (h (t+2*i) (by omega)).sb
  exact fun i l => (h (t+2*i) (by omega)).sc

include a

lemma Band.jumpX (p : t+2*n≤ k) : Fine d (n-1) (jump t X) := by
  refine ((a.x.deltaQ a.b a.c).cut (Nat.sub_le n 1)).congr ?_
  intro i l
  exact (h (t+2*i) (by omega)).baseEq.symm

include u

lemma Band.jumpE (p : t+2*n≤ k) : Fine d (n-1) (jump t E) := by
  refine ((smoothDE u.e a.b).cut (Nat.sub_le n 1)).congr ?_
  intro i l
  simp only [jump,phase,show t+1+2*i=t+2*i+1 by omega]
  exact ((h (t+2*i) (by omega)).leading (h (t+2*i+1) (by omega))).symm

lemma Band.shearG (p : t+2*n≤ k) : Fine d (n-1) (shear t E G) := by
  refine ((smoothDG a.e u.g a.b a.c).cut (Nat.sub_le n 1)).congr ?_
  intro i l
  simp only [shear,phase,show t+1+2*i=t+2*i+1 by omega]
  exact ((h (t+2*i) (by omega)).shear (h (t+2*i+1) (by omega))).symm

end
end SigmaHinge

/-! The unipotent change of coordinates lifts regularity one order per pair of spare transitions. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
variable {Z : Row}
variable (h : Band k F X E G B C)
variable (a : Order d n t X E G B C) (u : Order d n (t+1) X E G B C)

include h

include a u in
lemma Band.boost (z : Order d n (t+2) X E G B C) (p : t+2*n+2≤ k) :
    Order (d+1) n t X E G B C := by
  have l : t+2*n≤ k := by omega
  have r : t+1+2*n≤ k := by omega
  have j := h.jumpE a u l
  have e := raise a.e j (h.jumpE u z r)
  have g := raiseG a.g a.e j (h.shearG a u l) (h.shearG u z r)
  have f := smoothB a.e a.g a.b a.c u.e u.g u.c
  have s := smoothC a.e a.g a.b a.c u.e u.g u.c
  refine ⟨raise a.x (h.jumpX a l) (h.jumpX u r),e,g,
    ((g.neg.sub e).add f.twice).congr ?_,(g.add s.twice).congr ?_⟩
  · intro i b
    simp only [Pi.mul_apply,Pi.ofNat_apply,Pi.add_apply,Pi.neg_apply,Pi.sub_apply,phase,
      show t+1+2*i=t+2*i+1 by omega]
    exact ((h (t+2*i) (by omega)).solveB (h (t+2*i+1) (by omega))).symm
  intro i b
  simp only [Pi.mul_apply,Pi.ofNat_apply,Pi.add_apply,phase,
    show t+1+2*i=t+2*i+1 by omega]
  exact ((h (t+2*i) (by omega)).solveC (h (t+2*i+1) (by omega))).symm

lemma Band.regular (p : t+2*n+2*d≤ k) : Order d n t X E G B C := by
  induction d generalizing t with
  | zero => exact h.init (by omega)
  | succ d ih =>
    exact h.boost (ih (t:=t) (by omega)) (ih (t:=t+1) (by omega))
      (ih (t:=t+2) (by omega)) (by omega)

theorem Band.pair (p : t+2*n+2*d≤ k) :
    Fine d n (phase t X) ∧ Fine d n (phase t (fun i => (F i).eval (X i))) := by
  have v := h.regular p
  exact ⟨v.x,(smoothEval v.e v.g v.c v.x).congr
    (fun i b => (h (t+2*i) (by omega)).eval.symm)⟩

end
end SigmaHinge

/-! Extract simultaneous regularity on either residue class of a unit-slope stretch. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}

theorem Clean.regular (h : Clean k F X Y W) (p : t+2*n+2*d+1≤ k) :
    Fine d n (phase t X) ∧ Fine d n (phase t (fun i => (F i).eval (X i))) := by
  have z : Band (k-1) F X (fun i => (F i).coeff 3/2) (fun i => (F i).coeff 2/2)
      (fun i => (Y i-1)/2) (fun i => W i/2) :=
    fun i b => tile (h.1 i (by omega)) (h.1 (i+1) (by omega))
      (h.2 i (by omega)) (h.2 (i+1) (by omega))
  exact z.pair (by omega)

lemma table_four {a : ℕ → ℕ}
    (p : ∀ i≤4,Fine (2*d) (6*d+11) (phase i (fun j => (a j:ℚ))))
    (b : ∀ i≤12*d+24,a i<2^d) :
    ∃ T,SigmaRecurrencePure.Table d 4 0 a T := by
  let f (i) := phase i (fun j => (a j:ℚ))
  refine ⟨fun i => fit (f i) d 0,fun i => SigmaRecurrencePure.expand_degree d _,?_⟩
  intro i h j l
  have z : Solid (f i) := fun m => ⟨a (i+2*m),by simp [f,phase]⟩
  have v : ∀ m<6*d+11,|f i m|<2^d := by
    intro m r
    change |(a (i+2*m):ℚ)|<2^d
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast b (i+2*m) (by omega)
  rw [show (0:ℕ)+i+4*j=i+2*(0+2*j) by omega]
  have a₀ := fit_eval (f:=f i) (n:=6*d+11) (j:=j) (i:=0) (d:=d)
    (fun _ w => SigmaOar.zero (p i h) z v w) (by omega)
  exact a₀

end
end SigmaHinge

/-! Regularity on the two phases forces a forbidden cycle with four polynomial states. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
open SigmaRecurrencePure (Table horizon)
variable {a q : ℕ → ℕ} {N : ℕ}

theorem Clean.bound (h : Clean k F (fun i => (q i:ℚ)) Y W)
    (u : ∀ i≤ k,(F i).eval (q i:ℚ)=a i)
    (b : ∀ i≤ k,a i<2^d ∧ q i<2^d)
    (p : ∀ i≤ k,(a i).Prime ∧ (q i).Prime ∧ 5< a i ∧ 5< q i)
    (s : ∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) :
    k≤16*d+26 := by
  by_contra! z
  have g (i : ℕ) (l : i≤4) := h.regular (t:=i) (n:=6*d+11) (d:=2*d) (by omega)
  have f (i : ℕ) (l : i≤4) : Fine (2*d) (6*d+11) (phase i (fun j => (a j:ℚ))) := by
    refine (g i l).2.congr ?_
    intro j r
    exact u (i+2*j) (by omega)
  obtain ⟨M,j⟩ := table_four f (fun i w => (b i (by omega)).1)
  obtain ⟨L,y⟩ := table_four (a:=q) (d:=d) (fun i l => (g i l).1)
    (fun i w => (b i (by omega)).2)
  have v : horizon 0 d 4≤ k := by unfold horizon;omega
  have c (i : ℕ) (l : i<4) :
      SigmaTranslatedPrimePure.Large 4 (M i) ∧ SigmaTranslatedPrimePure.Large 4 (L i) :=
    ⟨j.big (fun r w => ⟨(p r (w.trans v)).1,(p r (w.trans v)).2.2.1⟩) l.le,
      y.big (fun r w => ⟨(p r (w.trans v)).2.1,(p r (w.trans v)).2.2.2⟩) l.le⟩
  have t := fun i w => j.rule y (fun i r => s i (r.trans_le v)) (i:=i) w
  have e : 0<(4:ℕ) := by decide
  exact SigmaTranslatedPrimePure.impossible
    ⟨e,c,t,j.back y,SigmaRecurrencePure.active e c t (j.back y)⟩

end
end SigmaHinge

/-! The length of a cubic-cofactor walk is bounded by thirty-two bit lengths plus fifty-six. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
open SigmaRecurrencePure (Table horizon)
variable {a q : ℕ → ℕ} {N : ℕ}

theorem Walk.bound (h : Walk k F (fun i => (q i:ℚ)) Y W)
    (u : ∀ i≤ k,(F i).eval (q i:ℚ)=a i)
    (b : ∀ i≤ k,a i<2^d ∧ q i<2^d)
    (p : ∀ i≤ k,(a i).Prime ∧ (q i).Prime ∧ 5< a i ∧ 5< q i)
    (s : ∀ i< k,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) :
    k≤32*d+56 := by
  by_contra! z
  obtain ⟨i,j,g⟩ := h.stretch (l:=16*d+27) (by omega)
  have w := Clean.bound (q:=fun t => q (i+t)) (a:=fun t => a (i+t)) (d:=d) g
    (fun t l => u (i+t) (by omega))
    (fun t l => b (i+t) (by omega))
    (fun t l => p (i+t) (by omega))
    (fun t l => s (i+t) (by omega))
  omega

lemma residue {n : ℕ} (c : n%4=1) : UnitTwo (((n:ℚ)+1)/2) := by
  refine UnitTwo.of_shape (whole.nat (n/4)) ?_
  have h : n=4*(n/4)+1 := by omega
  have t : (n:ℚ)=4*((n/4:ℕ):ℚ)+1 := by exact_mod_cast h
  linarith

lemma odd_prime {n : ℕ} (a : n.Prime) (b : 5< n) : UnitTwo n := by
  have z := (Int.odd_coe_nat _).mpr (a.odd_of_ne_two (by omega))
  simpa using UnitTwo.int z

end
end SigmaHinge

/-! Prime pairs on consecutive cubic graphs have logarithmic length, independent of all rational heights. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
open SigmaRecurrencePure (Table horizon)
variable {a q : ℕ → ℕ} {N : ℕ}

def Graphs (k : ℕ) (F : ℕ → ℚ[X]) (q a : ℕ → ℕ) :=
  (∀ i≤ k, (F i).natDegree=3 ∧ (F i).eval (q i:ℚ)=a i) ∧
    ∀ i< k,∃ m w : ℚ,m≠0 ∧ m*(q i-w)=q (i+1) ∧
      ∀ x : ℚ,((F i).eval x+1)*D x=(F (i+1)).eval (m*(x-w))*(m*(x-w))^2+1

theorem Graphs.bound (g : Graphs k F q a) (v : ∀ i< k,a i%4=1)
    (b : ∀ i≤ k,a i<2^d ∧ q i<2^d)
    (p : ∀ i≤ k,(a i).Prime ∧ (q i).Prime ∧ 5< a i ∧ 5< q i) :
    k≤32*d+56 := by
  choose! M W e using g.2
  have o (i : ℕ) (h : i≤ k) := odd_prime (p i h).2.1 (p i h).2.2.2
  have w : Walk k F (fun i => (q i:ℚ)) M W := by
    intro i h
    refine move (o i h.le) (o (i+1) h) ?_ (e i h).1 (e i h).2.1 (g.1 i h.le).1
      (g.1 (i+1) h).1 (e i h).2.2
    rw [(g.1 i h.le).2]
    exact residue (v i h)
  refine w.bound (fun i h => (g.1 i h).2) b p ?_
  intro i h
  have l := (e i h).2.2 (q i)
  rw [(e i h).2.1,(g.1 i h.le).2,(g.1 (i+1) h).2,D] at l
  exact_mod_cast l.symm

end
end SigmaHinge

/-! Apply the bound to the cubic orientation in a quintic prime walk. -/

namespace SigmaHinge
noncomputable section
open Polynomial SigmaOar
open SigmaTern (D S Hc nz)
variable {F : ℕ → ℚ[X]} {X Y W A Q E G B C R U V : Row}
variable {k n i j d t ℓ m : ℕ}
open SigmaRecurrencePure (Table horizon)
variable {a q : ℕ → ℕ} {N : ℕ}
open SigmaTurning (Record Run Frame total Model start finish)
variable {Z : ℕ → Frame} {T : ℕ → ℕ}

lemma graphs (w : SigmaTurning.Walk Z T k)
    (y : ∀ i≤ k,Record (Z i) (T i) (q i) (a i))
    (c : ∀ i≤ k,(Z i).1=Polynomial.X ∧ (Z i).2.natDegree=3) :
    Graphs k (fun i => (Z i).2) q a := by
  have e (i : ℕ) (h : i≤ k) : (T i:ℚ)=q i := by
    have b := (y i h).1
    rw [(c i h).1,eval_X] at b
    exact b
  constructor
  · intro i h
    exact ⟨(c i h).2,by rw [←e i h];exact (y i h).2⟩
  intro i h
  obtain ⟨_,m,b,u,l,j⟩ := (w.step i h).line (w.model i h.le) (w.model (i+1) h)
  have t (x : ℚ) : m*(x-(-b/m))=m*x+b := by field_simp;ring
  refine ⟨m,-b/m,u,?_,?_⟩
  · rw [t,←e i h.le,←e (i+1) h];exact l
  intro x
  have z := j x
  rw [t]
  simp only [finish,start,(c i h.le).1,(c (i+1) h).1,eval_add,eval_sub,eval_mul,
    eval_pow,eval_X,eval_one] at z
  exact sub_eq_iff_eq_add.mp z

theorem logarithmic (l : 5≤ N) (w : SigmaTurning.Walk Z T k)
    (r : Run N k q a) (y : ∀ i≤ k,Record (Z i) (T i) (q i) (a i))
    (c : ∀ i≤ k,(Z i).1=Polynomial.X ∧ (Z i).2.natDegree=3)
    (v : ∀ i< k,a i%4=1) : k≤32*Nat.log 2 (N^3)+88 := by
  have e := Nat.lt_pow_succ_log_self (by decide : 1<2) (N^3)
  have z := (graphs w y c).bound (d:=Nat.log 2 (N^3)+1) v
    (fun i h => let b := SigmaOar.coords (by omega) (r.row i h)
                ⟨b.1.trans_lt e,b.2.trans_lt e⟩)
    (fun i h => let b := r.row i h
                ⟨b.primeA,b.primeQ,l.trans_lt b.lowA,l.trans_lt b.lowQ⟩)
  omega

end
end SigmaHinge

#print axioms SigmaHinge.shrink
#print axioms SigmaHinge.expand_back
#print axioms SigmaHinge.Walk.stretch
#print axioms SigmaHinge.Band.regular
#print axioms SigmaHinge.Clean.bound
#print axioms SigmaHinge.Graphs.bound
#print axioms SigmaHinge.logarithmic
