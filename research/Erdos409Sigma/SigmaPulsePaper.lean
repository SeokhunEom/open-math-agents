import SigmaBendPaper

/-! Allow the comparison scale to be shallower than the quadratic coefficient. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

def Faint (ρ x : ℚ) := Low (x/ρ)

lemma Faint.zero : Faint ρ 0 := by simp [Faint,Low,whole]

lemma Faint.mul (h : Faint ρ x) (u : whole y) : Faint ρ (x*y) := by
  rw [Faint,←div_mul_eq_mul_div]
  exact Low.mul h u

lemma Faint.left (h : Faint ρ x) (u : whole y) : Faint ρ (y*x) := by
  rw [mul_comm];exact h.mul u

lemma Faint.add (h : Faint ρ x) (g : Faint ρ y) : Faint ρ (x+y) := by
  rw [Faint,add_div];exact Low.add h g

lemma Faint.sub (h : Faint ρ x) (g : Faint ρ y) : Faint ρ (x-y) := by
  rw [Faint,sub_div];exact Low.sub h g

lemma Faint.neg (h : Faint ρ x) : Faint ρ (-x) := by
  rw [Faint,neg_div];exact Low.neg h

lemma Faint.cancel (h : Faint ρ (x*y)) (l : UnitTwo y) : Faint ρ x := by
  have e := h.mul (invert l.unit)
  rwa [mul_assoc,mul_inv_cancel₀ (nonzero l.unit),mul_one] at e

lemma Faint.reduce (h : Faint ρ x) (n : ρ≠0) (v : whole ρ) : Low x := by
  have t := Low.mul h v
  rwa [div_mul_cancel₀ _ n] at t

lemma Faint.half (h : whole (x/ρ)) (k : Low y) : Faint ρ (x*y) := by
  rw [Faint,←div_mul_eq_mul_div];exact k.left h

lemma Faint.inc (h : Faint ρ x) (k : Low y) : Faint (2*ρ) (x*y) := by
  rw [Faint,show x*y/(2*ρ)=x/ρ*(y/2) by ring]
  exact Low.mul h k

end
end SigmaPulse

/-! Work with congruences on integral rationals and track products by substitution. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

structure Near (ρ x y : ℚ) : Prop where
  src : whole x
  dst : whole y
  gap : Faint ρ (x-y)

lemma Near.same (h : whole x) : Near ρ x x := ⟨h,h,by rw [sub_self];exact .zero⟩

lemma Near.symm (h : Near ρ x y) : Near ρ y x :=
  ⟨h.dst,h.src,by rw [←neg_sub];exact h.gap.neg⟩

lemma Near.join (h : Near ρ x y) (g : Near ρ y z) : Near ρ x z :=
  ⟨h.src,g.dst,by rw [←sub_add_sub_cancel x y z];exact h.gap.add g.gap⟩

lemma Near.add (h : Near ρ x y) (g : Near ρ a b) : Near ρ (x+a) (y+b) := by
  refine ⟨h.src.add g.src,h.dst.add g.dst,?_⟩
  convert h.gap.add g.gap using 1
  ring

lemma Near.sub (h : Near ρ x y) (g : Near ρ a b) : Near ρ (x-a) (y-b) := by
  refine ⟨h.src.sub g.src,h.dst.sub g.dst,?_⟩
  convert h.gap.sub g.gap using 1
  ring

lemma Near.mul (h : Near ρ x y) (g : Near ρ a b) : Near ρ (x*a) (y*b) := by
  refine ⟨h.src.mul g.src,h.dst.mul g.dst,?_⟩
  convert (h.gap.mul g.src).add (g.gap.left h.dst) using 1
  ring

lemma Near.pow (h : Near ρ x y) (j : ℕ) : Near ρ (x^j) (y^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact .same whole.one
  | succ j ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma Near.neg (h : Near ρ x y) : Near ρ (-x) (-y) := by
  refine ⟨h.src.neg,h.dst.neg,?_⟩
  convert h.gap.neg using 1
  ring

lemma Near.to_zero (o : whole x) (e : Faint ρ x) : Near ρ x 0 :=
  ⟨o,whole.zero,by rwa [sub_zero]⟩

lemma Near.zero (h : Near ρ x 0) : Faint ρ x := by simpa using h.gap

lemma Near.to_const (o : whole x) (p : whole y) (u : UnitTwo z)
    (h : Near ρ (x*z) (y*z)) : Near ρ x y :=
  ⟨o,p,Faint.cancel (by rw [sub_mul];exact h.gap) u⟩

end
end SigmaPulse

/-! Evaluate integral polynomial expressions in their residue classes. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma Near.limit (h : Near ρ x y) (e : y=z) : Near ρ x z := e ▸ h

lemma Near.remove (d : Near ρ z w) (l : UnitTwo z)
    (h : Near ρ (x*z) (y*w)) (b : whole y) : Near ρ x y := by
  have a := h.src.mul (invert l.unit)
  rw [mul_assoc,mul_inv_cancel₀ (nonzero l.unit),mul_one] at a
  exact Near.to_const a b l (h.join ((Near.same b).mul d.symm))

lemma Near.inv (d : Near ρ x y) (u : UnitTwo x) (v : UnitTwo y) :
    Near ρ x⁻¹ y⁻¹ := by
  refine d.remove u ?_ (invert v.unit)
  rw [inv_mul_cancel₀ (nonzero u.unit),inv_mul_cancel₀ (nonzero v.unit)]
  exact Near.same whole.one

macro "in_class" : tactic => `(tactic|
  (apply Near.limit
   · with_reducible repeat' first
       | assumption
       | apply Near.add
       | apply Near.sub
       | apply Near.mul
       | apply Near.neg
       | apply Near.pow
       | exact Near.same whole.one
       | exact Near.same whole.zero
       | exact Near.same (whole.num _)
       | exact Near.same (by assumption)
   · ring))

lemma Near.cyclo (h : Near ρ x 0) : Near ρ (D x) 1 := by
  unfold D
  in_class

lemma Near.recip (h : Near ρ x 0) : Near ρ (S x) 1 := by
  simpa [S] using h.cyclo.inv (den h.src) one

lemma Near.tilt (h : Near ρ x 0) : Near ρ (Hc x) 1 := by
  rw [Hc,div_eq_mul_inv,←inv_pow]
  have z := h.cyclo.inv (den h.src) one
  rw [inv_one] at z
  in_class

end
end SigmaPulse

/-! An odd cube has a unique odd cube root at every dyadic precision. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma three : UnitTwo 3 := .of_shape whole.one (by ring)

lemma Near.cube (a : UnitTwo x) (b : UnitTwo y) (h : Near ρ (x^3) (y^3)) :
    Near ρ x y := by
  have t : Low (x+y) := by simpa using odd_sub a (odd_neg b)
  have u := (t.left (show whole x from a.unit.le)).plus (power b 2)
  refine ⟨a.unit.le,b.unit.le,Faint.cancel ?_ u⟩
  convert h.gap using 1
  ring

lemma Near.unit_product (h : whole (x/ρ)) (e : whole x) (a : UnitTwo y) : Near ρ (x*y) x := by
  have t := Faint.half h (odd_sub a one)
  refine ⟨e.mul a.unit.le,e,?_⟩
  convert t using 1
  ring

lemma Near.half (h : whole (x/ρ)) (e : whole x) : Near ρ (2*x) 0 := by
  refine Near.to_zero ((whole.num 2).mul e) ?_
  rw [Faint,mul_div_assoc];exact Low.twice h

lemma Faint.double (h : Faint ρ x) : Faint (2*ρ) (2*x) := by
  rwa [Faint,mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)]

lemma Faint.lower (h : Faint (2*ρ) x) : Faint ρ x := by
  have k := h.left (whole.num 2)
  rwa [Faint,mul_div_mul_left _ _ (by norm_num : (2:ℚ)≠0)] at k

end
end SigmaPulse

/-! The cyclotomic remainder forces the incoming map to reduce to a reflection. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma reflection (e : Residue m t f g) (l : UnitTwo m) (k : Low t)
    (a : Near ρ f (-m)) (b : Near ρ g (-t)) :
    Near ρ t 0 ∧ Near ρ m (-1) := by
  have u : whole m := l.unit.le
  have v := k.reg
  have p : Near ρ 0 (t*(3*m*(t-m))) := by
    rw [←e.lin,J₀,K₀]
    in_class
  have y : Near ρ t 0 := by
    have r : UnitTwo (t-m) := by rw [sub_eq_add_neg];exact k.plus (odd_neg l)
    exact Near.to_zero v (p.symm.zero.cancel (product (product three l) r))
  refine ⟨y,Near.cube l (odd_neg one) ?_⟩
  have z : Near ρ g 0 := b.join (by simpa using y.neg)
  clear b
  apply Near.symm
  rw [show (-1:ℚ)^3= -1 by norm_num,←e.base,J₀,K₀]
  in_class

end
end SigmaPulse

/-! A quadratic contact has even base value and an integral derivative. Record its first two errors exactly. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma small_s : Low (Q.eval w) := by
  obtain ⟨h,b,_,u,d,_⟩ := turn i j
  have l := entry i j
  have v := u.add (h.mul (power l 2).unit.le)
  rw [last,raw,sub_add_cancel] at v
  have g := ((even_root i j).sub d.low).mul
    ((h.reg.mul (j.reg.add d.low.reg)).add b.unit.le)
  convert g.add v using 1
  rw [SigmaTurning.expansion i.quad,SigmaTurning.expansion i.quad]
  unfold SigmaTurning.quadEval
  ring

omit i j in
lemma point (h : Compare w L b s n A B C H) (y : whole s) :
    w= -s*((s+1)*S s) ∧ b= -(D s)^2/(2*s+1) ∧
    b+1=s^2*(-(s^2+2*s+3)/(2*s+1)) ∧
    s-w*b= s^3*(-(s+2)/(2*s+1)) := by
  have u := nonzero ((Low.twice y).plus one).unit
  have k := SigmaTern.nz s
  have v : w= -s*((s+1)*S s) := by
    rw [S,show -s*((s+1)*(1/D s))= -s*(s+1)/D s by ring,eq_div_iff k]
    have e := h.contact
    unfold D at *
    linear_combination e
  have o : b= -(D s)^2/(2*s+1) := by
    rw [eq_div_iff u]
    linear_combination D s*h.slope-(2*s+1)*b*h.contact
  refine ⟨v,o,?_,?_⟩
  · rw [o]
    field_simp
    unfold D
    ring
  rw [o,v,S]
  have h₀ : -s*((s+1)*(1/D s))*(-D s^2/(2*s+1))=s*(s+1)*D s/(2*s+1) := by
    field_simp
  rw [h₀,←mul_div_assoc,eq_div_iff u,sub_mul,div_mul_cancel₀ _ u]
  unfold D
  ring

end
end SigmaPulse

/-! Knowing the square of the contact to the working precision is enough to control both lower coefficients. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma reflect_base (h : Near ρ (Q.coeff 2) 0) (v : Faint ρ (Q.eval w^2)) :
    Near ρ (Q.coeff 1) (-1) ∧ Near ρ (Q.coeff 0) 0 := by
  have s := (small_s i j).reg
  have l := (tan_unit i j).unit
  have t : whole (tangent₂ Q w) := l.le
  have k := j.reg
  have a := invert ((Low.twice s).plus one).unit
  obtain ⟨_,_,b,c⟩ := point j.terms s
  have e : Near ρ (tangent₂ Q w) (-1) := by
    refine ⟨t,whole.one.neg,?_⟩
    rw [sub_neg_eq_add,b,div_eq_mul_inv]
    exact v.mul (by over_two)
  have f : Near ρ (Q.eval w-w*tangent₂ Q w) 0 := by
    refine Near.to_zero (by over_two) ?_
    rw [c,pow_succ,div_eq_mul_inv]
    exact (v.mul s).mul (by over_two)
  constructor
  · rw [show Q.coeff 1=tangent₂ Q w-2*w*Q.coeff 2 by rw [tangent₂];ring]
    in_class
  rw [show Q.coeff 0=Q.eval w-w*tangent₂ Q w+w^2*Q.coeff 2 by
    rw [tangent₂,SigmaTurning.expansion j.quad];unfold SigmaTurning.quadEval;ring]
  in_class

lemma reflect_map (h : Near ρ (Q.coeff 2) 0) (v : Faint ρ (Q.eval w^2)) :
    Near ρ t 0 ∧ Near ρ m (-1) := by
  obtain ⟨b,c⟩ := reflect_base i j h v
  have l := entry i j
  have u := (turn i j).2.2.2.2.1.low
  have g : whole m := l.unit.le
  have e := u.reg
  apply reflection i.res l u
  · rw [first,raw]
    in_class
  rw [last,raw,SigmaTurning.expansion j.quad]
  unfold SigmaTurning.quadEval
  in_class

end
end SigmaPulse

/-! At the entry to a reversal the previous cubic reduces to the negative identity. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

structure Regular (ρ : ℚ) (P : ℚ[X]) : Prop where
  const : Near ρ (P.coeff 0) 0
  lin : Near ρ (P.coeff 1) (-1)

lemma outside (h : Near ρ u 0) (c : Quiet P u) :
    Near ρ (P.coeff 3) 0 ∧ Near ρ (P.coeff 2) 0 := by
  have n := c.nz
  have l : whole (head P u) := c.lead.unit.le
  have m := c.middle.reg
  constructor
  · rw [show P.coeff 3=head P u*u^2 from (div_mul_cancel₀ _ (pow_ne_zero 2 n)).symm]
    in_class
  rw [show P.coeff 2=P.coeff 2/u*u from (div_mul_cancel₀ _ n).symm]
  in_class

lemma const_in (h : Input P Q q a r m t) : P.coeff 0=t*Q.eval t^2 := by
  have g := h.map 0
  rw [expand h.cubic] at g
  simp [D,cub] at g
  exact g.symm

include i j

lemma start (h : Near ρ (Q.coeff 2) 0) (v : Faint ρ (Q.eval w^2)) : Regular ρ P := by
  obtain ⟨b,c⟩ := reflect_base i j h v
  obtain ⟨f,g⟩ := reflect_map i j h v
  obtain ⟨l,k⟩ := outside h (before i j)
  have e : Near ρ (Q.eval t) 0 := by
    rw [SigmaTurning.expansion j.quad]
    unfold SigmaTurning.quadEval
    in_class
  constructor
  · rw [const_in i]
    in_class
  rw [show P.coeff 1=(P.coeff 3+P.coeff 2+P.coeff 1)-P.coeff 3-P.coeff 2 by ring,
    i.third_term,first,last,raw]
  in_class

end
end SigmaPulse

/-! The two constant coefficient equations recover the preceding contact up to a unit. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma base_error (w : ℚ) :
    S w+(2*w+1)*(-Hc w)= w*(-(3*(w+1)*S w^2)) := by
  rw [S,Hc]
  have y := SigmaTern.nz w
  field_simp
  unfold D
  ring

lemma exit_error (h : Compare w L b s n A B C H) :
    (H*n^2-(w+1)*(2*s+1)*L)*(2*s+1)=s*(3*(s+1)*b) := by
  rw [←h.base]
  have t := h.slope
  unfold D at t
  linear_combination b*t

lemma exit_small (h : Compare w L b s n A B C H) (r : Near ρ H 0) (e : Near ρ L 0)
    (k : whole w) (l : whole n) (g : UnitTwo b) (t : Low s) : Near ρ s 0 := by
  have u := t.reg
  have a : Near ρ ((H*n^2-(w+1)*(2*s+1)*L)*(2*s+1)) 0 := by in_class
  rw [exit_error h] at a
  exact Near.to_zero u (a.zero.cancel (product (product three (t.plus one)) g))

end
end SigmaPulse

/-! Integral unit slopes let the two lower coefficients propagate backwards through a cubic step. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma previous (e : Move P Q q r m w) (h : Near ρ u 0) (c : Quiet P u)
    (l : UnitTwo m) (v : Regular ρ Q) :
    Near ρ w 0 ∧ Near ρ m 1 ∧ Regular ρ P := by
  have y := e.even_root l
  have p := y.reg
  have a : whole m := l.unit.le
  obtain ⟨f,g⟩ := outside h c
  have d : Near ρ (middle P w) 0 := by rw [middle];in_class
  have z := v.const
  have t := v.lin
  have s : Near ρ w 0 := by
    have b : Near ρ (Q.coeff 0*m^2-D w*middle P w) 0 := by
      have o : whole (D w) := (den p).unit.le
      in_class
    rw [←e.base,add_sub_cancel_right,base_error] at b
    exact Near.to_zero p (b.zero.cancel (odd_neg (product (product three (y.plus one))
      (power (S_unit p) 2))))
  have b := s.tilt
  have o := s.cyclo
  have k : Near ρ m 1 := by
    have y : Near ρ (Q.coeff 1*m^3) (-1) := by rw [←e.lin];in_class
    apply Near.cube l one
    have i : Near ρ (-(m^3)) (-1) := by
      have j : Near ρ (Q.coeff 1*m^3) (-(m^3)) := by
        simpa using t.mul (Near.same (a.pow 3))
      exact j.symm.join y
    simpa using i.neg
  refine ⟨s,k,?_,?_⟩
  · have i := s.recip
    rw [show P.coeff 0=S w-1-P.coeff 3*w^3-P.coeff 2*w^2-P.coeff 1*w by
      have o := e.contact
      rw [expand e.lp] at o
      unfold cub at o
      linarith]
    have g₀ : whole (P.coeff 1) := by
      rw [show P.coeff 1= -Hc w-3*w^2*P.coeff 3-2*w*P.coeff 2 by
        have o := e.slope
        rw [tangent] at o
        linarith]
      have l₀ := b.src
      have e₀ := f.src
      have t₀ := g.src
      over_two
    in_class
  rw [show P.coeff 1= -Hc w-3*w^2*P.coeff 3-2*w*P.coeff 2 by
    have o := e.slope
    rw [tangent] at o
    linarith]
  in_class

end
end SigmaPulse

/-! Lift both contacts on the left of a regular passage. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

lemma rewind (z : Passage k P q R p) (c : Quiet P u) (a : Quiet R v) (b : whole p)
    (h : Near ρ u 0) (e : Regular ρ R) : Regular ρ P := by
  induction z with
  | done => exact e
  | @step k P Q R q r p m w g j ih =>
    have l := Passage.unit g j a b c.stable
    exact (previous g h c l (ih (c.carry g l) a b e)).2.2

include i j

lemma restore (h : Near ρ (Q.coeff 2) 0) (e : Regular ρ R) :
    Near ρ (Q.eval w) 0 ∧ Near ρ w 0 ∧ Near ρ (tangent₂ Q w) (-1) ∧ Near ρ n (-1) := by
  have b := tan_unit i j
  have l := exit i j
  have y : whole n := l.unit.le
  have v := exit_small j.terms e.const h j.reg y b (small_s i j)
  have d : Near ρ w 0 := by
    rw [show w=S (Q.eval w)-1 by rw [←j.value,add_sub_cancel_right]]
    have o := v.recip
    in_class
  have t : Near ρ (tangent₂ Q w) (-1) := by
    rw [(point j.terms v.src).2.1,div_eq_mul_inv]
    have o := v.cyclo
    have r : Near ρ (2*Q.eval w+1) 1 := by in_class
    have z := r.inv ((Low.twice v.src).plus one) one
    rw [inv_one] at z
    in_class
  refine ⟨v,d,t,Near.cube l (odd_neg one) ?_⟩
  have g := e.lin
  have f : Near ρ (R.coeff 1*n^3) 1 := by rw [←j.terms.lin];in_class
  have k : Near ρ (-(n^3)) 1 := by
    have l₀ : Near ρ (R.coeff 1*n^3) (-(n^3)) := by simpa using g.mul (Near.same (y.pow 3))
    exact l₀.symm.join f
  simpa [show (-1:ℚ)^3= -1 by norm_num] using k.neg

end
end SigmaPulse

/-! At one bit below a multiple of four, all odd multiples have the same residue. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

structure Scale (ρ u : ℚ) : Prop where
  eight : Eight u
  reach : whole (u/4/ρ)

lemma full (e : Eight u) : Scale (u/4) u := by
  refine ⟨e,?_⟩
  by_cases t : u/4=0
  · rw [t,zero_div];exact whole.zero
  rw [div_self t];exact whole.one

lemma Scale.transfer (s : Scale ρ u) (l : UnitTwo (v/u)) (n : u≠0) (e : Eight v) :
    Scale ρ v := by
  refine ⟨e,?_⟩
  convert s.reach.mul (show whole (v/u) from l.unit.le) using 1
  field_simp

lemma Scale.quarter (s : Scale ρ u) : whole (u/4) := s.eight.four

lemma Scale.half (s : Scale ρ u) : Near ρ (u/2) 0 := by
  convert Near.half s.reach s.quarter using 1
  ring

lemma Scale.all (s : Scale ρ u) : Near ρ u 0 := by
  convert s.half.add s.half using 1 <;> ring

lemma Scale.keep (s : Scale ρ u) (l : UnitTwo x) : Near ρ (u/4*x) (u/4) :=
  Near.unit_product s.reach s.quarter l

lemma Scale.lower (s : Scale (2*ρ) u) : Scale ρ u := by
  refine ⟨s.eight,?_⟩
  convert (whole.num 2).mul s.reach using 1
  ring

lemma unit_rev (h : UnitTwo (u/v)) : UnitTwo (v/u) := by
  simpa using recip h

end
end SigmaPulse

/-! Read the center variable and the completed square at entry. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

def mark (P : ℚ[X]) (u : ℚ) := P.coeff 2/(2*u)

lemma read_mark (h : Input P Q q a r m t) :
    mark P (Q.coeff 2)=m^4*(Q.coeff 1+(5*t-m)*(Q.coeff 2/2)) := by
  have n := SigmaTurning.nz h.quad
  rw [mark,h.top.2,first,raw]
  field_simp
  ring

lemma read_delta (h : Input P Q q a r m t) (l : UnitTwo m) :
    delta P (Q.coeff 2)=m^3*(2*Q.coeff 0+(3*t-m)*Q.coeff 1+
      (15*t^2-10*t*m-m^2)*(Q.coeff 2/4)) := by
  have n := SigmaTurning.nz h.quad
  have g : P.coeff 1=
      m*((raw Q m+first Q m t)^2+2*raw Q m*(raw Q m+last Q m t))+
      2*t*raw Q m*(raw Q m+first Q m t)-P.coeff 3-P.coeff 2 := by
    linarith only [h.third_term]
  rw [h.disc (nonzero l.unit),g,h.top.1,h.top.2,first,last,raw,
    SigmaTurning.expansion h.quad]
  unfold SigmaTurning.quadEval
  field_simp
  ring

end
end SigmaPulse

/-! The normalized error plus the middle coefficient at entry equals a quarter of the scale modulo its double. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma terminal (h : Scale ρ (Q.coeff 2)) (v : Faint ρ (Q.eval w^2)) :
    Near ρ (delta P (Q.coeff 2)+mark P (Q.coeff 2)) (Q.coeff 2/4) := by
  obtain ⟨b,c⟩ := reflect_base i j h.all v
  obtain ⟨f,g⟩ := reflect_map i j h.all v
  have l := h.quarter
  have m₀ := h.half
  rw [read_delta i (entry i j),read_mark i]
  in_class

omit i j in
lemma rebase (s : Scale ρ u) (h : Near ρ (delta P v+mark P v) (v/4))
    (t : UnitTwo (u/v)) (n : u≠0) (b : v≠0) :
    Near ρ (delta P u+mark P u) (u/4) := by
  have e : Near ρ (v/u) (v/u) := Near.same (unit_rev t).unit.le
  have g : Near ρ (v/4*(v/u)) (u/4) := by
    convert s.keep (power (unit_rev t) 2) using 1
    field_simp
  convert (h.mul e).join g using 1
  unfold delta mark
  field_simp

end
end SigmaPulse

/-! Compute the two initial residues on departure. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)

include i j

lemma initial (h : Scale ρ (Q.coeff 2)) (e : Regular ρ R) :
    Near ρ (mark R (Q.coeff 2)) (-1) ∧ Near ρ (delta R (Q.coeff 2)) (Q.coeff 2/4) := by
  obtain ⟨y,d,t,f⟩ := restore i j h.all e
  have l := exit i j
  have u := SigmaTurning.nz i.quad
  have g := h.half
  have v := h.quarter
  constructor
  · refine (f.pow 4).remove (power l 4) ?_ whole.one.neg
    rw [mark,div_mul_eq_mul_div,←j.terms.quad]
    rw [show (2*Q.coeff 2*tangent₂ Q w+(w+1)*Q.coeff 2^2)/(2*Q.coeff 2)=
      tangent₂ Q w+(w+1)*(Q.coeff 2/2) by field_simp]
    in_class
  refine (f.pow 3).remove (power l 3) ?_ v
  rw [delta,j.terms.source j.ne u]
  in_class

end
end SigmaPulse

/-! One cubic step preserves the middle residue and adds the same correction to the error. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma advance (h : Scale ρ u) (c : Quiet P u) (g : Move P Q q r m w)
    (l : UnitTwo m) (y : Near ρ w 0) (f : Near ρ m 1)
    (z : Near ρ (mark P u) (-1)) (a : Near ρ (delta P u) x) :
    Near ρ (mark Q u) (-1) ∧ Near ρ (delta Q u) (x-1+u/4) := by
  have n := c.nz
  have v := h.quarter
  have t : Near ρ (P.coeff 3/(4*u)) (u/4) := by
    convert h.keep c.lead using 1
    unfold head
    field_simp
  have b : Near ρ (P.coeff 3/(2*u)) 0 := by
    have d := h.half.mul (Near.same (ρ:=ρ) (x:=head P u) c.lead.unit.le)
    convert d using 1
    · unfold head
      field_simp
    ring
  constructor
  · refine (f.pow 4).remove (power l 4) ?_ whole.one.neg
    rw [show mark Q u*m^4=mark P u+(5*w+1)*(P.coeff 3/(2*u)) by
      rw [mark,mark,div_mul_eq_mul_div,←g.quad,middle];ring]
    in_class
  refine (f.pow 3).remove (power l 3) ?_ ((a.dst.sub whole.one).add v)
  rw [←sub_add_cancel (delta Q u*m^3) (delta P u),delta_step g,←mark]
  refine Near.join (y:=x-1+u/4*3) ?_ ?_
  · in_class
  simpa using (Near.same (a.dst.sub whole.one)).add (h.keep three)

end
end SigmaPulse

/-! Sum the normalized error and compare it to the terminal residue. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma total (z : Passage k P q R p) (c : Quiet P u) (a : Quiet R v) (b : whole p)
    (h : Scale ρ u) (e : Regular ρ R)
    (d : Near ρ (mark P u) (-1)) (g : Near ρ (delta P u) x) :
    Near ρ (mark R u) (-1) ∧ Near ρ (delta R u) (x+k*(u/4-1)) := by
  induction z generalizing x with
  | done => simpa using And.intro d g
  | @step k P Q R q r p m w j t ih =>
    have l := Passage.unit j t a b c.stable
    have o := c.carry j l
    obtain ⟨y,f,_⟩ := previous j h.all c l (rewind t o a b h.all e)
    obtain ⟨s,z⟩ := advance h c j l y f d g
    obtain ⟨k₀,t₀⟩ := ih o a b e s z
    refine ⟨k₀,t₀.limit ?_⟩
    push_cast
    ring

lemma take_gap (h : Scale ρ u) (o : Odd k)
    (g : Near ρ (mark P u) (-1)) (z : Near ρ (delta P u) (u/4+k*(u/4-1)))
    (d : Near ρ (delta P u+mark P u) (u/4)) :
    Near ρ ((k:ℚ)+1) (u/4) := by
  have b := ((z.add g).symm.join d).gap
  have l : UnitTwo (k:ℚ) := by
    obtain ⟨r,rfl⟩ := o
    apply UnitTwo.of_shape (whole.nat r)
    push_cast
    ring
  refine ⟨(whole.nat k).add whole.one,h.quarter,?_⟩
  convert (h.keep l).gap.sub b using 1
  ring

end
end SigmaPulse

/-! One congruence controls the gap and improves the contact information to the left. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j z i' j'

theorem spacing (h : Scale ρ (Q.coeff 2)) (v : Faint ρ (Q'.eval w'^2)) :
    Near ρ (Q.eval w) 0 ∧ Near ρ ((k:ℚ)+1) (Q.coeff 2/4) := by
  obtain ⟨_,e,l⟩ := repeated i j z i' j'
  have n := SigmaTurning.nz i.quad
  have b := SigmaTurning.nz i'.quad
  have d := h.transfer (unit_rev l) n e
  have c := after i j
  have a := before i' j'
  have t := start i' j' d.all v
  have f := rewind z c a i'.old.unit.le h.all t
  refine ⟨(restore i j h.all f).1,?_⟩
  obtain ⟨g,y⟩ := initial i j h f
  obtain ⟨g₁,y₁⟩ := total z c a i'.old.unit.le h t g y
  exact take_gap h (odd_steps i j z i' j') g₁ y₁ (rebase h (terminal i' j' d v) l n b)

theorem exact_spacing (v : Faint (Q.coeff 2/4) (Q'.eval w'^2)) :
    UnitTwo (4*((k:ℚ)+1)/Q.coeff 2) := by
  have u := SigmaTurning.nz i.quad
  have e := (spacing i j z i' j' (full (repeated i j z i' j').1) v).2.gap
  have f := Low.plus e one
  convert f using 1
  field_simp
  ring

end
end SigmaPulse

/-! A contact bound is valid up to a specified depth or until the common scale is reached. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

def Depth (l : ℕ) (u x : ℚ) :=
  ∀ ρ : ℚ, ρ≠0 → Scale ρ u → whole (2^l/ρ) → Faint ρ x

lemma first_depth (h : Low x) (u : ℚ) : Depth 0 u x := by
  intro ρ _ _ d
  rw [pow_zero,one_div] at d
  rw [Faint,div_eq_mul_inv]
  exact h.mul d

lemma compare_div (x y : ℚ) : whole (x/y) ∨ whole (y/x) := by
  rcases cases2 (x/y) with e|e|e
  · exact .inl e.reg
  · exact .inl e.unit.le
  exact .inr (by simpa using e.2.reg)

lemma change (a : Faint ρ x) (n : ρ≠0) (b : whole (ρ/σ)) : Faint σ x := by
  rw [Faint,show x/σ=x/ρ*(ρ/σ) by rw [←mul_div_assoc,div_mul_cancel₀ _ n]]
  exact Low.mul a b

lemma cut (s : Scale ρ u) (n : ρ≠0) (t : whole (ρ/σ)) : Scale σ u := by
  refine ⟨s.eight,?_⟩
  have e := s.reach.mul t
  rwa [←mul_div_assoc,div_mul_cancel₀ _ n] at e

lemma square (d : Depth l u x) (g : Low x) : Depth (l+l+1) u (x^2) := by
  intro ρ n s p
  have z : (2:ℚ)^l≠0 := by positivity
  rcases compare_div (2^l) ρ with e|e
  · have t := d ρ n s e
    rw [sq];exact t.mul g.reg
  have t := d _ z (cut s n e) (by rw [div_self z];exact whole.one)
  refine change (ρ:=2^(l+l+1)) ?_ (by positivity) p
  rw [Faint,pow_succ (2:ℚ) (l+l),pow_add (2:ℚ) l l,show x^2/(2^l*2^l*2)=x/2^l*(x/2^l/2) by ring]
  exact Low.mul t t

end
end SigmaPulse

/-! Each additional reversal doubles the guaranteed precision until it reaches the common scale. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

inductive Tail : ℕ → ℚ → ℚ → Prop
  | done {x u : ℚ} (v : Low x) : Tail 0 u x
  | more {P Q R P' Q' R' : ℚ[X]} {q a r m t p n w q' a' r' m' t' p' n' w' : ℚ}
      {k l : ℕ} (i : Input P Q q a r m t) (j : Output Q R a p n w)
      (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
      (j' : Output Q' R' a' p' n' w') (h : Tail l (Q'.coeff 2) (Q'.eval w')) :
      Tail (l+1) (Q.coeff 2) (Q.eval w)

def bits (d : ℕ) := 2^d-1

lemma more_bits (l : ℕ) : bits (l+1)=bits l+bits l+1 := by
  have h : 0<2^l := by positivity
  unfold bits
  rw [pow_succ]
  omega

lemma Tail.depth (t : Tail l u x) : Low x ∧ Depth (bits l) u x := by
  induction t with
  | done v => exact ⟨v,first_depth v _⟩
  | more i j z i' j' _ ih =>
    refine ⟨small_s i j,?_⟩
    intro ρ n s d
    rw [more_bits] at d
    obtain ⟨_,g,e⟩ := repeated i j z i' j'
    have h := s.transfer (unit_rev e) (SigmaTurning.nz i.quad) g
    have v := square ih.2 ih.1 ρ n h d
    exact (spacing i j z i' j' s v).1.zero

end
end SigmaPulse

/-! Convert forced precision into ordinary divisibility of the number of cubic charts. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma divides (c : Faint (2^l) (k:ℚ)) : 2^(l+1) ∣ k := by
  have e : whole ((k:ℚ)/2^(l+1)) := by
    rw [pow_succ,show (k:ℚ)/(2^l*2)=k/2^l/2 by ring]
    exact c
  obtain ⟨z,h⟩ := integral e (d:=l+1) ⟨k,by
    push_cast
    field_simp⟩
  rw [eq_div_iff (by positivity)] at h
  have y : (2:ℤ)^(l+1) ∣ (k:ℤ) := ⟨z,by rw [mul_comm];exact_mod_cast h.symm⟩
  exact_mod_cast y

lemma full_or_low (x : ℚ) (l : ℕ) : whole (2^l/x) ∨ Faint (2^l) x := by
  rcases cases2 (x/2^l) with e|e|e
  · exact .inr e
  · exact .inl (by simpa using (invert e.unit))
  exact .inl (by simpa using e.2.reg)

end
end SigmaPulse

/-! A gap has the prescribed valuation or is divisible by a doubly exponential power of two. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j z i' j'

theorem forced {l : ℕ} (t : Tail l (Q'.coeff 2) (Q'.eval w')) :
    UnitTwo (4*((k:ℚ)+1)/Q.coeff 2) ∨ 2^(2^(l+1)) ∣ k+1 := by
  obtain ⟨a,b,c⟩ := repeated i j z i' j'
  have h := t.depth
  have y := square h.2 h.1
  rw [←more_bits] at y
  have s := SigmaTurning.nz i.quad
  rcases full_or_low (Q.coeff 2/4) (bits (l+1)) with e|e
  · refine .inl (exact_spacing i j z i' j' ?_)
    exact y _ (div_ne_zero s (by norm_num)) ((full a).transfer (unit_rev c) s b) e
  have u : Scale (2^bits (l+1)) (Q.coeff 2) := ⟨a,Low.reg e⟩
  have d := y _ (by positivity) (u.transfer (unit_rev c) s b)
    (by rw [div_self (by positivity)];exact whole.one)
  have f := (spacing i j z i' j' u d).2.gap.add e
  rw [sub_add_cancel] at f
  have g := divides (k:=k+1) (l:=bits (l+1)) (by simpa using f)
  rw [bits,Nat.sub_add_cancel (show 1≤2^(l+1) from (by positivity : 0<(2:ℕ)^(l+1)))] at g
  exact .inr g

end
end SigmaPulse

/-! Connect successor pairs of internal quadratic base charts with local passages. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

structure Pair (F : ℕ → Frame) (k i j : ℕ) : Prop where
  left : 0< i
  lt : i< j
  right : j< k
  b : Back (F i)
  c : Back (F j)
  between : ∀ l,i< l → l< j → ¬Back (F l)

inductive Later (F : ℕ → Frame) (k : ℕ) : ℕ → ℕ → Prop
  | stop (i : ℕ) : Later F k i 0
  | next {i j l : ℕ} (b : Pair F k i j) (t : Later F k j l) : Later F k i (l+1)

include p

lemma entering (l : 0< i) (h : i< k) (a₀ : Back (F i)) :
    ∃ m t,Input (F (i-1)).2 (F i).1 (q (i-1)) (a i) (q i) m t := by
  cases i with
  | zero => omega
  | succ i => exact p.input h (p.previous h.le a₀) a₀

lemma distance (h : Pair F k i j) : 3≤ j-i :=
  (p.gap h.left h.lt h.right h.b h.c h.between).1

lemma between (h : Pair F k i j) :
    Passage (j-i-2) (F (i+1)).2 (q (i+1)) (F (j-1)).2 (q (j-1)) := by
  have z := distance p h
  have e : i+1+(j-i-2)=j-1 := by omega
  have r := h.right
  have v := p.segment (i:=i+1) (l:=j-i-2) (by omega)
    (fun l a b => (either p (i:=l) (by omega)).resolve_right (h.between l (by omega) (by omega)))
  rwa [e] at v

end
end SigmaPulse

/-! Transfer the spacing alternatives to indices in the prime walk. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

include p

lemma extract {m t n w : ℚ} (b : Later F k i d)
    (x : Input (F (i-1)).2 (F i).1 (q (i-1)) (a i) (q i) m t)
    (y : Output (F i).1 (F (i+1)).2 (a i) (q (i+1)) n w) :
    Tail d ((F i).1.coeff 2) ((F i).1.eval w) := by
  induction b generalizing m t n w with
  | stop => exact .done (small_s x y)
  | @next i j l h _ ih =>
    obtain ⟨m',t',g⟩ := entering p (h.left.trans h.lt) h.right h.c
    obtain ⟨n',w',e⟩ := p.output h.right h.c
    exact .more x y (between p h) g e (ih g e)

theorem gap (h : Pair F k i j) (t : Later F k j d) :
    UnitTwo (4*((j-i-1:ℕ):ℚ)/(F i).1.coeff 2) ∨ 2^(2^(d+1)) ∣ j-i-1 := by
  obtain ⟨_,_,x⟩ := entering p h.left (h.lt.trans h.right) h.b
  obtain ⟨_,_,y⟩ := p.output (h.lt.trans h.right) h.b
  obtain ⟨_,_,g⟩ := entering p (h.left.trans h.lt) h.right h.c
  obtain ⟨_,_,e⟩ := p.output h.right h.c
  have z := forced x y (between p h) g e (extract p t g e)
  have u := distance p h
  rw [show j-i-1=j-i-2+1 by omega,Nat.cast_add,Nat.cast_one]
  exact z

end
end SigmaPulse

/-! The cubic logarithmic bound controls the size of the exceptional gaps. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

def width (N : ℕ) := 32*Nat.log 2 (N^3)+89

include p

theorem size (h : Pair F k i j) : j-i-1≤ width N := by
  have s := h.right
  have t := p.lower
  have b := distance p h
  have e : i+1+(j-i-2)≤ k := by omega
  have v := SigmaHinge.logarithmic (by omega : 5≤ N) (p.walk.part e) (p.run.part e)
    (fun l _ => p.observe (i+1+l) (by omega))
    (fun l _ => (either p (i:=i+1+l) (by omega)).resolve_right
      (h.between (i+1+l) (by omega) (by omega)))
    (fun l _ => p.mod4 (i+1+l) (by omega))
  unfold width
  omega

theorem lock (h : Pair F k i j) (t : Later F k j d) (g : width N<2^(2^(d+1))) :
    UnitTwo (4*((j-i-1:ℕ):ℚ)/(F i).1.coeff 2) := by
  have z := distance p h
  exact (gap p h t).resolve_right fun e =>
    (not_le.mpr ((size p h).trans_lt g)) (Nat.le_of_dvd (by omega) e)

end
end SigmaPulse

/-! The leading coefficients have one common valuation throughout the interior list. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

lemma chain_ratio {x y z : ℚ} (s : UnitTwo (x/y)) (t : UnitTwo (y/z)) :
    UnitTwo (x/z) := by
  have v := (div_ne_zero_iff.mp (nonzero s.unit)).2
  convert product s t using 1
  field_simp

lemma first_pair (b : 0< i) (e : i< j) (h : j< k) (u : Back (F i)) (v : Back (F j)) :
    ∃ m, m≤ j ∧ Pair F k i m := by
  classical
  have l : ∃ t,i< t ∧ Back (F t) := ⟨j,e,v⟩
  have w := Nat.find_spec l
  have t := Nat.find_min' l (m:=j) ⟨e,v⟩
  exact ⟨_,t,b,w.1,t.trans_lt h,u,w.2,fun r x y z => Nat.find_min l y ⟨x,z⟩⟩

include p

lemma side (b : 0< i) (e : i≤ j) (h : j< k) (u : Back (F i)) (v : Back (F j)) :
    UnitTwo ((F i).1.coeff 2/(F j).1.coeff 2) := by
  generalize w : j-i=d
  induction d using Nat.strong_induction_on generalizing i with
  | h d ih =>
    rcases e.eq_or_lt with rfl|e
    · rw [div_self (SigmaTurning.nz u.2)]
      exact one
    obtain ⟨r,l,t⟩ := first_pair b e h u v
    have g := t.lt
    have z := (p.gap b t.lt t.right u t.c t.between).2.2.2.2
    exact chain_ratio z (ih (j-r) (by omega) (i:=r) (by omega) l t.c rfl)

theorem same (b : 0< i) (e : i< k) (h : 0< j) (f : j< k) (u : Back (F i)) (v : Back (F j)) :
    UnitTwo ((F i).1.coeff 2/(F j).1.coeff 2) := by
  rcases le_total i j with t|t
  · exact side p b t f u v
  exact unit_rev (side p h t e v u)

end
end SigmaPulse

/-! In the exceptional case both the gap and the quarter scale vanish to the same cutoff. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable (i : Input P Q q a r m t) (j : Output Q R a p n w)
variable {P' Q' R' : ℚ[X]} {q' a' r' m' t' p' n' w' : ℚ} {k : ℕ}
variable (z : Passage k R p P' q') (i' : Input P' Q' q' a' r' m' t')
variable (j' : Output Q' R' a' p' n' w')
variable {ρ σ κ : ℚ}

include i j z i' j'

theorem both {l : ℕ} (t : Tail l (Q'.coeff 2) (Q'.eval w')) :
    UnitTwo (4*((k:ℚ)+1)/Q.coeff 2) ∨
      2^(2^(l+1)) ∣ k+1 ∧ whole (Q.coeff 2/4/2^(2^(l+1))) := by
  obtain ⟨a,b,c⟩ := repeated i j z i' j'
  have h := t.depth
  have y := square h.2 h.1
  rw [←more_bits] at y
  have s := SigmaTurning.nz i.quad
  rcases full_or_low (Q.coeff 2/4) (bits (l+1)) with e|e
  · refine .inl (exact_spacing i j z i' j' ?_)
    exact y _ (div_ne_zero s (by norm_num)) ((full a).transfer (unit_rev c) s b) e
  have u : Scale (2^bits (l+1)) (Q.coeff 2) := ⟨a,Low.reg e⟩
  have d := y _ (by positivity) (u.transfer (unit_rev c) s b)
    (by rw [div_self (by positivity)];exact whole.one)
  have f := (spacing i j z i' j' u d).2.gap.add e
  rw [sub_add_cancel] at f
  have g := divides (k:=k+1) (l:=bits (l+1)) (by simpa using f)
  rw [bits,Nat.sub_add_cancel (show 1≤2^(l+1) from (by positivity : 0<(2:ℕ)^(l+1)))] at g
  refine .inr ⟨g,?_⟩
  have r : whole (Q.coeff 2/4/2^(bits (l+1)+1)) := by
    rw [pow_succ,show Q.coeff 2/4/(2^bits (l+1)*2)=Q.coeff 2/4/2^bits (l+1)/2 by ring]
    exact e
  rwa [bits,Nat.sub_add_cancel (show 1≤2^(l+1) from (by positivity : 0<(2:ℕ)^(l+1)))] at r

end
end SigmaPulse

/-! Compare divisibility by ordinary powers of two under unit multiplication and truncation. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
variable {P Q R : ℚ[X]}
variable {x y z a b q r p s t u v w m n f g d A B C L V U T H : ℚ}
variable {ρ σ κ : ℚ} {k l : ℕ}

lemma criterion : 2^l ∣ k ↔ whole ((k:ℚ)/2^l) := by
  constructor
  · rintro ⟨m,e⟩
    rw [e,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (by positivity)]
    exact whole.nat m
  intro h
  obtain ⟨z,a⟩ := integral h (d:=l) ⟨k,by push_cast;field_simp⟩
  rw [eq_div_iff (by positivity)] at a
  have y : (2:ℤ)^l ∣ (k:ℤ) := ⟨z,by rw [mul_comm];exact_mod_cast a.symm⟩
  exact_mod_cast y

lemma identical (h : UnitTwo (x/y)) (z : ℚ) : whole (x/z) ↔ whole (y/z) := by
  have n := div_ne_zero_iff.mp (nonzero h.unit)
  constructor
  · intro e
    convert e.mul (show whole (y/x) from (unit_rev h).unit.le) using 1
    have s := n.1
    field_simp
  intro e
  convert e.mul (show whole (x/y) from h.unit.le) using 1
  have s := n.2
  field_simp

lemma shallow (h : whole (x/2^l)) (v : k≤ l) : whole (x/2^k) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [pow_add] at h
  have g := h.mul ((whole.num 2).pow d)
  rwa [show x/(2^k*2^d)*2^d=x/2^k by field_simp] at g

end
end SigmaPulse

/-! Any two sufficiently interior gaps satisfy exactly the same divisibility tests up to the stated depth. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

include p

lemma residue (h : Pair F k i j) (t : Later F k j d) (e : r≤2^(d+1)) :
    2^r ∣ j-i-1 ↔ whole ((F i).1.coeff 2/4/2^r) := by
  obtain ⟨_,_,x⟩ := entering p h.left (h.lt.trans h.right) h.b
  obtain ⟨_,_,y⟩ := p.output (h.lt.trans h.right) h.b
  obtain ⟨_,_,g⟩ := entering p (h.left.trans h.lt) h.right h.c
  obtain ⟨_,_,f⟩ := p.output h.right h.c
  have z := both x y (between p h) g f (extract p t g f)
  have u := distance p h
  rw [show j-i-1=j-i-2+1 by omega,criterion]
  rcases z with z|⟨z,c⟩
  · apply identical
    convert z using 1
    push_cast
    ring
  exact iff_of_true (shallow (criterion.mp z) e) (shallow c e)

theorem common (h : Pair F k i j) (s : Pair F k l m) (t : Later F k j d)
    (v : Later F k m d) (e : r≤2^(d+1)) :
    2^r ∣ j-i-1 ↔ 2^r ∣ m-l-1 := by
  rw [residue p h t e,residue p s v e]
  apply identical
  convert same p h.left (h.lt.trans h.right) s.left (s.lt.trans s.right) h.b s.b using 1
  ring

end
end SigmaPulse

/-! Uniform divisibility at every depth once the doubly exponential threshold exceeds the cubic length bound. -/

namespace SigmaPulse
noncomputable section
open Polynomial SigmaOar SigmaHinge SigmaBend
open SigmaTern (D S Hc nz)
open SigmaTurning (Frame Cubic Back Run Record start finish)
variable {F : ℕ → Frame} {T q a : ℕ → ℕ} {N k i l j r : ℕ}
variable (p : Path N k F T q a)
variable {d m : ℕ}

include p

theorem uniform (h : Pair F k i j) (s : Pair F k l m) (t : Later F k j d)
    (v : Later F k m d) (b : width N<2^(2^(d+1))) (r : ℕ) :
    2^r ∣ j-i-1 ↔ 2^r ∣ m-l-1 := by
  rcases le_total r (2^(d+1)) with e|e
  · exact common p h s t v e
  have o := b.trans_le (Nat.pow_le_pow_right (show 0<2 by decide) e)
  have y := distance p h
  have z := distance p s
  exact iff_of_false (fun a => ((size p h).trans_lt o).not_ge (Nat.le_of_dvd (by omega) a))
    (fun a => ((size p s).trans_lt o).not_ge (Nat.le_of_dvd (by omega) a))

theorem four (h : Pair F k i j) (s : Pair F k l m) :
    4 ∣ j-i-1 ↔ 4 ∣ m-l-1 :=
  common p h s (.stop _) (.stop _) (r:=2) (by decide)

end
end SigmaPulse

#print axioms SigmaPulse.previous
#print axioms SigmaPulse.spacing
#print axioms SigmaPulse.exact_spacing
#print axioms SigmaPulse.Tail.depth
#print axioms SigmaPulse.gap
#print axioms SigmaPulse.lock
#print axioms SigmaPulse.common
#print axioms SigmaPulse.uniform
#print axioms SigmaPulse.four
