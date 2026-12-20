import SigmaOarPaper

/-! The state residue modulo five of a quartic prime path changes at most four times. -/

/-! Reduction of rational numbers with a denominator prime to five. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}

local instance five : Fact (Nat.Prime 5) := ⟨by decide⟩

def Red (x : ℚ) (u : K) : Prop :=
  ∃ a b : ℤ,(b:K) ≠ 0 ∧ x*b=a ∧ u*b=a

lemma Red.ofInt (a : ℤ) : Red a a := ⟨a,1,by simp,by simp,by simp⟩
lemma Red.one : Red 1 1 := by simpa using ofInt 1
lemma Red.zero : Red 0 0 := by simpa using ofInt 0
lemma Red.two : Red 2 2 := by simpa using ofInt 2

lemma Red.eq (t : Red x u) (l : Red x v) : u=v := by
  obtain ⟨a,b,p,f,h⟩ := t
  obtain ⟨i,j,r,s,z⟩ := l
  have g : a*j=i*b := by
    apply Int.cast_injective (α:=ℚ)
    rw [Int.cast_mul,Int.cast_mul,←f,←s]
    ring
  apply mul_right_cancel₀ (mul_ne_zero p r)
  rw [←mul_assoc,h,mul_comm (b:K),←mul_assoc,z]
  simpa only [Int.cast_mul] using congrArg (fun a : ℤ => (a:K)) g

lemma Red.mul (t : Red x u) (l : Red y v) : Red (x*y) (u*v) := by
  obtain ⟨a,b,p,f,h⟩ := t
  obtain ⟨i,j,r,s,z⟩ := l
  refine ⟨a*i,b*j,by rw [Int.cast_mul];exact mul_ne_zero p r,?_,?_⟩
  · rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm,f,s]
  rw [Int.cast_mul,Int.cast_mul,mul_mul_mul_comm,h,z]

lemma Red.add (t : Red x u) (l : Red y v) : Red (x+y) (u+v) := by
  obtain ⟨a,b,p,f,h⟩ := t
  obtain ⟨i,j,r,s,z⟩ := l
  refine ⟨a*j+i*b,b*j,by rw [Int.cast_mul];exact mul_ne_zero p r,?_,?_⟩
  · push_cast
    rw [←f,←s]
    ring
  push_cast
  rw [←h,←z]
  ring

lemma Red.neg (t : Red x u) : Red (-x) (-u) := by
  obtain ⟨a,b,p,f,h⟩ := t
  exact ⟨-a,b,p,by rw [neg_mul,f,Int.cast_neg],by rw [neg_mul,h,Int.cast_neg]⟩

lemma Red.sub (t : Red x u) (l : Red y v) : Red (x-y) (u-v) := by
  simpa only [sub_eq_add_neg] using t.add l.neg

lemma Red.pow (t : Red x u) (i : ℕ) : Red (x^i) (u^i) := by
  induction i with
  | zero => simpa using Red.one
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul t

#print axioms Red.eq
#print axioms Red.mul
#print axioms Red.add
#print axioms Red.neg
#print axioms Red.sub
#print axioms Red.pow
end
end SigmaMoss

/-! Every rational either reduces at five or has reciprocal reducing to zero. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma Red.inv (t : Red x u) (h : u≠0) : Red x⁻¹ u⁻¹ := by
  obtain ⟨a,b,r,s,z⟩ := t
  have p : (a:K)≠0 := z ▸ mul_ne_zero h r
  have j : x≠0 := by
    intro k
    rw [k,zero_mul] at s
    have : a=0 := by exact_mod_cast s.symm
    simp [this] at p
  exact ⟨b,a,p,by rw [←s,inv_mul_cancel_left₀ j],by rw [←z,inv_mul_cancel_left₀ h]⟩

lemma Red.div (t : Red x u) (l : Red y v) (n : v≠0) : Red (x/y) (u/v) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact t.mul (l.inv n)

lemma split (x : ℚ) : (∃ u,Red x u) ∨ Red x⁻¹ 0 := by
  by_cases b : (x.den:K) = 0
  · right
    have p : (x.num:K)≠0 := by
      intro g
      have f : 5 ∣ x.num.natAbs := by
        simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr
          ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp g)
      have t := Nat.dvd_gcd f ((ZMod.natCast_eq_zero_iff _ _).mp b)
      rw [x.reduced.gcd_eq_one] at t
      exact (by decide : ¬5∣1) t
    have k : x≠0 := by rintro rfl; simp at p
    refine ⟨x.den,x.num,p,?_,by simp [b]⟩
    rw [Int.cast_natCast,←Rat.mul_den_eq_num,inv_mul_cancel_left₀ k]
  exact Or.inl ⟨x.num/(x.den:K),x.num,x.den,by simpa,by simp,
    by rw [Int.cast_natCast,div_mul_cancel₀ _ b]⟩

lemma Red.conflict (t : Red x u) (l : Red x⁻¹ 0) (p : x≠0) : False := by
  have g := t.mul l
  rw [mul_zero,mul_inv_cancel₀ p] at g
  exact zero_ne_one (g.eq Red.one)

lemma Dunit (v : K) : v^2+v+1≠0 := by
  revert v
  decide

#print axioms Red.inv
#print axioms Red.div
#print axioms split
#print axioms Red.conflict
#print axioms Dunit
end
end SigmaMoss

/-! An integral slope controls the input quadratic after clearing its contact point. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def normD {T : Type} [CommRing T] (v m : T) := v^2+v*m+m^2

lemma normD_ne (x y u : K) (h : y≠0) : normD (u*x-y) u≠0 := by
  by_cases n : u=0
  · simp [normD,n,h]
  rw [show normD (u*x-y) u=(((u*x-y)/u)^2+(u*x-y)/u+1)*u^2 by
    unfold normD;field_simp]
  exact mul_ne_zero (Dunit _) (pow_ne_zero 2 n)

lemma slope_scale (E : Step P Q x y z m w) :
    (P.coeff 2/m^2)*y^2=z+1-S w+Hc w*(x-w) := by
  rw [E.eval]
  conv_lhs => rw [←E.pass]
  field_simp [E.ne]
  ring

lemma rescale (E : Step P Q x y z m w) :
    S w=m^2/normD (m*w) m ∧ Hc w=m^3*((2*(m*w)+m)/normD (m*w) m^2) := by
  rw [show normD (m*w) m=m^2*D w by unfold normD D;ring]
  unfold S Hc
  constructor <;> field_simp [E.ne,nz w]

lemma outgoing (E : Step P Q x y z m w) :
    (P.coeff 2/m^2)*y^2=z+1-m^2/normD (m*w) m+
      m^2*((2*(m*w)+m)/normD (m*w) m^2)*y ∧
    P.coeff 1= -m*(2*(m*w)*(P.coeff 2/m^2)+m^2*((2*(m*w)+m)/normD (m*w) m^2)) := by
  obtain ⟨a,b⟩ := rescale E
  constructor
  · rw [slope_scale E,a,b]
    conv_rhs => rw [←E.pass]
    ring
  rw [E.slope,b]
  field_simp [E.ne]
  ring

#print axioms normD_ne
#print axioms slope_scale
#print axioms rescale
#print axioms outgoing
end
end SigmaMoss

/-! A slope defined modulo five gives a regular input chart, constant if the slope reduces to zero. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def Chart (P : ℚ[X]) (c b : K) := Red (P.coeff 2) c ∧ Red (P.coeff 1) b

lemma uniq (l : Chart P c b) (r : Chart P f g) : c=f ∧ b=g :=
  ⟨l.1.eq r.1,l.2.eq r.2⟩

lemma input (E : Step P Q x y z m w) (l : Red x c) (r : Red y d)
    (a : Red z e) (h : d≠0) (p : Red m u) :
    ∃ i j,Chart P i j ∧ (u=0 → i=0 ∧ j=0) := by
  have k : Red (m*w) (u*c-d) := by
    rw [show m*w=m*x-y by linarith [E.pass]]
    exact (p.mul l).sub r
  have t : Red (normD (m*w) m) (normD (u*c-d) u) :=
    ((k.pow 2).add (k.mul p)).add (p.pow 2)
  have g := normD_ne c d u h
  have z₁ := ((Red.two.mul k).add p).div (t.pow 2) (pow_ne_zero 2 g)
  have z₂ := (((a.add Red.one).sub ((p.pow 2).div t g)).add
    (((p.pow 2).mul z₁).mul r)).div (r.pow 2) (pow_ne_zero 2 h)
  have z₃ := (outgoing E).1
  have y0 : y≠0 := fun w => h ((w ▸ r : Red 0 d).eq Red.zero)
  rw [←z₃,mul_div_cancel_right₀ _ (pow_ne_zero 2 y0)] at z₂
  have c₂ := (p.pow 2).mul z₂
  have c₁ := p.neg.mul (((Red.two.mul k).mul z₂).add ((p.pow 2).mul z₁))
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 E.ne)] at c₂
  rw [←(outgoing E).2] at c₁
  exact ⟨_,_,⟨c₂,c₁⟩,by intro q; simp [q]⟩

#print axioms uniq
#print axioms input
end
end SigmaMoss

/-! When the slope has a pole, the next cofactor chart reduces to a constant. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma atPole (E : Step P Q x y z m w) (l : Red x c) (r : Red y d)
    (a : Red z e) (h : d≠0) (p : Red m⁻¹ 0) :
    Chart Q 0 0 := by
  have k : Red w c := by
    have t := l.sub (p.mul r)
    rw [zero_mul,sub_zero,←E.pass,inv_mul_cancel_left₀ E.ne,sub_sub_cancel] at t
    exact t
  have t : Red (D w) (c^2+c+1) := ((k.pow 2).add k).add Red.one
  have g := Dunit c
  have y0 : y≠0 := fun w => h ((w ▸ r : Red 0 d).eq Red.zero)
  have b := ((Red.two.mul k).add Red.one).div (t.pow 2) (pow_ne_zero 2 g)
  have f := (((a.add Red.one).sub (Red.one.div t g)).add (b.mul (l.sub k))).div
    (r.pow 2) (pow_ne_zero 2 h)
  change Red ((z+1-S w+Hc w*(x-w))/y^2) _ at f
  rw [←slope_scale E,mul_div_cancel_right₀ _ (pow_ne_zero 2 y0)] at f
  constructor
  · have s := f.mul (p.pow 2)
    rw [show P.coeff 2/m^2*(m⁻¹)^2=Q.coeff 2 by rw [E.lead];field_simp [E.ne]] at s
    simpa using s
  have s := ((((Red.two.mul k).add Red.one).mul f).mul p).sub (b.mul (p.pow 3))
  change Red (((2*w+1)*(P.coeff 2/m^2))*m⁻¹-Hc w*(m⁻¹)^3) _ at s
  have j : ((2*w+1)*(P.coeff 2/m^2))*m⁻¹-Hc w*(m⁻¹)^3=Q.coeff 1 := by
    field_simp [E.ne]
    linear_combination -E.nextSlope
  rw [j] at s
  simpa using s

#print axioms atPole
end
end SigmaMoss

/-! Evaluate both the input and the next state at arguments defined modulo five. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def phi (t : K) := t^2+t+1
def value (c b q a t : K) := c*(t^2-q^2)+b*(t-q)+a
def follow (x z : K) := (z+1)*phi x-1

structure Row (P : ℚ[X]) (q a : ℤ) : Prop where
  deg : P.natDegree=2
  eval : P.eval (q:ℚ)=(a:ℚ)
  base : (q:K)≠0
  cof : (a:K)≠0

lemma atArg (p : Row P q a) (l : Chart P c b) (i : Red x u) :
    Red (P.eval x) (value c b q a u) := by
  have k := Red.ofInt q
  have t := ((l.1.mul ((i.pow 2).sub (k.pow 2))).add (l.2.mul (i.sub k))).add (Red.ofInt a)
  have j : P.eval x=P.coeff 2*(x^2-(q:ℚ)^2)+P.coeff 1*(x-q)+a := by
    rw [←p.eval,SigmaTurning.expansion p.deg,SigmaTurning.expansion p.deg]
    unfold quadEval
    ring
  rw [j]
  exact t

lemma next (p : Row P q a) (l : Chart P c b) (i : Red x u) :
    Red (nextVal P x) (follow u (value c b q a u)) := by
  have t := ((i.pow 2).add i).add Red.one
  exact (((atArg p l i).add Red.one).mul t).sub Red.one

lemma here (p : Row P q a) :
    Red (nextVal P q) (follow q a) := by
  unfold nextVal
  rw [p.eval]
  have i := Red.ofInt q
  exact (((Red.ofInt a).add Red.one).mul (((i.pow 2).add i).add Red.one)).sub Red.one

lemma advance (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h) :
    follow q a=(h:K)*(r:K)^2 := by
  have t := here p
  rw [E.2.2.2.2,state,sub_self,mul_zero,zero_add,l.eval] at t
  exact t.eq ((Red.ofInt h).mul ((Red.ofInt r).pow 2))

#print axioms atArg
#print axioms next
#print axioms here
#print axioms advance
end
end SigmaMoss

/-! A two-unit budget for changes of state residue, indexed by the two coefficients, base and cofactor. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def weight (c b q a : K) : ℕ :=
  let k := c.val+5*(b.val+5*(q.val+5*a.val))
  if k ∈ [225,550,575,587] then 2
  else if k ∈ [177,197,245,248,275,280,285,298,350,363,369,406,419,424,429,
      430,444,445,454,456,474,525,537,560,565,574,580,588,598,600] then 1
  else 0

def changeCost (x y : K) : ℕ := if x=y then 0 else 1

lemma weight_le (c b q a : K) : weight c b q a≤2 := by
  unfold weight
  dsimp
  split_ifs <;> decide

lemma cost_le (x y : K) : changeCost x y ≤ 1 := by
  unfold changeCost
  split <;> decide

set_option maxHeartbeats 1600000 in
lemma shrink : ∀ x y a c b : K, x≠0 → y≠0 → a*y^2= -1 →
    changeCost ((-1)*x^2) (a*y^2)+weight c b y a ≤ weight 0 0 x (-1) := by
  decide +kernel

#print axioms weight_le
#print axioms cost_le
#print axioms shrink
end
end SigmaMoss

/-! A chart with an integral reduction cannot have a slope with a pole. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma contact (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h)
    (k : Chart P c b) (d : Red m⁻¹ 0) : False := by
  have t := (Red.ofInt q).sub (d.mul (Red.ofInt r))
  rw [zero_mul,sub_zero] at t
  have g := next p k t
  rw [E.2.2.2.2,show m*((q:ℚ)-m⁻¹*r-q)+r=0 by field_simp [E.2.2.2.1];ring] at g
  have j : Red (state Q 0) 0 := by simpa [state] using Red.zero
  have w := g.eq j
  rw [value,sub_self,sub_self,mul_zero,mul_zero,zero_add,zero_add,advance E p l] at w
  exact mul_ne_zero l.cof (pow_ne_zero 2 l.base) w

lemma regular (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h)
    (k : Chart P c b) : ∃ u, Red m u ∧ (u=0 → c=0 ∧ b=0) := by
  rcases SigmaMoss.split m with ⟨u,d⟩|d
  · obtain ⟨i,j,f,g⟩ := input (SigmaOar.step E) (Red.ofInt _) (Red.ofInt _)
      (Red.ofInt _) l.base d
    obtain ⟨rfl,rfl⟩ := uniq k f
    exact ⟨u,d,g⟩
  exact (contact E p l k d).elim

#print axioms contact
#print axioms regular
end
end SigmaMoss

/-! The finite budget decreases on every change through a nonzero slope modulo five. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def tangent (w : K) := (2*w+1)/phi w^2
def source (L w x : K) := L*(x-w)^2-tangent w*(x-w)+1/phi w-1
def leftSlope (L w : K) := -(2*w*L)-tangent w
def rightSlope (L w m : K) := ((2*w+1)*L-tangent w)/m^3

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
lemma unit_bound : ∀ L w x m : K, x≠0 → m≠0 →
    let y := m*(x-w)
    let a := source L w x
    let h := follow x a/y^2
    y≠0 → a≠0 → h≠0 →
    changeCost (a*x^2) (h*y^2)+weight (L/m^4) (rightSlope L w m) y h ≤
      weight L (leftSlope L w) x a := by
  decide +kernel

#print axioms unit_bound
end
end SigmaMoss

/-! The input ordinate and both linear coefficients follow from the reduction of the contact point. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma read (E : Step P Q x y z m w) (l : Red x c) (r : Red y d)
    (a : Red z e) (p : Red m u) (i : Red w v) (k : Chart P f g) :
    d=u*(c-v) ∧ e=source f v c ∧ g=leftSlope f v ∧
    Red (Q.coeff 1*m^3) ((2*v+1)*f-tangent v) := by
  have t : Red (D w) (phi v) := ((i.pow 2).add i).add Red.one
  have h : phi v≠0 := Dunit v
  have b : Red (Hc w) (tangent v) :=
    ((Red.two.mul i).add Red.one).div (t.pow 2) (pow_ne_zero 2 h)
  have a₀ : Red (S w) (1/phi v) := Red.one.div t h
  refine ⟨r.eq (E.pass ▸ p.mul (l.sub i)),a.eq ?_,k.2.eq ?_,?_⟩
  · have s := ((((k.1.mul ((l.sub i).pow 2)).sub (b.mul (l.sub i))).add a₀).sub Red.one)
    rw [←E.eval,add_sub_cancel_right] at s
    exact s
  · rw [E.slope]
    exact ((Red.two.mul i).mul k.1).neg.sub b
  rw [E.nextSlope]
  exact (((Red.two.mul i).add Red.one).mul k.1).sub b

lemma through (E : Step P Q x y z m w) (p : Red m u) (u₀ : u≠0)
    (i : Red (P.coeff 2) f) (j : Red (Q.coeff 1*m^3) ((2*v+1)*f-tangent v)) :
    Chart Q (f/u^4) (rightSlope f v u) := by
  have t := i.div (p.pow 4) (pow_ne_zero 4 u₀)
  have a := j.div (p.pow 3) (pow_ne_zero 3 u₀)
  rw [E.lead,mul_div_cancel_right₀ _ (pow_ne_zero 4 E.ne)] at t
  rw [mul_div_cancel_right₀ _ (pow_ne_zero 3 E.ne)] at a
  exact ⟨t,a⟩

#print axioms read
#print axioms through
end
end SigmaMoss

/-! Check the two-step budget on a constant first and last chart, allowing the middle slope to have a pole. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def two (a y t : K) := (follow t a+y^2)*phi y-y^2

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 4096 in
lemma paired : ∀ x a y s k : K, x≠0 → a≠0 → y≠0 → s≠0 →
    let Y := follow x a
    let j := follow y (Y/y^2)/s^2
    Y≠0 → j≠0 →
    (∀ t : K, two a y t=j*(k*(t-x)+s)^2*y^2) →
    changeCost (a*x^2) Y + changeCost Y (j*s^2) + weight 0 0 s j ≤ weight 0 0 x a := by
  decide +kernel

#print axioms paired
end
end SigmaMoss

/-! A unit slope preserves regularity and pays for the change at its own edge. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

def cost (q a r h : ℤ) := changeCost ((a:K)*(q:K)^2) ((h:K)*(r:K)^2)

lemma pay (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h)
    (k : Chart P c b) (g : Red m u) (u₀ : u≠0) :
    ∃ d e,Chart Q d e ∧ cost q a r h+weight d e r h ≤ weight c b q a := by
  have i := (Red.ofInt q).sub ((Red.ofInt r).div g u₀)
  have t := SigmaOar.step E
  obtain ⟨z₁,z₂,z₃,y⟩ := read t (Red.ofInt _) (Red.ofInt _) (Red.ofInt _) g i k
  have k₂ := through t g u₀ k.1 y
  refine ⟨_,_,k₂,?_⟩
  have d := unit_bound c ((q:K)-r/u) q u p.base u₀
  have j : follow q a/(r:K)^2=h := by
    rw [advance E p l,mul_div_cancel_right₀ _ (pow_ne_zero 2 l.base)]
  dsimp only at d
  rw [←z₁,←z₂,←z₃,j] at d
  exact d l.base p.cof l.cof

#print axioms pay
end
end SigmaMoss

/-! If a zero slope leads to another regular chart then the intermediate state is minus one. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma lost (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h)
    (k : Chart P 0 0) (g : Red m 0) (t : Chart Q c b)
    (w : Red x u) : follow u a=(h:K)*(r:K)^2 := by
  have i := next p k w
  have z := (g.mul (w.sub (Red.ofInt q))).add (Red.ofInt r)
  rw [zero_mul,zero_add] at z
  have v := (atArg l t z).mul (z.pow 2)
  simp only [value,sub_self,mul_zero,zero_add] at v
  rw [E.2.2.2.2] at i
  simpa only [value,zero_mul,zero_add] using i.eq v

lemma shrinkage (E : Transfer P Q q r a m) (p : Row P q a) (l : Row Q r h)
    (k : Chart P 0 0) (g : Red m 0) (t : Chart Q c b) :
    cost q a r h+weight c b r h ≤ weight 0 0 q a := by
  have j := lost E p l k g t Red.zero
  have y := lost E p l k g t Red.one
  have w : (a:K)= -1 := by
    have s : (2:K)≠0 := by decide
    apply mul_left_cancel₀ s
    unfold follow phi at j y
    linear_combination y-j
  rw [w] at j
  have z : (h:K)*(r:K)^2= -1 := by rw [←j];simp [follow]
  unfold cost
  rw [w]
  exact shrink _ _ _ _ _ p.base l.base z

#print axioms lost
#print axioms shrinkage
end
end SigmaMoss

/-! Clearing the middle square lets us reduce two transitions without reducing the middle chart. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five

lemma both (E : Transfer P Q q r a m) (F : Transfer Q R r s h n)
    (x : ℚ) (t : y=m*(x-q)+r) :
    (nextVal P x+y^2)*D y-y^2=state R (m*n*(x-q)+s)*y^2 := by
  have i := F.2.2.2.2 y
  rw [show n*(y-r)+s=m*n*(x-q)+s by rw [t];ring] at i
  rw [E.2.2.2.2,←t,←i]
  unfold state nextVal D
  ring

lemma middle (E : Transfer P Q q r a m) (F : Transfer Q R r s h n)
    (p : Row P q a) (k : Chart P 0 0) (g : Red m 0) (w : Red x u) :
    Red (state R (m*n*(x-q)+s)*(m*(x-q)+r)^2) (two a r u) := by
  have t := next p k w
  simp only [value,zero_mul,zero_add] at t
  have d := (g.mul (w.sub (Red.ofInt q))).add (Red.ofInt r)
  rw [zero_mul,zero_add] at d
  rw [←both E F x rfl]
  exact ((t.add (d.pow 2)).mul (((d.pow 2).add d).add Red.one)).sub (d.pow 2)

lemma original (E : Transfer P Q q r a m) (F : Transfer Q R r s h n)
    (p : Row P q a) (l : Row Q r h) (o : Row R s j) :
    two a r q=(j:K)*(s:K)^2*(r:K)^2 := by
  unfold two
  rw [advance E p l,←advance F l o]
  unfold follow
  ring

#print axioms both
#print axioms middle
#print axioms original
end
end SigmaMoss

/-! A pair beginning with a zero slope has integral product of slopes. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five
variable (E : Transfer P Q q r a m) (F : Transfer Q R r s h n)
variable (p : Row P q a) (l : Row Q r h) (o : Row R s j)
variable (k : Chart P 0 0) (g₀ : Red m 0)

include E F p k g₀

lemma smallProduct (l : Row Q r h) (o : Row R s j) : ∃ v,Red (m*n) v := by
  rcases SigmaMoss.split (m*n) with r|t
  · exact r
  have i := (Red.ofInt q).sub (t.mul (Red.ofInt s))
  rw [zero_mul,sub_zero] at i
  have v := middle E F p k g₀ i
  have b : m*n*((q:ℚ)-(m*n)⁻¹*s-q)+s=0 := by
    field_simp [E.2.2.2.1,F.2.2.2.1]
    ring
  rw [b,original E F p l o] at v
  simp only [state,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul] at v
  exact (mul_ne_zero (mul_ne_zero o.cof (pow_ne_zero 2 o.base))
    (pow_ne_zero 2 l.base) (v.eq Red.zero)).elim

lemma residue (o : Row R s j) (w : Chart R 0 0) (d : Red (m*n) v) (t : K) :
    two a r t=(j:K)*(v*(t-q)+s)^2*(r:K)^2 := by
  have i : Red (t.val:ℚ) t := by simpa using Red.ofInt t.val
  have y := (d.mul (i.sub (Red.ofInt q))).add (Red.ofInt s)
  have z := (g₀.mul (i.sub (Red.ofInt q))).add (Red.ofInt r)
  rw [zero_mul,zero_add] at z
  have a₁ := atArg o w y
  simp only [value,zero_mul,zero_add] at a₁
  exact (middle E F p k g₀ i).eq ((a₁.mul (y.pow 2)).mul (z.pow 2))

#print axioms smallProduct
#print axioms residue
end
end SigmaMoss

/-! A pole in the second transition can be skipped with both changes charged to the first chart. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five
variable (E : Transfer P Q q r a m) (F : Transfer Q R r s h n)
variable (p : Row P q a) (l : Row Q r h) (o : Row R s j)
variable (k : Chart P 0 0) (g₀ : Red m 0)

include E F p l o k g₀

lemma tandem (d : Red n⁻¹ 0) :
    Chart R 0 0 ∧ cost q a r h + cost r h s j + weight 0 0 s j ≤ weight 0 0 q a := by
  have t := atPole (SigmaOar.step F) (Red.ofInt _) (Red.ofInt _) (Red.ofInt _) o.base d
  obtain ⟨v,b⟩ := smallProduct E F p k g₀ l o
  refine ⟨t,?_⟩
  have i := paired q a r s v p.base p.cof l.base o.base
  dsimp only at i
  rw [advance E p l,mul_div_cancel_right₀ _ (pow_ne_zero 2 l.base),
    advance F l o,mul_div_cancel_right₀ _ (pow_ne_zero 2 o.base)] at i
  exact i (mul_ne_zero l.cof (pow_ne_zero 2 l.base)) o.cof (residue E F p k g₀ o t b)

#print axioms tandem
end
end SigmaMoss

/-! At a regular chart, either one edge or two adjacent edges lead to another regular chart. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five
open Finset
variable {A B : ℕ → ℤ} {L i n₀ : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}

structure Path (L : ℕ) (F : ℕ → ℚ[X]) (B A : ℕ → ℤ) (G : ℕ → ℚ) : Prop where
  row : ∀ i≤ L,Row (F i) (B i) (A i)
  step : ∀ i< L,Transfer (F i) (F (i+1)) (B i) (B (i+1)) (A i) (G i)

def toll (B A : ℕ → ℤ) (i : ℕ) := cost (B i) (A i) (B (i+1)) (A (i+1))
def bill (B A : ℕ → ℤ) (i n : ℕ) := ∑ j ∈ range n,toll B A (i+j)

lemma bill_succ (B A : ℕ → ℤ) (i k : ℕ) :
    bill B A i (k+1) = bill B A (i+1) k + toll B A i := by
  unfold bill
  rw [sum_range_succ',Nat.add_zero]
  simp only [Nat.add_right_comm i 1,←Nat.add_assoc]

lemma Path.move (w : Path L F B A G) (e : i+1< L) (t : Chart (F i) c b) :
    (∃ d f,Chart (F (i+1)) d f ∧
      toll B A i + weight d f (B (i+1)) (A (i+1)) ≤ weight c b (B i) (A i)) ∨
    (Chart (F (i+2)) 0 0 ∧
      toll B A i + toll B A (i+1) + weight 0 0 (B (i+2)) (A (i+2)) ≤ weight c b (B i) (A i)) := by
  have E := w.step i (by omega)
  have T := w.step (i+1) e
  have p := w.row i (by omega)
  have q := w.row (i+1) e.le
  have r := w.row (i+2) (by omega)
  obtain ⟨u,m,h⟩ := regular E p q t
  by_cases g : u=0
  · obtain ⟨rfl,rfl⟩ := h g
    subst u
    rcases SigmaMoss.split (G (i+1)) with ⟨v,s⟩|s
    · obtain ⟨j,k,z,_⟩ := input (SigmaOar.step T) (Red.ofInt _) (Red.ofInt _)
        (Red.ofInt _) r.base s
      exact Or.inl ⟨j,k,z,shrinkage E p q t m z⟩
    exact Or.inr (tandem E T p q r t m s)
  exact Or.inl (pay E p q t m g)

#print axioms bill_succ
#print axioms Path.move
end
end SigmaMoss

/-! The two units of weight and at most one edge at each endpoint bound the total cost by four. -/

namespace SigmaMoss
noncomputable section
open Polynomial
open SigmaDyadic (Transfer)
open SigmaOar (Step)
open SigmaTern (D Hc S nz)
open SigmaTurning (quadEval nextVal state)
local notation "K" => ZMod 5
variable {x y z w m n : ℚ} {P Q R : ℚ[X]} {u v b c d e f g : K}
variable {q r s a h j : ℤ}
attribute [local instance] five
open Finset
variable {A B : ℕ → ℤ} {L i n₀ : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}

lemma Path.sum (w : Path L F B A G) (k : ℕ) (h : i+k ≤ L) (t : Chart (F i) c b) :
    bill B A i k ≤ weight c b (B i) (A i)+1 := by
  induction k using Nat.strong_induction_on generalizing i c b with
  | h k ih =>
    rcases k with _|k
    · simp [bill]
    cases k with
    | zero =>
      rw [bill_succ]
      have z : bill B A (i+1) 0=0 := by simp [bill]
      have f : toll B A i≤1 := cost_le _ _
      omega
    | succ k =>
      rw [bill_succ]
      rcases w.move (by omega : i+1< L) t with ⟨d,f,j,s⟩|⟨j,s⟩
      · have r := ih (k+1) (by omega) (i:=i+1) (by omega) j
        omega
      · rw [bill_succ,show i+1+1=i+2 by omega]
        have r := ih k (by omega) (i:=i+2) (by omega) j
        omega

theorem Path.bound (w : Path L F B A G) : bill B A 0 L≤4 := by
  cases L with
  | zero => simp [bill]
  | succ L =>
    have E := w.step 0 (by omega)
    have l := w.row 1 (by omega)
    rcases SigmaMoss.split (G 0) with ⟨u,p⟩|p
    · obtain ⟨j,k,z,_⟩ := input (SigmaOar.step E) (Red.ofInt _) (Red.ofInt _)
        (Red.ofInt _) l.base p
      have i := w.sum (L+1) (i:=0) (by omega) z
      have a := weight_le j k (B 0) (A 0)
      omega
    · have z := atPole (SigmaOar.step E) (Red.ofInt _) (Red.ofInt _) (Red.ofInt _)
        l.base p
      rw [bill_succ,Nat.zero_add]
      have i := w.sum L (i:=1) (by omega) z
      have a := weight_le 0 0 (B 1) (A 1)
      have f : toll B A 0≤1 := cost_le _ _
      omega

#print axioms Path.sum
#print axioms Path.bound
end
end SigmaMoss

/-! The cost equals the number of changes of the actual state modulo five. -/

namespace SigmaMoss
noncomputable section
open Polynomial Filter Finset
open SigmaDyadic (Transfer)
open SigmaTurning (Walk Frame total Run Record)
open scoped Classical
local notation "K" => ZMod 5
attribute [local instance] five
variable {A B T : ℕ → ℕ} {L i k j N : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {Z : ℕ → Frame}

def stateAt (B A : ℕ → ℕ) (i : ℕ) := A i*(B i)^2

def switches (B A : ℕ → ℕ) (L : ℕ) :=
  ((range L).filter fun i => stateAt B A i%5 ≠ stateAt B A (i+1)%5).card

lemma cast_diff (s t : ℕ) : (s:K)=(t:K) ↔ s%5=t%5 := by
  exact ZMod.natCast_eq_natCast_iff s t 5

lemma exact_cost (B A : ℕ → ℕ) (L : ℕ) :
    bill (fun i => B i) (fun i => A i) 0 L=switches B A L := by
  unfold bill switches
  rw [card_filter]
  refine sum_congr rfl (fun i _ => ?_)
  unfold toll cost changeCost
  rw [Nat.zero_add]
  push_cast
  have t := cast_diff (stateAt B A i) (stateAt B A (i+1))
  unfold stateAt at t
  push_cast at t
  simp only [t,ne_eq,stateAt]
  split_ifs <;> simp_all

theorem changes (e : Path L F (fun i => B i) (fun i => A i) G) : switches B A L≤4 :=
  (exact_cost B A L) ▸ e.bound

lemma prime (z : ℕ) (p : z.Prime) (h : 5< z) : ((z:ℤ):K)≠0 := by
  rw [Int.cast_natCast,Ne,ZMod.natCast_eq_zero_iff]
  intro d
  have t := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) p).mp d
  omega

#print axioms cast_diff
#print axioms exact_cost
#print axioms changes
#print axioms prime
end
end SigmaMoss

/-! Every quartic walk on primes greater than five admits at most four changes of state residue. -/

namespace SigmaMoss
noncomputable section
open Polynomial Filter Finset
open SigmaDyadic (Transfer)
open SigmaTurning (Walk Frame total Run Record)
open scoped Classical
local notation "K" => ZMod 5
attribute [local instance] five
variable {A B T : ℕ → ℕ} {L i k j N : ℕ} {F : ℕ → ℚ[X]} {G : ℕ → ℚ}
variable {Z : ℕ → Frame}

theorem quartic (n : 5≤ N) (w : Walk Z T L) (g : total (Z 0)=4)
    (r : Run N L B A) (y : ∀ i≤ L,Record (Z i) (T i) (B i) (A i)) :
    switches B A L≤4 := by
  have f (i) (j : i≤ L) := (w.model i j).four ((w.degree j).symm.trans g)
  have p (i) (j : i≤ L) : (T i:ℚ)=B i := by
    have e := (y i j).1
    rwa [(f _ j).1,eval_X] at e
  have l (i) (j : i≤ L) : Row (Z i).2 (B i) (A i) := by
    have t := r.row i j
    refine ⟨(f _ j).2,?_,prime _ t.primeQ (n.trans_lt t.lowQ),
      prime _ t.primeA (n.trans_lt t.lowA)⟩
    push_cast
    rw [←p i j]
    exact (y i j).2
  have m (i) (j : i< L) : ∃ d,Transfer (Z i).2 (Z (i+1)).2 (B i) (B (i+1)) (A i) d := by
    obtain ⟨_,d,z,e,o,x⟩ := (w.step i j).line (w.model _ j.le) (w.model _ j)
    refine ⟨d,(l i j.le).deg,(l _ j).deg,(l i j.le).eval,e,?_⟩
    intro t
    push_cast
    rw [←p i j.le,←p _ j,←o,show d*(t-T i)+(d*T i+z)=d*t+z by ring]
    simpa only [SigmaTurning.finish,SigmaTurning.start,(f i j.le).1,(f _ j).1,
      eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,SigmaTurning.nextVal,
      SigmaTurning.state] using x t
  choose! G a using m
  exact changes (F:=fun i => (Z i).2) (G:=G) ⟨l,a⟩

#print axioms quartic
end
end SigmaMoss
