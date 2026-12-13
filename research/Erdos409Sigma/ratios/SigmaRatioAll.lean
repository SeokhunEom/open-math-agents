import Mathlib

/-! The norm u squared plus u times v plus v squared is coprime to either entry of a primitive pair. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def normF (u v : ℤ) := u^2+u*v+v^2
def lin (u v : ℤ) := 2*u+v

lemma disc (u v : ℤ) : lin u v^2+3*v^2=4*normF u v := by
  unfold lin normF
  ring

lemma positive (h : 0< v) (u : ℤ) : 0< normF u v := by
  nlinarith [disc u v,sq_nonneg (lin u v)]

lemma primitive (cp : IsCoprime u v) :
    IsCoprime (normF u v) u ∧ IsCoprime (normF u v) v := by
  constructor
  · rw [show normF u v=v^2+u*(u+v) by unfold normF;ring]
    exact cp.symm.pow_left.add_mul_left_left _
  rw [show normF u v=u^2+v*(u+v) by unfold normF;ring]
  exact cp.pow_left.add_mul_left_left _

def Pin (u v x p : ℤ) :=
  normF u v^2*(p+1)=v^2*(normF u v-lin u v*(v*x-u))

lemma Pin.divisor (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v∣lin u v*(v*x-u) := by
  have h : normF u v∣v^2*(normF u v-lin u v*(v*x-u)) := by
    rw [←e]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide : 2≠0)) _
  have r := (primitive cp).2.pow_right.dvd_of_dvd_mul_left h
  exact (dvd_sub_right (dvd_refl _)).mp r

lemma Pin.triple (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v ∣ 3*(v*x-u) := by
  apply (primitive cp).2.pow_right (n:=2) |>.dvd_of_dvd_mul_left
  obtain ⟨w,h⟩ := e.divisor cp
  refine ⟨4*(v*x-u)-lin u v*w,?_⟩
  linear_combination (v*x-u)*disc u v - lin u v*h

lemma Pin.integral (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v^2 ∣ 3*lin u v*(v*x-u)^3 := by
  obtain ⟨j,r⟩ := e.divisor cp
  obtain ⟨k,s⟩ := e.triple cp
  refine ⟨j*k*(v*x-u),?_⟩
  linear_combination 3*(v*x-u)^2*r + normF u v*j*(v*x-u)*s

#print axioms primitive
#print axioms Pin.divisor
#print axioms Pin.triple
#print axioms Pin.integral
end
end SigmaRatio

/-! A second description of the slope forces the next primitive norm to divide twenty-seven. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def Limited (u v x : ℤ) := normF u v^2∣3*lin u v*(v*x)^3

lemma Pin.small (e : Pin u v x p) (cp : IsCoprime u v) (l : Limited u v x) :
    normF u v ∣ 27 := by
  let D := normF u v
  let A := lin u v
  have h : D ∣ 3*A*(v*x)^3 :=
    dvd_trans (dvd_pow (dvd_refl _) (by decide : 2≠0)) l
  obtain ⟨k,g⟩ := h
  obtain ⟨w,f⟩ := e.divisor cp
  change A*(v*x-u)=D*w at f
  have t : D∣3*A^3*u^3 := by
    refine ⟨A^2*(k-3*w*((v*x)^2+v*x*u+u^2)),?_⟩
    linear_combination A^2*g-3*A^2*((v*x)^2+v*x*u+u^2)*f
  obtain ⟨r,b⟩ := (primitive cp).1.pow_right.dvd_of_dvd_mul_right t
  apply (primitive cp).2.pow_right (n:=4) |>.dvd_of_dvd_mul_right
  refine ⟨A*r-12*(A^2-3*v^2),?_⟩
  change 3*A^3=D*r at b
  have q : A^2+3*v^2=4*D := disc u v
  change 27*v^4=D*(A*r-12*(A^2-3*v^2))
  linear_combination A*b-3*(A^2-3*v^2)*q

lemma not_nine (cp : IsCoprime u v) : ¬9∣normF u v := by
  rintro ⟨w,h⟩
  have pr : Prime (3 : ℤ) := by norm_num
  have dl : (3 : ℤ)∣(u-v)^2 := by
    refine ⟨3*w-u*v,?_⟩
    unfold normF at h
    linear_combination h
  obtain ⟨k,z⟩ := pr.dvd_of_dvd_pow dl
  have du : (3 : ℤ)∣u*v := by
    refine ⟨w-k^2,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    unfold normF at h
    linear_combination h-(u-v+3*k)*z
  have both : 3∣u ∧ 3∣v := by
    rcases pr.dvd_or_dvd du with d|d
    · exact ⟨d,(dvd_sub_right d).mp ⟨k,z⟩⟩
    exact ⟨(dvd_sub_left d).mp ⟨k,z⟩,d⟩
  exact pr.not_isUnit (cp.isUnit_of_dvd' both.1 both.2)

lemma tiny (v0 : 0< v) (cp : IsCoprime u v) (d : normF u v∣27) :
    normF u v≤3 := by
  have l := positive v0 u
  have no := not_nine cp
  have up := Int.le_of_dvd (by decide : (0:ℤ)<27) d
  generalize normF u v = D at *
  interval_cases D <;> norm_num at *

#print axioms Pin.small
#print axioms not_nine
#print axioms tiny
end
end SigmaRatio

/-! Small primitive norms contradict the two odd entries or the restriction at three. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

lemma Pin.forbid_prim (e : Pin u v x p) (cp : IsCoprime u v) (vp : 0< v)
    (xp : 0< x) (pp : 0< p) (xo : Odd x) (po : Odd p)
    (nx : ¬3∣x) (l : Limited u v x) : False := by
  have d := tiny vp cp (e.small cp l)
  have vp2 : v≤2 := by nlinarith [disc u v,sq_nonneg (lin u v)]
  have ab : -3≤ lin u v ∧ lin u v≤3 := by
    have lt : lin u v^2≤9 := by nlinarith [disc u v]
    constructor <;> nlinarith [sq_nonneg (lin u v+3),sq_nonneg (lin u v-3)]
  unfold lin at ab
  have lo : -2≤ u := by omega
  have hi : u≤1 := by omega
  obtain ⟨i,hi'⟩ := xo
  obtain ⟨j,hj⟩ := po
  unfold Pin normF lin at e
  unfold normF at d
  interval_cases v <;> interval_cases u <;> (try norm_num at d e) <;> omega

lemma reduce_pair (vp : 0< v) (u : ℤ) :
    ∃ g u' v' : ℤ, 0< g ∧ 0< v' ∧ IsCoprime u' v' ∧ u=g*u' ∧ v=g*v' := by
  obtain ⟨i,r⟩ := Int.gcd_dvd_left u v
  obtain ⟨j,s⟩ := Int.gcd_dvd_right u v
  have pos : 0<(Int.gcd u v:ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right u vp.ne'
  refine ⟨_,i,j,pos,Int.pos_of_mul_pos_right (s ▸ vp) pos,?_,r,s⟩
  refine ⟨Int.gcdA u v,Int.gcdB u v,?_⟩
  apply mul_left_cancel₀ pos.ne'
  linear_combination -(Int.gcd_eq_gcd_ab u v)-Int.gcdA u v*r-Int.gcdB u v*s

#print axioms Pin.forbid_prim
#print axioms reduce_pair
end
end SigmaRatio

/-! The equations and divisibilities have degree four in the pair, so no normalization is required in the hypotheses. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

variable {g : ℤ}

lemma normF_scale (g u v : ℤ) : normF (g*u) (g*v)=g^2*normF u v := by
  unfold normF
  ring

lemma lin_scale (g u v : ℤ) : lin (g*u) (g*v)=g*lin u v := by
  unfold lin
  ring

lemma Pin.cancel (e : Pin (g*u) (g*v) x p) (gp : 0< g) : Pin u v x p := by
  unfold Pin at *
  rw [normF_scale,lin_scale] at e
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination e

lemma Limited.cancel (e : Limited (g*u) (g*v) x) (gp : 0< g) : Limited u v x := by
  obtain ⟨k,h⟩ := e
  rw [normF_scale,lin_scale] at h
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination h

lemma Pin.gain (e : Pin u v x p) (vp : 0< v) :
    normF u v^2∣3*lin u v*(v*x-u)^3 := by
  obtain ⟨g,i,j,gp,_,cp,rfl,rfl⟩ := reduce_pair vp u
  obtain ⟨k,h⟩ := (e.cancel gp).integral cp
  rw [normF_scale,lin_scale]
  refine ⟨k,?_⟩
  linear_combination g^4*h

lemma Pin.forbid (e : Pin u v x p) (vp : 0< v) (xp : 0< x) (pp : 0< p)
    (xo : Odd x) (po : Odd p) (nx : ¬3∣x) (l : Limited u v x) : False := by
  obtain ⟨g,i,j,gp,jp,cp,rfl,rfl⟩ := reduce_pair vp u
  exact (e.cancel gp).forbid_prim cp jp xp pp xo po nx (l.cancel gp)

#print axioms Pin.cancel
#print axioms Limited.cancel
#print axioms Pin.gain
#print axioms Pin.forbid
end
end SigmaRatio

/-! Clearing one row leaves a multiple of the next square. When it vanishes both entries have affine descriptions. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n B : ℤ}

def Row (x y p q : ℤ) := q*y^2+1=(p+1)*(x^2+x+1)

structure Ray (B x y u v b : ℤ) : Prop where
  xp : 0< x
  yp : 0< y
  vp : 0< v
  bp : 0< b
  uro : |u|≤ B
  vro : v≤ B
  bro : b≤ B
  phi : v*x-u=b*y

def residue (u v b y p : ℤ) :=
  normF u v^2*(p+1)-v^2*(normF u v-lin u v*b*y)

lemma expand (f : Ray B x y u v b) :
    v^2*(x^2+x+1)=normF u v+lin u v*(b*y)+(b*y)^2 := by
  rw [←f.phi]
  unfold normF lin
  ring

lemma Row.dvd (e : Row x y p q) (f : Ray B x y u v b) : y^2∣residue u v b y p := by
  let D := normF u v
  let A := lin u v
  refine ⟨v^2*(D-A*b*y)*q-b^2*(D-A^2-A*b*y)*(p+1),?_⟩
  change D^2*(p+1)-v^2*(D-A*b*y)=_
  have g : v^2*(x^2+x+1)=D+A*(b*y)+(b*y)^2 := expand f
  unfold Row at e
  linear_combination -(v^2*(D-A*b*y))*e-(p+1)*(D-A*b*y)*g

def outK (u v b : ℤ) := normF u v^2+b^2*(normF u v-lin u v^2)
def inK (u v : ℤ) := v^2*(normF u v+lin u v*u)

lemma Pin.output (d : Pin u v x p) (e : Row x y p q) (f : Ray B x y u v b) :
    normF u v^2*(q+1)=outK u v b-lin u v*b^3*y := by
  unfold Pin at d
  rw [f.phi] at d
  let D := normF u v
  let A := lin u v
  change D^2*(p+1)=v^2*(D-A*(b*y)) at d
  change D^2*(q+1)=D^2+b^2*(D-A^2)-A*b^3*y
  have g : v^2*(x^2+x+1)=D+A*(b*y)+(b*y)^2 := expand f
  unfold Row at e
  apply mul_right_cancel₀ (pow_ne_zero 2 f.yp.ne')
  linear_combination D^2*e+(x^2+x+1)*d+(D-A*(b*y))*g

lemma Pin.input (d : Pin u v x p) : normF u v^2*(p+1)=inK u v-lin u v*v^3*x := by
  unfold Pin at d
  unfold inK
  linear_combination d

#print axioms Row.dvd
#print axioms Pin.output
#print axioms Pin.input
end
end SigmaRatio

/-! Explicit absolute values for the coefficients. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

lemma abs_zero {x y : ℤ} (a : x∣y) (b : |y|< x) : y=0 := by
  obtain ⟨t,rfl⟩ := a
  by_contra ne
  have h : 1≤|t| := by have := abs_pos.mpr (right_ne_zero_of_mul ne);omega
  rw [abs_mul] at b
  exact b.not_ge ((le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left h (abs_nonneg x)))

def Size (R : ℤ) (i a : ℕ) (x : ℤ) : Prop := |x| ≤ (a : ℤ)*R^i

variable {x y : ℤ}
variable {R : ℤ} {a b i j : ℕ} [Fact (1≤ R)]

lemma rpos (R : ℤ) [Fact (1≤ R)] : 0< R := by
  exact lt_of_lt_of_le zero_lt_one Fact.out

lemma Size.raise (p : Size R i a x) (d : i≤ j) (w : a≤ b) : Size R j b x := by
  have r := rpos R
  exact le_trans p (mul_le_mul (by exact_mod_cast w) (pow_le_pow_right₀ Fact.out d)
    (by positivity) (by positivity))

lemma Size.add (p : Size R i a x) (q : Size R j b y) :
    Size R (max i j) (a+b) (x+y) := by
  have h := p.raise (le_max_left i j) le_rfl
  have k := q.raise (le_max_right i j) le_rfl
  unfold Size at *
  rw [Nat.cast_add,add_mul]
  exact le_trans (abs_add_le ..) (add_le_add h k)

omit [Fact (1≤ R)] in
lemma Size.neg (p : Size R i a x) : Size R i a (-x) := by
  simpa only [Size,abs_neg] using p

lemma Size.sub (p : Size R i a x) (q : Size R j b y) :
    Size R (max i j) (a+b) (x-y) := by
  rw [sub_eq_add_neg]
  exact p.add q.neg

lemma Size.mul (p : Size R i a x) (q : Size R j b y) :
    Size R (i+j) (a*b) (x*y) := by
  have r := rpos R
  unfold Size at *
  rw [Nat.cast_mul,pow_add,abs_mul,mul_mul_mul_comm (a : ℤ)]
  exact mul_le_mul p q (abs_nonneg _) (by positivity)

omit [Fact (1≤ R)] in
lemma Size.pow (p : Size R i a x) (b : ℕ) : Size R (i*b) (a^b) (x^b) := by
  unfold Size at *
  rw [Nat.cast_pow,pow_mul,←mul_pow,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) p _

omit [Fact (1≤ R)] in
lemma fixed (a : ℕ) : Size R 0 a a := by
  simp [Size]

omit [Fact (1≤ R)] in
lemma small (l : |x|≤ R) : Size R 1 1 x := by
  simpa [Size] using l


variable {u v c t s : ℤ}

omit [Fact (1≤ R)] in
lemma Ray.us (f : Ray R x y u v c) : Size R 1 1 u := small f.uro
omit [Fact (1≤ R)] in
lemma Ray.vs (f : Ray R x y u v c) : Size R 1 1 v :=
  small ((abs_of_pos f.vp).le.trans f.vro)
omit [Fact (1≤ R)] in
lemma Ray.bs (f : Ray R x y u v c) : Size R 1 1 c :=
  small ((abs_of_pos f.bp).le.trans f.bro)

lemma Ray.ds (f : Ray R x y u v c) : Size R 2 3 (normF u v) :=
  ((f.us.pow 2).add (f.us.mul f.vs)).add (f.vs.pow 2)

lemma Ray.ls (f : Ray R x y u v c) : Size R 1 3 (lin u v) :=
  ((fixed 2).mul f.us).add f.vs

lemma Ray.ks (f : Ray R x y u v c) : Size R 4 21 (outK u v c) :=
  (f.ds.pow 2).add ((f.bs.pow 2).mul (f.ds.sub (f.ls.pow 2)))

lemma Ray.is (f : Ray R x y u v c) : Size R 4 6 (inK u v) :=
  (f.vs.pow 2).mul (f.ds.add (f.ls.mul f.us))

#print axioms abs_zero
#print axioms Ray.ds
#print axioms Ray.ls
#print axioms Ray.ks
#print axioms Ray.is
end
end SigmaRatio

/-! Bounds for a single transition measured at the second base. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n B : ℤ}
variable [Fact (1≤ B)]

omit [Fact (1≤ B)] in
lemma Ray.width (f : Ray B x y u v b) : x≤2*B*y := by
  have l : 1≤ v := f.vp
  have w : 1≤ y := f.yp
  have u0 := (le_abs_self u).trans f.uro
  have z := f.phi
  have h : 0< B := f.bp.trans_le f.bro
  nlinarith [mul_le_mul_of_nonneg_right f.bro f.yp.le,mul_le_mul_of_nonneg_right l f.xp.le,
    mul_le_mul_of_nonneg_left w h.le]

lemma Ray.res_abs (f : Ray B x y u v b) (pp : 0≤ p) :
    |residue u v b y p|≤12*B^4*(p+1)+3*B^4*y := by
  have d : |normF u v^2|≤9*B^4 := f.ds.pow 2
  have k : |v^2*normF u v|≤3*B^4 := (f.vs.pow 2).mul f.ds
  have l : |v^2*lin u v*b|≤3*B^4 := ((f.vs.pow 2).mul f.ls).mul f.bs
  have pos := rpos B
  rw [show residue u v b y p=normF u v^2*(p+1)-v^2*normF u v+v^2*lin u v*b*y by
    unfold residue; ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans ?_) ?_)
  · rw [abs_mul,abs_of_pos (show 0< p+1 by omega)]
    have g := mul_le_mul_of_nonneg_right d (by omega : 0≤ p+1)
    nlinarith [mul_nonneg (pow_nonneg pos.le 4) pp]
  rw [abs_mul,abs_of_pos f.yp]
  exact mul_le_mul_of_nonneg_right l f.yp.le

lemma Pin.bound (d : Pin u v x p) (e : Row x y p q) (f : Ray B x y u v b) :
    q+1≤24*B^4*y := by
  have k : |outK u v b|≤21*B^4 := f.ks
  have l : |lin u v*b^3|≤3*B^4 := f.ls.mul (f.bs.pow 3)
  have pos := rpos B
  by_cases qq : q+1≤0
  · have := f.yp
    exact qq.trans (by positivity)
  have d1 : 1≤ normF u v^2 := by have := pow_pos (positive f.vp u) 2;omega
  calc
    _ ≤ normF u v^2*(q+1) := le_mul_of_one_le_left (by omega) d1
    _ ≤ |outK u v b|+|lin u v*b^3*y| := by
      rw [d.output e f]
      exact (le_abs_self _).trans (abs_sub ..)
    _ ≤ _ := by
      rw [abs_mul (lin u v*b^3),abs_of_pos f.yp]
      have g := mul_le_mul_of_nonneg_right l f.yp.le
      nlinarith [mul_le_mul_of_nonneg_left (show 1≤ y from f.yp) (pow_nonneg pos.le 4)]

#print axioms Ray.width
#print axioms Ray.res_abs
#print axioms Pin.bound
end
end SigmaRatio

/-! A coefficient and a residue smaller than the square determine the first entry. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n B : ℤ}
variable [Fact (1≤ B)]

lemma Ray.grow (f : Ray B x y u v b) {w : ℤ} (mx : 2*B*w< x) : w< y := by
  exact lt_of_mul_lt_mul_left (mx.trans_le f.width) (by have := rpos B; positivity)

lemma Row.force (e : Row x y p q) (f : Ray B x y u v b) (pp : 0≤ p)
    (mx : 12*B^5< x) (mp : 96*B^6*(p+1)< x^2) : Pin u v x p := by
  have pos := rpos B
  have h : 6*B^4< y := f.grow (by linear_combination mx)
  have h' : 24*B^4*(p+1)< y^2 := by
    apply lt_of_mul_lt_mul_left _ (show 0≤4*B^2 by positivity)
    have le := pow_le_pow_left₀ f.xp.le f.width 2
    linear_combination mp+le
  have bound : |residue u v b y p|< y^2 := by
    apply (f.res_abs pp).trans_lt
    have g := mul_lt_mul_of_pos_right h f.yp
    linarith only [h',g,sq y]
  have z := abs_zero (e.dvd f) bound
  unfold Pin
  rw [f.phi,←mul_assoc (lin u v)]
  exact sub_eq_zero.mp z

lemma Pin.next (d : Pin u v x p) (e : Row x y p q) (f : Ray B x y u v b)
    (j : Row y z q r) (g : Ray B y z t s c) (qp : 0≤ q)
    (m : 2304*B^10< y) : Pin t s y q := by
  have pos := rpos B
  refine j.force g qp (lt_of_le_of_lt ?_ m) ?_
  · exact mul_le_mul (by decide) (pow_le_pow_right₀ Fact.out (by decide))
      (by positivity) (by decide)
  have l := mul_le_mul_of_nonneg_left (d.bound e f) (show 0≤96*B^6 by positivity)
  have w := mul_lt_mul_of_pos_right m f.yp
  linear_combination l+w

#print axioms Row.force
#print axioms Pin.next
end
end SigmaRatio

/-! Comparing the two descriptions of the middle entry transfers an integral slope. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n B : ℤ}
variable [Fact (1≤ B)]

lemma Pin.slope (d : Pin u v x p) (e : Row x y p q) (f : Ray B x y u v b)
    (h : Pin t s y q) (g : Ray B y z t s c) (l : 243*B^8< y) :
    normF t s^2*(lin u v*b^3)=normF u v^2*(lin t s*s^3) := by
  let D := normF u v
  let E := normF t s
  let K := outK u v b
  let L := inK t s
  have eq : E^2*K-D^2*L=y*(E^2*(lin u v*b^3)-D^2*(lin t s*s^3)) := by
    have a : D^2*(q+1)=K-lin u v*b^3*y := d.output e f
    have j : E^2*(q+1)=L-lin t s*s^3*y := h.input
    linear_combination D^2*j-E^2*a
  have bound : |E^2*K-D^2*L|≤243*B^8 :=
    ((g.ds.pow 2).mul f.ks).sub ((f.ds.pow 2).mul g.is)
  have zero := abs_zero (show y∣E^2*K-D^2*L from ⟨_,eq⟩) (bound.trans_lt l)
  exact sub_eq_zero.mp ((mul_eq_zero.mp (eq.symm.trans zero)).resolve_left f.yp.ne')

lemma Pin.transfer (d : Pin u v x p) (e : Row x y p q) (f : Ray B x y u v b)
    (h : Pin t s y q) (g : Ray B y z t s c) (l : 243*B^8< y) : Limited t s y := by
  obtain ⟨k,w⟩ := d.gain f.vp
  rw [f.phi] at w
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (positive f.vp u).ne')
  linear_combination normF t s^2*w-3*y^3*(d.slope e f h g l)

theorem two_rows (e : Row x y p q) (j : Row y z q r)
    (f : Ray B x y u v b) (g : Ray B y z t s c) (pp : 0≤ p) (qp : 0< q)
    (yo : Odd y) (qo : Odd q) (ny : ¬3∣y) :
    x≤4608*B^11 ∨ x^2≤96*B^6*(p+1) := by
  by_contra! bad
  have pos := rpos B
  have m : 2304*B^10< y := f.grow (by linear_combination bad.1)
  have l : 243*B^8< y := lt_of_le_of_lt (mul_le_mul (by decide)
    (pow_le_pow_right₀ Fact.out (by decide)) (by positivity) (by decide)) m
  have a : 12*B^5< x := lt_of_le_of_lt (mul_le_mul (by decide)
    (pow_le_pow_right₀ Fact.out (by decide)) (by positivity) (by decide)) bad.1
  have d := e.force f pp a bad.2
  have h := d.next e f j g qp.le m
  exact h.forbid g.vp f.yp qp yo qo ny (d.transfer e f h g l)

#print axioms Pin.slope
#print axioms Pin.transfer
#print axioms two_rows
end
end SigmaRatio

/-! A rational slope with small numerator, denominator and translation on each of two edges forces a size restriction. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {x y z p q r B : ℕ}

def Linked (B x y : ℕ) := ∃ u v b : ℤ, Ray B x y u v b

theorem height (h : 1≤ B) (e : q*y^2+1=(p+1)*(x^2+x+1))
    (j : r*z^2+1=(q+1)*(y^2+y+1)) (f : Linked B x y) (g : Linked B y z)
    (qp : 0< q) (yo : Odd y) (qo : Odd q) (ny : ¬3∣y) :
    x≤4608*B^11 ∨ x^2≤96*B^6*(p+1) := by
  have : Fact (1≤(B:ℤ)) := ⟨by exact_mod_cast h⟩
  obtain ⟨u,v,b,f⟩ := f
  obtain ⟨t,s,c,g⟩ := g
  have a : Row x y p q := by unfold Row; exact_mod_cast e
  have d : Row y z q r := by unfold Row; exact_mod_cast j
  have yo' : Odd (y:ℤ) := by exact_mod_cast yo
  have qo' : Odd (q:ℤ) := by exact_mod_cast qo
  have ny' : ¬3∣(y:ℤ) := by exact_mod_cast ny
  have z := two_rows a d f g (Int.natCast_nonneg _) (by exact_mod_cast qp) yo' qo' ny'
  exact_mod_cast z

theorem height_box {N : ℕ} (h : 1≤ B) (mx : 4608*B^11≤ N) (lx : N< x)
    (sz : p*x^2≤ N^5) (pp : 0< p) (qp : 0< q) (yo : Odd y) (qo : Odd q) (ny : ¬3∣y)
    (e : q*y^2+1=(p+1)*(x^2+x+1)) (j : r*z^2+1=(q+1)*(y^2+y+1))
    (f : Linked B x y) (g : Linked B y z) : x^4≤192*B^6*N^5 := by
  obtain a|a := height h e j f g qp yo qo ny
  · exact (lx.not_ge (a.trans mx)).elim
  calc
    _ = x^2*x^2 := by ring
    _ ≤ 96*B^6*(p+1)*x^2 := Nat.mul_le_mul_right _ a
    _ ≤ 96*B^6*(2*p)*x^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 192*B^6*(p*x^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ sz

#print axioms height
#print axioms height_box
end
end SigmaRatio

/-! The two-edge obstruction for prime chains in the quintic boxes in R2.H2.R3. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {q a : ℕ → ℕ} {B N : ℕ}

theorem quintic_box (h : 1≤ B) (mx : 4608*B^11≤ N)
    (box : ∀ i≤2, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
      a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5)
    (e : ∀ i<2, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))
    (f : ∀ i<2, Linked B (q i) (q (i+1))) :
    q 0^4≤192*B^6*N^5 := by
  obtain ⟨pp,_,_,_,_,_,lx,sz⟩ := box 0 (by decide)
  obtain ⟨qp,yp,_,_,ny,qp',yp',_⟩ := box 1 (by decide)
  have big : 2< N := by
    have z := Nat.le_self_pow (a:=B) (by decide : 11≠0)
    omega
  have yo := Nat.odd_iff.mpr (yp.eq_two_or_odd.resolve_left (by omega))
  have qo := Nat.odd_iff.mpr (qp.eq_two_or_odd.resolve_left (by omega))
  exact height_box h mx lx sz pp.pos qp.pos yo qo (by omega)
    (e 0 (by decide)) (e 1 (by decide)) (f 0 (by decide)) (f 1 (by decide))

#print axioms quintic_box
end
end SigmaRatio
