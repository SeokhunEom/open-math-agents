import Mathlib

/-! Integer cubics in the moving variable q. We add q to the other factor to cancel the constant term of the stationary equation. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.atZ (U : Cubic) (x : ℤ) := U.a*x^3 + U.b*x^2 + U.c*x + U.d

def Cubic.scale (t : ℤ) (U : Cubic) : Cubic := ⟨t*U.a,t*U.b,t*U.c,t*U.d⟩

def phi (x : ℤ) := x^2+x+1

def f (U : Cubic) (h : ℤ) := U.d-h*U.c+h^2*U.b-h^3*U.a
def g (U : Cubic) (h : ℤ) := U.c-2*h*U.b+3*h^2*U.a

def leadB (U : Cubic) (h : ℤ) := U.a+U.b-5*h*U.a
def leadC (U : Cubic) (h : ℤ) :=
  U.a+U.b+U.c-4*h*(U.a+U.b)+10*h^2*U.a
def leadD (U : Cubic) (h : ℤ) :=
  U.b+U.c+U.d-3*h*(U.a+U.b+U.c)+6*h^2*(U.a+U.b)-10*h^3*U.a

structure Link (U V : Cubic) (h : ℤ) : Prop where
  a : V.a=U.a
  b : V.b=leadB U h
  c : V.c=leadC U h
  e : 3*phi (-h)*f U h+(V.d-leadD U h)*h^2=0
  l : phi (-h)*g U h+(1-2*h)*f U h-(V.d-leadD U h)*h=0

def Tip (U : Cubic) (h : ℤ) :=
  h*phi (-h)*g U h+(h*(1-2*h)+3*phi (-h))*f U h=0

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

lemma Cubic.eval_scale (U : Cubic) (t x : ℤ) :
    (U.scale t).atZ x=t*U.atZ x := by
  simp only [scale,atZ]
  ring

lemma Link.tip (e : Link U V h) : Tip U h := by
  unfold Tip
  linear_combination e.e+h*e.l

lemma Link.cancel (e : Link (U.scale t) (V.scale t) h) (ne : t≠0) : Link U V h := by
  obtain ⟨ea,eb,ec,ee,el⟩ := e
  simp only [Cubic.scale,leadB,leadC,leadD,f,g] at ea eb ec ee el
  constructor
  · exact mul_left_cancel₀ ne ea
  · apply mul_left_cancel₀ ne
    unfold leadB
    linear_combination eb
  · apply mul_left_cancel₀ ne
    unfold leadC
    linear_combination ec
  · apply mul_left_cancel₀ ne
    unfold leadD f
    linear_combination ee
  · apply mul_left_cancel₀ ne
    unfold leadD f g
    linear_combination el

lemma Tip.cancel (e : Tip (U.scale t) h) (ne : t≠0) : Tip U h := by
  unfold Tip f g at *
  simp only [Cubic.scale] at e
  apply mul_left_cancel₀ ne
  linear_combination e

#print axioms Link.tip
#print axioms Link.cancel
#print axioms Tip.cancel
end
end SigmaOffset

/-! Reduction modulo two of the two lowest coefficients and of the three leading coefficients. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

lemma even_zero (e : Even h) : (h : ZMod 2)=0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
  exact e.two_dvd

lemma Tip.last (e : Tip U h) (v : Even h) : (U.d : ZMod 2)=0 := by
  have r := congrArg (fun n : ℤ => (n : ZMod 2)) e
  have t : (3 : ZMod 2)=1 := by decide
  simpa [phi,g,f,even_zero v,t] using r

structure Shadow (U V : Cubic) : Prop where
  a : (V.a : ZMod 2)=U.a
  b : (V.b : ZMod 2)=U.a+U.b
  c : (V.c : ZMod 2)=U.a+U.b+U.c
  first : (U.c : ZMod 2)=0
  last : (U.d : ZMod 2)=0

lemma Link.shadow (e : Link U V h) (v : Even h) : Shadow U V := by
  have z := e.tip.last v
  refine ⟨congrArg _ e.a,?_,?_,?_,z⟩
  · rw [e.b]
    simp [leadB,even_zero v]
  · rw [e.c]
    simp [leadC,even_zero v]
  have r := congrArg (fun n : ℤ => (n : ZMod 2)) e.l
  simpa [phi,f,g,even_zero v,z] using r

def Null (U : Cubic) := (U.a : ZMod 2)=0 ∧ (U.b : ZMod 2)=0 ∧
  (U.c : ZMod 2)=0 ∧ (U.d : ZMod 2)=0

lemma Shadow.next (e : Shadow U V) (s : Null U) (z : (V.d : ZMod 2)=0) : Null V := by
  simp [Null,e.a,e.b,e.c,s.1,s.2.1,s.2.2.1,z]

lemma initial (e : Shadow U V) (f : Shadow V W) (g : Shadow W J) : Null U := by
  have a := e.c
  have b := f.c
  rw [e.first,f.first,add_zero] at a
  rw [f.first,g.first,e.a,e.b,←a,add_zero,add_zero] at b
  rw [←b,zero_add] at a
  exact ⟨b.symm,a.symm,e.first,e.last⟩

lemma Null.half (n : Null U) : ∃ u : Cubic, U=u.scale 2 := by
  have split (x : ℤ) (e : (x : ZMod 2)=0) : 2∣x :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).mp e
  obtain ⟨a,ha⟩ := split U.a n.1
  obtain ⟨b,hb⟩ := split U.b n.2.1
  obtain ⟨c,hc⟩ := split U.c n.2.2.1
  obtain ⟨d,hd⟩ := split U.d n.2.2.2
  exact ⟨⟨a,b,c,d⟩,by rw [←show Cubic.mk U.a U.b U.c U.d=U from rfl,ha,hb,hc,hd];rfl⟩

#print axioms Tip.last
#print axioms Link.shadow
#print axioms initial
#print axioms Null.half
end
end SigmaOffset

/-! Three full links and the terminal double-root equation force the first cubic to vanish. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

theorem vanishes (p : Link U V h) (q : Link V W k) (r : Link W J s) (e : Tip J t)
    (a : Even h) (b : Even k) (c : Even s) (d : Even t) (x : ℤ) : U.atZ x=0 := by
  by_contra ne
  generalize hn : (U.atZ x).natAbs=n
  induction n using Nat.strong_induction_on generalizing U V W J with
  | h n ih =>
    have l := p.shadow a
    have o := q.shadow b
    have i := r.shadow c
    have u := initial l o i
    have v := l.next u o.last
    have w := o.next v i.last
    have j := i.next w (e.last d)
    obtain ⟨U',rfl⟩ := u.half
    obtain ⟨V',rfl⟩ := v.half
    obtain ⟨W',rfl⟩ := w.half
    obtain ⟨J',rfl⟩ := j.half
    rw [Cubic.eval_scale] at ne hn
    have pos := Int.natAbs_pos.mpr (right_ne_zero_of_mul ne)
    rw [Int.natAbs_mul,show (2 : ℤ).natAbs=2 by decide] at hn
    exact ih (U'.atZ x).natAbs (by omega) (p.cancel (by decide)) (q.cancel (by decide))
      (r.cancel (by decide)) (e.cancel (by decide)) (right_ne_zero_of_mul ne) rfl

#print axioms vanishes
end
end SigmaOffset

/-! Lifting a linear remainder through a quadratic multiplier without introducing rational coefficients. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

def kap (h : ℤ) := phi (-h)
def jet (h : ℤ) := 1-2*h
def den (h : ℤ) := kap h^2

lemma den_pos (h : ℤ) : 0< den h := by
  have hp : 0< kap h := by
    unfold kap phi
    nlinarith [sq_nonneg (2*h-1)]
  exact pow_pos hp _

def rem0 (h c : ℤ) := kap h*c
def rem1 (h c d : ℤ) := kap h*d-jet h*c

lemma divide_square {c d u : ℤ}
    (e : phi (y-h)*x = c+d*y+u*y^2) :
    ∃ v : ℤ, den h*x=rem0 h c+rem1 h c d*y+v*y^2 := by
  refine ⟨(kap h-jet h*y)*u-jet h*d-(kap h-jet h^2-jet h*y)*x,?_⟩
  unfold den rem0 rem1 kap jet phi
  unfold phi at e
  linear_combination ((-h)^2+(-h)+1-(1-2*h)*y)*e

def low (h : ℤ) := rem0 h (-h^3)
def high (h : ℤ) := rem1 h (-h^3) (3*h^2)
def rest (h : ℤ) := low h+jet h*high h+3*h*den h

def Walk (x y w v : ℤ) := v*y^2=phi x*w+y^3-x^3

lemma walk_of {a b : ℤ} (e : b*y^2+1=(a+1)*(x^2+x+1)) :
    Walk x y (a+x) (b+y) := by
  unfold Walk phi
  linear_combination e

lemma first {w v : ℤ} (e : Walk x y w v) (sh : y=x+h) :
    ∃ u : ℤ, den h*w=low h+high h*y+u*y^2 := by
  apply divide_square (u:=v-3*h)
  rw [show y-h=x by omega]
  unfold Walk at e
  subst y
  linear_combination -e

lemma second {u v w : ℤ} (e : Walk x y w v) (sh : y=x+h) (p : y≠0)
    (r : den h*w=low h+high h*y+u*y^2) :
    den h*v=phi x*u+rest h+high h*y := by
  apply mul_right_cancel₀ (pow_ne_zero 2 p)
  unfold Walk at e
  subst y
  unfold rest low high rem0 rem1 den kap jet phi at *
  linear_combination ((-h)^2+(-h)+1)^2*e + (x^2+x+1)*r

#print axioms divide_square
#print axioms walk_of
#print axioms first
#print axioms second
end
end SigmaOffset

/-! A pair of successive transitions gives an integer cubic modulo the product of two squares. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

def base0 (h k : ℤ) := den h*low k-den k*(rest h-k*high h)
def base1 (h k : ℤ) := den h*high k-den k*high h
def next0 (h k : ℤ) := rem0 (h+k) (base0 h k)
def next1 (h k : ℤ) := rem1 (h+k) (base0 h k) (base1 h k)
def add0 (h k : ℤ) := next0 h k+next1 h k*(h+k)
def pad (h k : ℤ) := den (h+k)*den k
def weight (h k : ℤ) := pad h k*den h

lemma weight_pos (h k : ℤ) : 0< weight h k :=
  mul_pos (mul_pos (den_pos _) (den_pos _)) (den_pos _)

def cubic (h k : ℤ) : Cubic := ⟨next1 h k,add0 h k+2*h*next1 h k,
  2*h*add0 h k+h^2*next1 h k+pad h k*high h,
  h^2*add0 h k+pad h k*(low h+h*high h)⟩

lemma right_part {u v w : ℤ} (sh : y=x+h) (sk : z=y+k)
    (e : den h*v=phi x*u+rest h+high h*y) (a : Walk y z v w) :
    ∃ l, pad h k*u=next0 h k+next1 h k*z+l*z^2 := by
  obtain ⟨b,g⟩ := first a sk
  unfold next0 next1 pad
  rw [mul_assoc]
  apply divide_square (u:=den h*b)
  rw [show z-(h+k)=x by omega]
  unfold base0 base1
  subst z
  linear_combination den h*g - den k*e

lemma pair {v w r : ℤ} (sh : y=x+h) (sk : z=y+k) (p : y≠0)
    (a : Walk x y w v) (b : Walk y z v r) :
    ∃ l, weight h k*w=(cubic h k).atZ x+l*y^2*z^2 := by
  obtain ⟨u,e⟩ := first a sh
  obtain ⟨l,d⟩ := right_part sh sk (second a sh p e) b
  refine ⟨l,?_⟩
  unfold weight Cubic.atZ cubic add0
  subst z y
  linear_combination pad h k*e + (x+h)^2*d

#print axioms weight_pos
#print axioms right_part
#print axioms pair
end
end SigmaOffset

/-! Exact propagation of a cubic to the next row once the two low coefficients are smaller than the next base. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}

def advance (U : Cubic) (m h : ℤ) : Cubic :=
  ⟨U.a,leadB U h,leadC U h,leadD U h+3*m*h⟩

def error0 (U : Cubic) (m h : ℤ) := phi (-h)*f U h+m*h^3
def error1 (U : Cubic) (m h : ℤ) := phi (-h)*g U h+(1-2*h)*f U h-3*m*h^2

lemma propagate (U : Cubic) (m : ℤ) (s : y=x+h) :
    phi x*U.atZ x+m*(y^3-x^3) =
    (advance U m h).atZ y*y^2+error1 U m h*y+error0 U m h := by
  subst y
  simp only [Cubic.atZ,advance,leadB,leadC,leadD,error0,error1,phi,f,g]
  ring

lemma abs_zero {x y : ℤ} (a : x∣y) (b : |y|< x) : y=0 := by
  obtain ⟨t,rfl⟩ := a
  by_contra ne
  have h : 1≤|t| := by have := abs_pos.mpr (right_ne_zero_of_mul ne);omega
  rw [abs_mul] at b
  exact b.not_ge ((le_abs_self _).trans (by simpa using mul_le_mul_of_nonneg_left h (abs_nonneg x)))

lemma recover (a : z*y^2=t*y+r) (b : |t|< y) (c : |r|< y) : z=0 ∧ t=0 ∧ r=0 := by
  have e : r=0 := abs_zero ⟨z*y-t,by linear_combination -a⟩ c
  have p : y≠0 := ne_of_gt ((abs_nonneg _).trans_lt b)
  have f : t=y*z := by
    apply mul_right_cancel₀ p
    linear_combination -a-e
  have l : t=0 := abs_zero ⟨z,f⟩ b
  exact ⟨(mul_eq_zero.mp (f.symm.trans l)).resolve_left p,l,e⟩

lemma carry {v w : ℤ} (s : y=x+h) (e : Walk x y w v)
    (eq : m*w=U.atZ x) (a : |error0 U m h|< y) (b : |error1 U m h|< y) :
    m*v=(advance U m h).atZ y ∧ Link U (advance U m h) h := by
  have d : (m*v-(advance U m h).atZ y)*y^2=error1 U m h*y+error0 U m h := by
    unfold Walk at e
    linear_combination m*e + phi x*eq + propagate U m s
  obtain ⟨c,z,t⟩ := recover d b a
  refine ⟨sub_eq_zero.mp c,⟨rfl,rfl,rfl,?_,?_⟩⟩
  · simp only [advance]
    unfold error0 at t
    linear_combination 3*t
  simp only [advance]
  unfold error1 at z
  linear_combination z

#print axioms propagate
#print axioms abs_zero
#print axioms recover
#print axioms carry
end
end SigmaOffset

/-! Degree bounds that retain an explicit majorant for each coefficient. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

def Size (R : ℤ) (i a : ℕ) (x : ℤ) : Prop := |x| ≤ (a : ℤ)*R^i

structure Sized (R : ℤ) (a : ℕ) (U : Cubic) : Prop where
  a0 : Size R 10 a U.a
  b0 : Size R 11 a U.b
  c0 : Size R 12 a U.c
  d0 : Size R 13 a U.d

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}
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

#print axioms Size.raise
#print axioms Size.add
#print axioms Size.mul
#print axioms Size.pow
end
end SigmaOffset

/-! The common multiplier has degree at most twelve in the offsets. The constant term of the starting cubic has degree at most thirteen. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}
variable {R : ℤ} {a b i j : ℕ} [Fact (1≤ R)]

lemma costs (l : |h|≤ R) : Size R 4 9 (den h) ∧ Size R 5 3 (low h) ∧
    Size R 4 12 (high h) ∧ Size R 5 66 (rest h) := by
  have p := small l
  have one : Size R 0 1 1 := fixed 1
  have two : Size R 0 2 2 := fixed 2
  have three : Size R 0 3 3 := fixed 3
  have k : Size R 2 3 (kap h) := ((p.neg.pow 2).add p.neg).add one
  have j : Size R 1 3 (jet h) := one.sub (two.mul p)
  have a : Size R 4 9 (den h) := k.pow 2
  have b : Size R 5 3 (low h) := k.mul (p.pow 3).neg
  have c : Size R 4 12 (high h) :=
    (k.mul (three.mul (p.pow 2))).sub (j.mul (p.pow 3).neg)
  exact ⟨a,b,c,(b.add (j.mul c)).add ((three.mul p).mul a)⟩

theorem bounds (sh : |h|≤ R) (sk : |k|≤ R) :
    Size R 12 3969 (weight h k) ∧ Sized R 50000 (cubic h k) := by
  obtain ⟨a,b,c,d⟩ := costs sh
  obtain ⟨a',b',c',_⟩ := costs sk
  have p := small sh
  have q := small sk
  have one : Size R 0 1 1 := fixed 1
  have two : Size R 0 2 2 := fixed 2
  have r := p.add q
  have t : Size R 2 7 (kap (h+k)) := ((r.neg.pow 2).add r.neg).add one
  have j : Size R 1 5 (jet (h+k)) := one.sub (two.mul r)
  have y : Size R 9 729 (base0 h k) := (a.mul b').sub (a'.mul (d.sub (q.mul c)))
  have z : Size R 8 216 (base1 h k) := (a.mul c').sub (a'.mul c)
  have v : Size R 11 5103 (next0 h k) := t.mul y
  have w : Size R 10 5157 (next1 h k) := (t.mul z).sub (j.mul y)
  have f : Size R 11 15417 (add0 h k) := v.add (w.mul r)
  have l : Size R 8 441 (pad h k) := (t.pow 2).mul a'
  refine ⟨l.mul a,?_⟩
  constructor
  · exact w.raise le_rfl (by decide)
  · exact (f.add ((two.mul p).mul w)).raise le_rfl (by decide)
  · exact ((((two.mul p).mul f).add ((p.pow 2).mul w)).add (l.mul c)).raise le_rfl (by decide)
  exact (((p.pow 2).mul f).add (l.mul (b.add (p.mul c)))).raise le_rfl (by decide)

#print axioms costs
#print axioms bounds
end
end SigmaOffset

/-! Weighted coefficient sizes are stable under a shift. The constant error costs degree fifteen and the linear error costs degree fourteen. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}
variable {R : ℤ} {a b i j : ℕ} [Fact (1≤ R)]

theorem iterate (l : |h|≤ R) (t : Size R 12 a m) (u : Sized R a U) :
    Size R 15 (40*a) (error0 U m h) ∧ Size R 14 (40*a) (error1 U m h) ∧
    Size R 12 (40*a) m ∧ Sized R (40*a) (advance U m h) := by
  have p := small l
  obtain ⟨a0,b0,c0,d0⟩ := u
  have one : Size R 0 1 1 := fixed 1
  have two : Size R 0 2 2 := fixed 2
  have three : Size R 0 3 3 := fixed 3
  have four : Size R 0 4 4 := fixed 4
  have five : Size R 0 5 5 := fixed 5
  have six : Size R 0 6 6 := fixed 6
  have ten : Size R 0 10 10 := fixed 10
  have k : Size R 2 3 (phi (-h)) := ((p.neg.pow 2).add p.neg).add one
  have j : Size R 1 3 (1-2*h) := one.sub (two.mul p)
  have ef : Size R 13 (4*a) (f U h) :=
    (((d0.sub (p.mul c0)).add ((p.pow 2).mul b0)).sub ((p.pow 3).mul a0)).raise le_rfl (by omega)
  have eg : Size R 12 (6*a) (g U h) :=
    ((c0.sub ((two.mul p).mul b0)).add ((three.mul (p.pow 2)).mul a0)).raise le_rfl (by omega)
  have tm := three.mul t
  refine ⟨((k.mul ef).add (t.mul (p.pow 3))).raise le_rfl (by omega),
    (((k.mul eg).add (j.mul ef)).sub (tm.mul (p.pow 2))).raise le_rfl (by omega),
    t.raise le_rfl (by omega),?_⟩
  have ab := a0.add b0
  have abc := ab.add c0
  constructor
  · exact a0.raise le_rfl (by omega)
  · exact (ab.sub ((five.mul p).mul a0)).raise le_rfl (by omega)
  · exact ((abc.sub ((four.mul p).mul ab)).add ((ten.mul (p.pow 2)).mul a0)).raise le_rfl (by omega)
  have lo := (b0.add c0).add d0
  have middle := (lo.sub ((three.mul p).mul abc)).add ((six.mul (p.pow 2)).mul ab)
  exact ((middle.sub ((ten.mul (p.pow 3)).mul a0)).add (tm.mul p)).raise le_rfl (by omega)

#print axioms iterate
end
end SigmaOffset

/-! The fourth-order divisor dominates the starting value and the cubic when the gaps are small. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}
variable {R : ℤ} {a b i j : ℕ} [Fact (1≤ R)]

lemma estimate_term (p : Size R (10+i) 50000 z) (r : R≤ x) (e : i+j=3) :
    |z*x^j|≤50000*R^10*x^3 := by
  have px := (rpos R).le.trans r
  rw [abs_mul,abs_pow,abs_of_nonneg px,←e,pow_add x,←mul_assoc _ (x^i)]
  have h : |z|≤50000*R^10*x^i := by
    unfold Size at p
    rw [pow_add,←mul_assoc] at p
    norm_num only [Nat.cast_ofNat] at p
    exact p.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpos R).le r i) (by positivity))
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma estimate_cubic (u : Sized R 50000 U) (r : R≤ x) :
    |U.atZ x|≤200000*R^10*x^3 := by
  have a := estimate_term (i:=0) (j:=3) u.a0 r rfl
  have b := estimate_term (i:=1) (j:=2) u.b0 r rfl
  have c := estimate_term (i:=2) (j:=1) u.c0 r rfl
  have d := estimate_term (i:=3) (j:=0) u.d0 r rfl
  rw [pow_one] at c
  rw [pow_zero,mul_one] at d
  unfold Cubic.atZ
  refine (abs_add_le ..).trans ?_
  refine (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add a b)) c)) d).trans ?_
  exact le_of_eq (by ring)

omit [Fact (1≤ R)] in
lemma fourth (px : 0< x) (a : x≤2*y) (b : x≤2*z) : x^4≤16*(y^2*z^2) := by
  have u := pow_le_pow_left₀ px.le a 2
  have v := pow_le_pow_left₀ px.le b 2
  have e := mul_le_mul u v (sq_nonneg _) (sq_nonneg _)
  calc
    x^4=x^2*x^2 := by ring
    _ ≤ (2*y)^2*(2*z)^2 := e
    _ = 16*(y^2*z^2) := by ring

lemma lock {v w t : ℤ} (e : Walk x y w v) (f : Walk y z v t)
    (sh : y=x+h) (sk : z=y+k) (a : |h|≤ R) (b : |k|≤ R) (p : 0< w)
    (huge : 10000000*R^10< x) (thin : 128000*R^12*w< x^4) :
    weight h k*w=(cubic h k).atZ x := by
  have pr := rpos R
  have low : R≤ R^10 := by
    simpa using pow_le_pow_right₀ (a:=R) Fact.out (by decide : 1≤10)
  have px : 0< x := by omega
  have large := fourth px (y:=y) (z:=z) (by rw [abs_le] at a;omega)
    (by rw [abs_le] at a b;omega)
  obtain ⟨l,g⟩ := pair sh sk (by rw [abs_le] at a;omega) e f
  obtain ⟨m,u⟩ := bounds a b
  have r := estimate_cubic u (by omega : R≤ x)
  have dm : |weight h k*w|≤3969*R^12*w := by
    rw [abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_right m p.le
  have zero : weight h k*w-(cubic h k).atZ x=0 := by
    apply abs_zero (x:=y^2*z^2)
    · exact ⟨l,by linear_combination g⟩
    refine (abs_sub ..).trans_lt ?_
    have s1 := mul_lt_mul_of_pos_right huge (pow_pos px 3)
    have s2 : 0< R^12*w := by positivity
    have s3 : 0< R^10*x^3 := by positivity
    linarith only [large,r,dm,thin,s1,s2,s3]
  exact sub_eq_zero.mp zero

#print axioms estimate_cubic
#print axioms fourth
#print axioms lock
end
end SigmaOffset

/-! The first four even shifts suffice. The other factor need only satisfy one starting size inequality. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {h k s t r m n x y z : ℤ} {U V W J : Cubic}
variable {R : ℤ} {a b i j : ℕ} [Fact (1≤ R)]
variable {q w : ℕ → ℤ}

structure Segment (q w : ℕ → ℤ) (R : ℤ) : Prop where
  step : ∀ i<4, Walk (q i) (q (i+1)) (w i) (w (i+1))
  shift : ∀ i<4, |q (i+1)-q i|≤ R
  even : ∀ i<4, Even (q (i+1)-q i)

lemma Segment.big (p : Segment q w R) (huge : (6*R)^15< q 0) (i : ℕ) (hi : i≤4) :
    128000000000*R^15< q i := by
  have hp := rpos R
  have le : R≤ R^15 := by
    simpa using pow_le_pow_right₀ (a:=R) Fact.out (by decide : 1≤15)
  rw [mul_pow] at huge
  have a := (abs_le.mp (p.shift 0 (by decide))).1
  have b := (abs_le.mp (p.shift 1 (by decide))).1
  have c := (abs_le.mp (p.shift 2 (by decide))).1
  have d := (abs_le.mp (p.shift 3 (by decide))).1
  interval_cases i <;> norm_num at * <;> omega

lemma Segment.forward (p : Segment q w R) (huge : (6*R)^15< q 0)
    (i : ℕ) (hi : i<4) (le : a≤3200000000)
    (eq : m*w i=U.atZ (q i)) (sm : Size R 12 a m) (su : Sized R a U) :
    ∃ V, Link U V (q (i+1)-q i) ∧ m*w (i+1)=V.atZ (q (i+1)) ∧
      Size R 12 (40*a) m ∧ Sized R (40*a) V := by
  obtain ⟨a0,a1,b,c⟩ := iterate (p.shift i hi) sm su
  have bd := p.big huge (i+1) hi
  have r : 40*a≤128000000000 := by omega
  have j := (a0.raise le_rfl r).trans_lt bd
  have k := (a1.raise (by decide : 14≤15) r).trans_lt bd
  obtain ⟨z,e⟩ := carry (by omega) (p.step i hi) eq j k
  exact ⟨_,e,z,b,c⟩

theorem Segment.alternative (p : Segment q w R) (pos : 0< w 0) :
    q 0≤(6*R)^15 ∨ q 0^4≤128000*R^12*w 0 := by
  by_contra! contra
  obtain ⟨huge,thin⟩ := contra
  have hp := rpos R
  have e := p.big huge 0 (by decide)
  have l := pow_le_pow_right₀ (a:=R) Fact.out (by decide : 10≤15)
  have l' : 0< R^10 := by positivity
  have z := lock (p.step 0 (by decide)) (p.step 1 (by decide)) (by omega)
    (by change q 2=q 1+(q 2-q 1);ring)
    (p.shift 0 (by decide)) (p.shift 1 (by decide)) pos (by omega) thin
  obtain ⟨a,b⟩ := bounds (p.shift 0 (by decide)) (p.shift 1 (by decide))
  obtain ⟨V,u,f,g,h⟩ := p.forward huge 0 (by decide) (a:=50000) (by decide) z
    (a.raise le_rfl (by decide)) b
  obtain ⟨W,v,j,k,t⟩ := p.forward huge 1 (by decide) (by decide) f g h
  obtain ⟨J,o,l,m,n⟩ := p.forward huge 2 (by decide) (by decide) j k t
  obtain ⟨_,r,_⟩ := p.forward huge 3 (by decide) (by decide) l m n
  have zero := vanishes u v o r.tip (p.even 0 (by decide)) (p.even 1 (by decide))
    (p.even 2 (by decide)) (p.even 3 (by decide)) (q 0)
  exact (mul_pos (weight_pos ..) pos).ne' (z.trans zero)

#print axioms Segment.big
#print axioms Segment.forward
#print axioms Segment.alternative
end
end SigmaOffset

/-! A bound with no primality assumption. The initial cofactor is unrestricted in the first alternative. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {q a : ℕ → ℕ} {R : ℕ}

structure Window (a q : ℕ → ℕ) (R : ℕ) : Prop where
  start : 0< q 0
  row : ∀ i<4, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)
  shift : ∀ i<4, |(q (i+1):ℤ)-q i|≤ R
  odd : ∀ i≤4, Odd (q i)

theorem Window.dichotomy (p : Window a q R) (r : 1≤ R) :
    q 0≤(6*R)^15 ∨ q 0^4≤128000*R^12*(a 0+q 0) := by
  have : Fact (1≤(R:ℤ)) := ⟨by exact_mod_cast r⟩
  have b : Segment (fun i => (q i:ℤ)) (fun i => (a i:ℤ)+q i) R := by
    refine ⟨?_,p.shift,?_⟩
    · intro i hi
      apply walk_of
      exact_mod_cast p.row i hi
    intro i hi
    obtain ⟨s,e⟩ := p.odd i hi.le
    obtain ⟨t,f⟩ := p.odd (i+1) hi
    rw [e,f]
    exact ⟨(t:ℤ)-s,by push_cast;ring⟩
  have z := p.start
  have d := b.alternative (by omega)
  exact_mod_cast d

theorem Window.gap (p : Window a q R) (r : 1≤ R) (m : a 0≤ q 0^3) :
    q 0≤(6*R)^15 := by
  obtain e|e := p.dichotomy r
  · exact e
  have pos := p.start
  have u : q 0≤ q 0^3 := Nat.le_self_pow (by decide) _
  have v : q 0 * q 0^3≤256000*R^12 * q 0^3 := by
    rw [←pow_succ']
    exact e.trans ((Nat.mul_le_mul_left _ (show a 0+q 0≤2*q 0^3 by omega)).trans
      (le_of_eq (by ring)))
  have w := le_of_mul_le_mul_right v (pow_pos pos _)
  rw [mul_pow]
  exact w.trans (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right r (by decide)))

#print axioms Window.dichotomy
#print axioms Window.gap
end
end SigmaOffset

/-! Application to the quintic boxes in the second hypothesis of R2.H2.R3. Only the first size bound is used. -/

namespace SigmaOffset
noncomputable section
open Finset Function
open scoped Classical

variable {q a : ℕ → ℕ} {N R : ℕ}

theorem quintic (r : 1≤ R) (wide : (6*R)^15≤ N) (p : N< q 0)
    (sz : a 0*q 0^2≤ N^5) (od : ∀ i≤4, Odd (q i))
    (e : ∀ i<4, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) :
    ∃ i<4, (R:ℤ)< |(q (i+1):ℤ)-q i| := by
  by_contra! small
  have zp : 0< q 0 := Nat.zero_lt_of_lt p
  have window : Window a q R := ⟨zp,e,small,od⟩
  have bound : a 0≤ q 0^3 := by
    apply le_of_mul_le_mul_right _ (pow_pos zp 2)
    rw [←pow_add]
    exact sz.trans (Nat.pow_le_pow_left p.le _)
  exact p.not_ge ((window.gap r bound).trans wide)

theorem quintic_box (r : 1≤ R) (wide : (6*R)^15≤ N)
    (box : ∀ i≤4, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
      a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5)
    (e : ∀ i<4, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) :
    ∃ i<4, (R:ℤ)< |(q (i+1):ℤ)-q i| := by
  have h0 := (box 0 (by decide)).2.2.2.2.2.2
  refine quintic r wide h0.1 h0.2 ?_ e
  have big : 2< N := by
    have z := Nat.le_self_pow (a:=6*R) (by decide : 15≠0)
    omega
  intro i hi
  obtain ⟨_,pr,_,_,_,_,gt,_⟩ := box i hi
  exact Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left (by omega))

#print axioms quintic
#print axioms quintic_box
end
end SigmaOffset
