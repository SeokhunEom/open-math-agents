import SigmaRatioAll
import SigmaThreeMinAll
import SigmaCurveAll

/-! Two consecutive small rational relations determine a residue class for the quotient of the first row. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

lemma output (e : Row x y p q) (f : Ray B x y u v b)
    (h : residue u v b y p=y^2*k) :
    normF u v^2*(q+1)=outK u v b-lin u v*b^3*y+k*(x^2+x+1) := by
  let D := normF u v
  let A := lin u v
  change D^2*(p+1)-v^2*(D-A*b*y)=_ at h
  change D^2*(q+1)=D^2+b^2*(D-A^2)-A*b^3*y+k*(x^2+x+1)
  have g : v^2*(x^2+x+1)=D+A*(b*y)+(b*y)^2 := expand f
  unfold Row at e
  apply mul_right_cancel₀ (pow_ne_zero 2 f.yp.ne')
  linear_combination D^2*e+(x^2+x+1)*h+(D-A*(b*y))*g

def T0 (u v b w t : ℤ) :=
  t*normF u v^2*t^2*normF w t - normF w t^2*(t*outK u v b-lin u v*b^3*w)
def T1 (u v b w t c : ℤ) :=
  normF w t^2*lin u v*b^3*c - t*normF u v^2*t^2*lin w t*c

lemma combo (f : Ray B x y u v b) (g : Ray B y z w t c) :
    v*t*x-(u*t+b*w)=b*c*z := by
  linear_combination t*f.phi+b*g.phi

lemma comboExpand (f : Ray B x y u v b) (g : Ray B y z w t c) :
    (v*t)^2*(x^2+x+1)=normF (u*t+b*w) (v*t)+lin (u*t+b*w) (v*t)*(b*c*z)+(b*c*z)^2 := by
  rw [←combo f g]
  unfold normF lin
  ring

lemma second (e : Row x y p q) (f : Ray B x y u v b)
    (e' : Row y z q r) (g : Ray B y z w t c)
    (h : residue u v b y p=y^2*k) :
    z^2 ∣ normF w t^2*t*k*(x^2+x+1)-(T0 u v b w t+T1 u v b w t c*z) := by
  obtain ⟨k',h'⟩ := e'.dvd g
  have o := output e f h
  refine ⟨t*normF u v^2*k',?_⟩
  unfold residue at h'
  unfold T0 T1
  linear_combination -(normF w t^2*t)*o+(t*normF u v^2)*h'+normF w t^2*lin u v*b^3*g.phi

#print axioms output
#print axioms combo
#print axioms comboExpand
#print axioms second
end
end SigmaRays

/-! Invert the quadratic factor to first order at the third base, without dividing by a residue. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

lemma linearResidue {a F V J Z W U T : ℤ}
    (h : z^2 ∣ a*k*F-(U+T*z))
    (g : V*F=J+Z*z+W*z^2) :
    z^2 ∣ a*J^2*k-(V*J*U+V*(J*T-Z*U)*z) := by
  obtain ⟨d,h⟩ := h
  refine ⟨V*((J-Z*z)*d-Z*T)+a*k*(Z^2-W*(J-Z*z)),?_⟩
  linear_combination V*(J-Z*z)*h-a*k*(J-Z*z)*g

def J (u v b w t : ℤ) := normF (u*t+b*w) (v*t)
def Z (u v b w t c : ℤ) := lin (u*t+b*w) (v*t)*(b*c)
def den (u v b w t : ℤ) := normF w t^2*t*J u v b w t^2
def off (u v b w t : ℤ) := (v*t)^2*J u v b w t*T0 u v b w t
def slope (u v b w t c : ℤ) :=
  (v*t)^2*(J u v b w t*T1 u v b w t c-Z u v b w t c*T0 u v b w t)

lemma congruence (e : Row x y p q) (f : Ray B x y u v b)
    (e' : Row y z q r) (g : Ray B y z w t c)
    (h : residue u v b y p=y^2*k) :
    z^2 ∣ den u v b w t*k-(off u v b w t+slope u v b w t c*z) := by
  apply linearResidue (W:=(b*c)^2) (second e f e' g h)
  unfold J Z
  linear_combination comboExpand f g

lemma den_pos (hv : 0< v) (ht : 0< t) (u b w : ℤ) : 0< den u v b w t := by
  have h := positive ht w
  have j : 0< J u v b w t := positive (mul_pos hv ht) _
  unfold den
  positivity

#print axioms linearResidue
#print axioms congruence
#print axioms den_pos
end
end SigmaRays

/-! Uniform heights for the reconstructed quotient. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

variable [Fact (1≤ B)]

lemma height (f : Ray B x y u v b) (g : Ray B y z w t c) :
    Size B 13 441 (den u v b w t) ∧
    Size B 17 1701 (off u v b w t) ∧
    Size B 17 1593 (slope u v b w t c) := by
  have a : Size B 2 2 (u*t+b*w) := (f.us.mul g.vs).add (f.bs.mul g.us)
  have d := f.vs.mul g.vs
  have j : Size B 4 7 (J u v b w t) := ((a.pow 2).add (a.mul d)).add (d.pow 2)
  have l : Size B 4 5 (Z u v b w t c) := (((fixed 2).mul a).add d).mul (f.bs.mul g.bs)
  have i := (g.vs.mul (f.ds.pow 2)).mul (g.vs.pow 2)
  have o := f.ls.mul (f.bs.pow 3)
  have e : Size B 9 243 (T0 u v b w t) :=
    (i.mul g.ds).sub ((g.ds.pow 2).mul ((g.vs.mul f.ks).sub (o.mul g.us)))
  have a1 : Size B 9 54 (T1 u v b w t c) :=
    ((((g.ds.pow 2).mul f.ls).mul (f.bs.pow 3)).mul g.bs).sub ((i.mul g.ls).mul g.bs)
  exact ⟨((g.ds.pow 2).mul g.vs).mul (j.pow 2),((d.pow 2).mul j).mul e,
    (d.pow 2).mul ((j.mul a1).sub (l.mul e))⟩

lemma quotient (f : Ray B x y u v b) (h : residue u v b y p=y^2*k)
    (pp : 0≤ p) (zp : 0< z) (n : p≤ y^2*z) : |k| ≤ 27*B^4*z := by
  have a : 1≤ y := f.yp
  have d : y≤ y^2*z := by
    apply (le_self_pow₀ a (by decide : 2≠0)).trans
    exact le_mul_of_one_le_right (sq_nonneg _) zp
  have b := f.res_abs pp
  have cp := rpos B
  rw [h,abs_mul,abs_of_nonneg (sq_nonneg y)] at b
  apply le_of_mul_le_mul_left _ (pow_pos f.yp 2)
  calc
    _ ≤ _ := b
    _ ≤ 12*B^4*(y^2*z+y^2*z)+3*B^4*(y^2*z) := by gcongr; omega
    _ = _ := by ring

#print axioms height
#print axioms quotient
end
end SigmaRays

/-! The residue class supplies a genuine affine formula for the quotient. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

lemma sharp (e : Row x y p q) (f : Ray B x y u v b)
    (e' : Row y z q r) (g : Ray B y z w t c)
    (h : residue u v b y p=y^2*k)
    (pp : 0≤ p) (n : p≤ y^2*z) (hb : 2≤ B) (hz : B^32< z) :
    den u v b w t*k = off u v b w t+slope u v b w t c*z := by
  have : Fact (1≤ B) := ⟨by omega⟩
  have zp := g.yp
  have a : |k|≤27*B^4*z := quotient f h pp zp n
  obtain ⟨d,o,l⟩ := height f g
  change |den u v b w t|≤441*B^13 at d
  change |off u v b w t|≤1701*B^17 at o
  change |slope u v b w t c|≤1593*B^17 at l
  have z1 : 1≤ z := zp
  have high : 15201 * B^17 ≤ B^32 := by
    rw [show (32:ℕ)=15+17 by decide,pow_add]
    gcongr
    exact le_trans (by norm_num : (15201:ℤ)≤2^15) (by gcongr)
  apply sub_eq_zero.mp
  apply abs_zero (congruence e f e' g h)
  apply (abs_sub ..).trans_lt
  rw [abs_mul]
  calc
    _ ≤ 441*B^13*(27*B^4*z)+(1701*B^17*z+1593*B^17*z) := by
      apply add_le_add (mul_le_mul d a (abs_nonneg _) (by positivity))
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos zp]
      exact add_le_add (o.trans (le_mul_of_one_le_right (by positivity) z1))
        (mul_le_mul_of_nonneg_right l zp.le)
    _ = 15201*B^17*z := by ring
    _ < z^2 := by rw [sq];exact mul_lt_mul_of_pos_right (high.trans_lt hz) zp

#print axioms sharp
end
end SigmaRays

/-! A rational cubic for the first cofactor with coefficients determined by two links. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

structure Chart where
  d : ℤ
  a₀ : ℤ
  a₁ : ℤ
  a₂ : ℤ
  a₃ : ℤ

def Chart.num (A : Chart) (x : ℤ) := A.a₀+A.a₁*x+A.a₂*x^2+A.a₃*x^3

def Chart.Fits (A : Chart) (x p : ℤ) := A.num x=A.d*p

structure Chart.Small (A : Chart) (H : ℤ) : Prop where
  dp : 0< A.d
  db : A.d≤ H
  b0 : |A.a₀|≤ H
  b1 : |A.a₁|≤ H
  b2 : |A.a₂|≤ H
  b3 : |A.a₃|≤ H

def cubic (u v L R S : ℤ) : Chart where
  d := L*normF u v^2
  a₀ := L*(v^2*(normF u v+lin u v*u)-normF u v^2)+R*u^2
  a₁ := S*u^2-2*R*v*u-L*lin u v*v^3
  a₂ := R*v^2-2*S*v*u
  a₃ := S*v^2

lemma cubic_fit {L R S : ℤ} (f : Ray B x y u v b)
    (e : residue u v b y p=y^2*k) (l : L*k=b^2*(R+S*x)) :
    (cubic u v L R S).Fits x p := by
  unfold Chart.Fits Chart.num
  dsimp only [cubic]
  unfold residue at e
  linear_combination -L*e-y^2*l+
    ((R+S*x)*(v*x-u+b*y)-L*v^2*lin u v)*f.phi

def chart (u v b w t c : ℤ) :=
  cubic u v (den u v b w t*b^2*(b*c))
    (b*c*off u v b w t-slope u v b w t c*(u*t+b*w))
    (slope u v b w t c*(v*t))

lemma chart_fit (e : Row x y p q) (f : Ray B x y u v b)
    (e' : Row y z q r) (g : Ray B y z w t c)
    (pp : 0≤ p) (n : p≤ y^2*z) (hb : 2≤ B) (hz : B^32< z) :
    (chart u v b w t c).Fits x p := by
  obtain ⟨k,h⟩ := e.dvd f
  have a := sharp e f e' g h pp n hb hz
  apply cubic_fit f h
  linear_combination b^2*(b*c)*a-b^2*slope u v b w t c*combo f g

#print axioms cubic_fit
#print axioms chart_fit
end
end SigmaRays

/-! Explicit heights for all four coefficients and the common denominator. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

lemma absorb {m : ℕ} (s : Size B 21 m p) (a : m≤32768) (hb : 2≤ B) : |p|≤ B^36 := by
  apply le_trans s
  rw [show (36:ℕ)=15+21 by decide,pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact le_trans (by norm_num;omega : (m:ℤ)≤2^15) (by gcongr)

theorem chart_small (f : Ray B x y u v b) (g : Ray B y z w t c) (hb : 2≤ B) :
    (chart u v b w t c).Small (B^36) := by
  have : Fact (1≤ B) := ⟨by omega⟩
  obtain ⟨dh,oh,sh⟩ := height f g
  have l : Size B 17 441 (den u v b w t*b^2*(b*c)) :=
    (dh.mul (f.bs.pow 2)).mul (f.bs.mul g.bs)
  have r0 : Size B 19 4887 (b*c*off u v b w t-slope u v b w t c*(u*t+b*w)) :=
    ((f.bs.mul g.bs).mul oh).sub (sh.mul ((f.us.mul g.vs).add (f.bs.mul g.us)))
  have s : Size B 19 1593 (slope u v b w t c*(v*t)) := sh.mul (f.vs.mul g.vs)
  have d := f.ds.pow 2
  have i := f.us.pow 2
  have j := f.vs.pow 2
  constructor
  · dsimp only [chart,cubic]
    have := den_pos f.vp g.vp u b w
    have := positive f.vp u
    have := f.bp
    have := g.bp
    positivity
  · exact (le_abs_self _).trans (absorb (l.mul d) (by decide) hb)
  · exact absorb ((l.mul (f.is.sub d)).add (r0.mul i)) (by decide) hb
  · exact absorb (((s.mul i).sub ((((fixed 2).mul r0).mul f.vs).mul f.us)).sub
      ((l.mul f.ls).mul (f.vs.pow 3))) (by decide) hb
  · exact absorb ((r0.mul j).sub ((((fixed 2).mul s).mul f.vs).mul f.us)) (by decide) hb
  · exact absorb (s.mul j) (by decide) hb

#print axioms chart_small
end
end SigmaRays

/-! Two small affine links in a prime chain force the first cofactor to lie on a rational cubic. -/

namespace SigmaRays
noncomputable section
open Finset
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

open SigmaThreeMin (Step)

lemma cast_row {X Y P Q : ℕ} (e : Step N X P Y Q) : Row X Y P Q := by
  have a := e.eq
  unfold SigmaThreeMin.phi at a
  unfold Row
  exact_mod_cast a

theorem recover {X Y Z P Q R H : ℕ} (e : Step N X P Y Q) (e' : Step N Y Q Z R)
    (s : Linked H X Y) (s' : Linked H Y Z)
    (l : 2≤ H) (m : H^32≤ N) :
    ∃ A : Chart, A.Small ((H:ℤ)^36) ∧ A.Fits X P := by
  obtain ⟨u,v,b,f⟩ := s
  obtain ⟨w,t,c,g⟩ := s'
  have a : 2≤(H:ℤ) := by exact_mod_cast l
  have h : P≤ Y^2*Z := by
    apply e.src.other.trans
    rw [show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left e.dst.lq.le 2) e'.dst.lq.le
  exact ⟨_,chart_small f g a,chart_fit (cast_row e) f (cast_row e') g
    (Int.natCast_nonneg _) (by exact_mod_cast h) a (by exact_mod_cast m.trans_lt e'.dst.lq)⟩

#print axioms recover
end
end SigmaRays

/-! Separating the denominators of integral products by their values at zero. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

lemma integral_left {A F : ℤ[X]} {m n : ℤ} (hn : n≠0)
    (d : C (m*n)∣A*F) (e : F.eval 0=n*y) (cp : IsCoprime m y) :
    C m ∣ A := by
  have f : F.content ∣ n*y := e ▸ (coeff_zero_eq_eval_zero F ▸ content_dvd_coeff 0)
  have h := dvd_content_iff_C_dvd.mpr d
  rw [content_mul] at h
  have r : m*n ∣ A.content*(n*y) := h.trans (mul_dvd_mul_left _ f)
  rw [mul_comm n y,←mul_assoc] at r
  exact dvd_content_iff_C_dvd.mp (cp.dvd_of_dvd_mul_right
    ((mul_dvd_mul_iff_right hn).mp r))

lemma integral_pair {A F : ℤ[X]} {m n : ℤ} (hm : m≠0) (hn : n≠0)
    (d : C (m*n^2)∣A*F^2) (e : F.eval 0=n*y) (f : A.eval 0=m*q)
    (cp : IsCoprime m y) (cq : IsCoprime n q) :
    C m ∣ A ∧ C n ∣ F := by
  constructor
  · exact integral_left (pow_ne_zero 2 hn) d
      (by rw [eval_pow,e,mul_pow]) (cp.pow_right (n:=2))
  rw [mul_comm m,mul_comm A] at d
  have g := integral_left hm d f (cq.pow_left (m:=2))
  rw [←dvd_content_iff_C_dvd,sq F,content_mul,←sq,←Int.natAbs_dvd_natAbs,
    Int.natAbs_pow,Int.natAbs_pow,Nat.pow_dvd_pow_iff (by decide : (2:ℕ)≠0),
    Int.natAbs_dvd_natAbs] at g
  exact dvd_content_iff_C_dvd.mp g

#print axioms integral_left
#print axioms integral_pair
end
end SigmaRays

/-! Integral polynomial equations attached to two adjacent charts. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}

def Chart.hom (A : Chart) (x b : ℤ) :=
  A.a₀*b^3+A.a₁*x*b^2+A.a₂*x^2*b+A.a₃*x^3

def Chart.form (A : Chart) (P : ℤ[X]) (b : ℤ) :=
  C A.a₀*C b^3+C A.a₁*P*C b^2+C A.a₂*P^2*C b+C A.a₃*P^3

def Chart.poly (A : Chart) := A.form X 1

def Chart.target (A : Chart) (P : ℤ[X]) :=
  (A.form P 1+C A.d)*(P^2+P+1)-C A.d

def affine (u v : ℤ) (P : ℤ[X]) := C v*P-C u

def test (A D : Chart) (u v b : ℤ) :=
  C (D.d*b^5)*A.target X - C A.d*D.form (affine u v X) b*(affine u v X)^2

variable {A D : Chart} {P : ℤ[X]}

lemma Chart.form_eval (A : Chart) (P : ℤ[X]) (b t : ℤ) :
    (A.form P b).eval t=A.hom (P.eval t) b := by
  simp [form,hom]

lemma Chart.form_scale (A : Chart) (P : ℤ[X]) (b : ℤ) :
    A.form (C b*P) b = C (b^3)*A.form P 1 := by
  simp only [form,map_one,map_pow]
  ring

lemma Chart.form_comp (A : Chart) (P Q : ℤ[X]) (b : ℤ) :
    (A.form P b).comp Q = A.form (P.comp Q) b := by
  simp [form,add_comp,mul_comp,pow_comp]

lemma Chart.eval (A : Chart) (t : ℤ) : A.poly.eval t=A.num t := by
  simp [poly,form_eval,hom,num]

lemma test_eval (A D : Chart) (u v b x : ℤ) :
    (test A D u v b).eval x =
      D.d*b^5*((A.num x+A.d)*(x^2+x+1)-A.d) -
        A.d*D.hom (v*x-u) b*(v*x-u)^2 := by
  simp [test,Chart.target,Chart.form_eval,affine,Chart.hom,Chart.num]

lemma test_root (e : Row x y p q) (f : Ray B x y u v b)
    (s : A.Fits x p) (t : D.Fits y q) :
    (test A D u v b).eval x=0 := by
  have a : D.hom (b*y) b=b^3*D.num y := by unfold Chart.hom Chart.num;ring
  rw [test_eval,f.phi,a,show A.num x=_ from s,show D.num y=_ from t]
  unfold Row at e
  linear_combination -D.d*b^5*A.d*e

lemma test_degree (A D : Chart) (u v b : ℤ) :
    (test A D u v b).natDegree ≤ 5 := by
  unfold test Chart.target Chart.form affine
  compute_degree

#print axioms Chart.form_scale
#print axioms test_root
#print axioms test_degree
end
end SigmaRays

/-! A single large solution gives six small roots by congruence, hence a polynomial identity. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma at_small (f : Ray B x y u v b) (l : A.Small B) (m : D.Small B)
    (h : 2≤ B) (a : |t|≤5) :
    |(test A D u v b).eval t| ≤ 14192*B^7 := by
  have : Fact (1≤ B) := ⟨by omega⟩
  have ls := small ((abs_of_pos l.dp).le.trans l.db)
  have ms := small ((abs_of_pos m.dp).le.trans m.db)
  have i : Size B 0 5 t := by simpa [Size] using a
  have e : Size B 1 6 (v*t-u) := (f.vs.mul i).sub f.us
  have w : Size B 0 31 (t^2+t+1) := ((i.pow 2).add i).add (fixed 1)
  have n : Size B 1 156 (A.num t) :=
    (((small l.b0).add ((small l.b1).mul i)).add
      ((small l.b2).mul (i.pow 2))).add ((small l.b3).mul (i.pow 3))
  have d : Size B 4 259 (D.hom (v*t-u) b) :=
    ((((small m.b0).mul (f.bs.pow 3)).add (((small m.b1).mul e).mul (f.bs.pow 2))).add
      (((small m.b2).mul (e.pow 2)).mul f.bs)).add ((small m.b3).mul (e.pow 3))
  rw [test_eval]
  exact ((ms.mul (f.bs.pow 5)).mul (((n.add ls).mul w).sub ls)).sub
    ((ls.mul d).mul (e.pow 2))

lemma identity (e : Row x y p q) (f : Ray B x y u v b)
    (l : A.Small B) (m : D.Small B) (s : A.Fits x p) (t : D.Fits y q)
    (h : 2≤ B) (z : B^21< x) :
    test A D u v b=0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (Icc (0:ℤ) 5)
  · intro i hi
    obtain ⟨lo,high⟩ := mem_Icc.mp hi
    have a := sub_dvd_eval_sub x i (test A D u v b)
    rw [test_root e f s t,zero_sub,dvd_neg] at a
    apply abs_zero a
    have side : 14200*B^7≤ B^21 := by
      rw [show (21:ℕ)=14+7 by decide,pow_add]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (by norm_num : (14200:ℤ)≤2^14) (by gcongr)
    have one : 1≤ B^7 := one_le_pow₀ (by omega)
    exact (at_small f l m h (by rwa [abs_of_nonneg lo] : |i|≤5)).trans_lt (by omega)
  exact lt_of_le_of_lt (test_degree ..) (by norm_num [Int.card_Icc])

#print axioms at_small
#print axioms identity
end
end SigmaRays

/-! Use the denominator of the initial cubic as an integral parameter step. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

def line (x k : ℤ) := C x+C k*X

def Sample (A : Chart) (x k : ℤ) (F : ℤ[X]) :=
  A.form (line x k) 1=C A.d*F

lemma line_eval (x k t : ℤ) : (line x k).eval t=x+k*t := by simp [line]

lemma Sample.value {F : ℤ[X]} (h : Sample A x k F) (t : ℤ) :
    A.num (x+k*t)=A.d*F.eval t := by
  have a := congrArg (eval t) h
  simpa only [Chart.form_eval,line_eval,Chart.hom,Chart.num,one_pow,mul_one,eval_mul,eval_C] using a

lemma Sample.zero {F : ℤ[X]} (h : Sample A x k F) (d : A.d≠0)
    (s : A.Fits x p) : F.eval 0=p := by
  apply mul_left_cancel₀ d
  rw [←h.value,mul_zero,add_zero]
  exact s

lemma init (s : A.Fits x p) : ∃ F : ℤ[X], Sample A x A.d F := by
  have d : (X-C x) ∣ A.poly-C (A.poly.eval x) := X_sub_C_dvd_sub_C_eval
  obtain ⟨Q,h⟩ := d
  have a := congrArg (fun P : ℤ[X] => P.comp (line x A.d)) h
  dsimp only [Chart.poly] at a
  rw [sub_comp,Chart.form_comp,X_comp] at a
  refine ⟨C p+X*(Q.comp (line x A.d)),?_⟩
  rw [mul_comp,sub_comp,X_comp,C_comp,C_comp] at a
  rw [show (A.form X 1).eval x=A.d*p from (A.eval x).trans s,map_mul] at a
  unfold Sample
  unfold line at *
  linear_combination a

#print axioms Sample.value
#print axioms Sample.zero
#print axioms init
end
end SigmaRays

/-! After substitution the product of the next pair has an integral polynomial expression. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

def advance (P F : ℤ[X]) := (F+1)*(P^2+P+1)-1

lemma swap (h : test A D u v b=0)
    (a : A.d≠0) (e : A.form P 1=C A.d*Q) :
    D.form (affine u v P) b*(affine u v P)^2=
      C (D.d*b^3*b^2)*advance P Q := by
  have w := congrArg (fun F : ℤ[X] => F.comp P) h
  unfold test Chart.target affine at w
  simp only [sub_comp,mul_comp,add_comp,pow_comp,C_comp,X_comp,Chart.form_comp,
    zero_comp,one_comp,e] at w
  apply mul_left_cancel₀ (show C A.d≠0 by simpa using a)
  unfold affine advance
  simp only [map_mul,map_pow] at w ⊢
  linear_combination -w

lemma affine_line (f : Ray B x y u v b) (k : ℤ) :
    affine u v (line x k) = C (b*y)+C (v*k)*X := by
  rw [←f.phi]
  simp only [affine,line,map_sub,map_mul]
  ring

lemma next_value (f : Ray B x y u v b) (s : D.Fits y q) (k : ℤ) :
    (D.form (affine u v (line x k)) b).eval 0 = D.d*b^3*q := by
  rw [Chart.form_eval,affine_line f]
  simp only [eval_add,eval_C,eval_mul,eval_X,mul_zero,add_zero]
  unfold Chart.hom
  unfold Chart.Fits Chart.num at s
  linear_combination b^3*s

lemma slope_dvd (f : Ray B x y u v b)
    (d : C b∣affine u v (line x k)) : b ∣ v*k := by
  rw [affine_line f] at d
  simpa only [coeff_add,coeff_C_mul,coeff_X_one,mul_one,coeff_C,one_ne_zero,ite_false,zero_add] using
    (C_dvd_iff_dvd_coeff ..).mp d 1

#print axioms swap
#print axioms next_value
#print axioms slope_dvd
end
end SigmaRays

/-! One step propagates integral parameterizations despite the changing denominators. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma transport (f : Ray B x y u v b)
    (e : test A D u v b=0) (a : A.d≠0) (d : D.d≠0)
    (s : D.Fits y q) (cp : IsCoprime (D.d*b^3) y) (cq : IsCoprime b q)
    (l : Sample A x k P) (kp : 0< k) :
    ∃ t : ℤ, ∃ Q : ℤ[X], 0< t ∧ v*k=b*t ∧ Sample D y t Q ∧
      Q*line y t^2=advance (line x k) P := by
  have bp := f.bp
  have m := mul_ne_zero d (pow_ne_zero 3 bp.ne')
  have o := swap e a l
  have n : (affine u v (line x k)).eval 0=b*y := by rw [affine_line f];simp
  obtain ⟨⟨Q,h⟩,vd⟩ := integral_pair m bp.ne' ⟨_,o⟩ n (next_value f s k) cp cq
  obtain ⟨t,w⟩ := slope_dvd f vd
  have tp : 0< t := pos_of_mul_pos_right (w ▸ mul_pos f.vp kp : 0< b*t) bp.le
  have j : affine u v (line x k) = C b*line y t := by
    rw [affine_line f,w]
    simp only [line,map_mul]
    ring
  refine ⟨t,Q,tp,w,?_,?_⟩
  · rw [j,D.form_scale,map_mul C D.d,mul_comm (C D.d),mul_assoc] at h
    exact mul_left_cancel₀ (show C (b^3)≠0 by simpa using pow_ne_zero 3 bp.ne') h
  apply mul_left_cancel₀ (show C (D.d*b^3*b^2)≠0 by
    simpa using mul_ne_zero m (pow_ne_zero 2 bp.ne'))
  rw [←o,h,j,map_mul C (D.d*b^3),map_pow C b 2,mul_pow]
  ring

#print axioms transport
end
end SigmaRays

/-! A small cubic with one large positive value is increasing on the entire large positive ray. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma large_num (l : A.Small B) (s : A.Fits x p) (m : B< p) : B< A.num x := by
  have d : 1≤ A.d := l.dp
  have b := l.db
  exact m.trans_le ((le_mul_of_one_le_left (by omega : 0≤ p) d).trans_eq s.symm)

lemma forward_horner {a b i : ℤ} (c : |a|≤ B) (u : B< i)
    (h : 0< a+b*i) : 0≤ b := by
  by_contra! w
  have r : 0≤ i := by have := abs_nonneg a;omega
  have := mul_le_mul_of_nonneg_right (show b≤ -1 by omega) r
  have := (le_abs_self a).trans c
  linarith

lemma Chart.grow (l : A.Small B) (s : A.Fits x p) (m : B< p) (u : B< x)
    (a : x≤ y) : A.num x≤ A.num y := by
  have n := large_num l s m
  have d : A.num x=A.a₀+(A.a₁+(A.a₂+A.a₃*x)*x)*x := by unfold num;ring
  rw [d] at n
  have r := (le_abs_self _).trans l.b0
  have xp : 0< x := by have := l.dp;have := l.db;omega
  have e := pos_of_mul_pos_left
    (show 0<(A.a₁+(A.a₂+A.a₃*x)*x)*x by omega) xp.le
  have h := forward_horner l.b1 u e
  have j : 0≤ A.a₃ := by
    by_contra! w
    have := mul_le_mul_of_nonneg_right (show A.a₃≤ -1 by omega) xp.le
    have := (le_abs_self _).trans l.b2
    linarith
  rw [d,show A.num y=A.a₀+(A.a₁+(A.a₂+A.a₃*y)*y)*y by unfold num;ring]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left a e.le).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left a h).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left a j))
        (xp.le.trans a)))) (xp.le.trans a))

lemma Chart.live (l : A.Small B) (s : A.Fits x p) (m : B< p) : A.poly.natDegree≠0 := by
  intro h
  obtain ⟨a,u⟩ := natDegree_eq_zero.mp h
  have g (t : ℤ) : A.num t=a := by rw [←A.eval,←u,eval_C]
  have n := large_num l s m
  rw [g,←g 0] at n
  simp [num] at n
  exact n.not_ge ((le_abs_self _).trans l.b0)

#print axioms Chart.grow
#print axioms Chart.live
end
end SigmaRays

/-! Comparing leading terms along the integral parameter. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma coeff_line (x k : ℤ) (h : k≠0) : (line x k).leadingCoeff=k := by
  have a : (C x).natDegree < (C k*X).natDegree := by
    rw [natDegree_C,natDegree_C_mul_X k h];decide
  exact (leadingCoeff_add_of_degree_lt (degree_lt_degree a)).trans (leadingCoeff_C_mul_X _)

lemma degree_line (x k : ℤ) (h : k≠0) : (line x k).natDegree=1 := by
  rw [line,natDegree_C_add,natDegree_C_mul_X k h]

lemma Sample.comp (h : Sample A x k P) :
    A.poly.comp (line x k)=C A.d*P := by
  rw [Chart.poly,Chart.form_comp,X_comp]
  exact h

lemma Sample.degree (h : Sample A x k P) (a : A.d≠0) (j : k≠0) :
    P.natDegree=A.poly.natDegree := by
  have e := congrArg natDegree h.comp
  rw [natDegree_comp,natDegree_C_mul a,degree_line x k j,mul_one] at e
  exact e.symm

lemma Sample.lead (h : Sample A x k P) (j : k≠0) :
    A.d*(P*line x k^2).leadingCoeff = A.poly.leadingCoeff*k^(A.poly.natDegree+2) := by
  have g : (line x k).natDegree≠0 := by rw [degree_line _ _ j];decide
  have e := congrArg leadingCoeff h.comp
  rw [leadingCoeff_comp g,leadingCoeff_mul,leadingCoeff_C,coeff_line _ _ j] at e
  rw [leadingCoeff_mul,leadingCoeff_pow,coeff_line _ _ j,←mul_assoc,←e,pow_add,mul_assoc]

lemma slope_equal (a : Sample A x k P) (b : Sample A y t Q) (l : A.poly.natDegree≠0)
    (kp : 0< k) (tp : 0< t)
    (e : (P*line x k^2).leadingCoeff=(Q*line y t^2).leadingCoeff) : k=t := by
  have p : A.poly≠0 := by intro z;exact l (by simp [z])
  have w := a.lead kp.ne'
  rw [e,b.lead tp.ne'] at w
  exact (pow_left_inj₀ kp.le tp.le (by omega : A.poly.natDegree+2≠0)).mp
    (mul_left_cancel₀ (leadingCoeff_ne_zero.mpr p) w.symm)

#print axioms Sample.degree
#print axioms Sample.lead
#print axioms slope_equal
end
end SigmaRays

/-! The leading coefficient of the represented state is invariant under a transition. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma drop_constant {P : ℤ[X]} (a : P.natDegree≠0) :
    (P+1).leadingCoeff=P.leadingCoeff ∧ (P-1).leadingCoeff=P.leadingCoeff := by
  rw [sub_eq_add_neg]
  constructor
  · exact leadingCoeff_add_of_degree_lt' (degree_lt_degree (by simpa using Nat.pos_of_ne_zero a))
  exact leadingCoeff_add_of_degree_lt' (degree_lt_degree (by simpa using Nat.pos_of_ne_zero a))

lemma keep (p : P.natDegree≠0) (q : Q.natDegree≠0) :
    (advance Q P).leadingCoeff=(P*Q^2).leadingCoeff := by
  have a : Q.natDegree < (Q^2).natDegree := by rw [natDegree_pow];omega
  have b := natDegree_add_eq_left_of_natDegree_lt a
  have l : (Q^2+Q).natDegree≠0 := by omega
  have j : (P+1).natDegree≠0 := by rw [natDegree_add_one];exact p
  have k : (Q^2+Q+1).natDegree≠0 := by rw [natDegree_add_one];exact l
  have w : ((P+1)*(Q^2+Q+1)).natDegree≠0 := by
    rw [natDegree_mul (p:=P+1) (q:=Q^2+Q+1)
      (fun t => j (by rw [t,natDegree_zero])) (fun t => k (by rw [t,natDegree_zero]))]
    omega
  rw [advance,(drop_constant w).2,leadingCoeff_mul,leadingCoeff_mul,
    (drop_constant p).1,(drop_constant l).1,leadingCoeff_add_of_degree_lt' (degree_lt_degree a)]

#print axioms keep
end
end SigmaRays

/-! Values of the translated curve are positive and are forced by the actual prime factorization. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}

lemma Sample.big (h : Sample A x k P) (l : A.Small B) (s : A.Fits x p) (m : B< p)
    (u : B< x) (kp : 0< k) (a : 0≤ t) : p ≤ P.eval t := by
  apply le_of_mul_le_mul_left _ l.dp
  rw [←h.value,←show A.num x=A.d*p from s]
  exact Chart.grow l s m u (le_add_of_nonneg_right (mul_nonneg kp.le a))

lemma forced {a r : ℕ} {x p : ℤ} (g : r.Prime) (f : a.Prime)
    (l : 1< x) (m : 1< p) (e : p*x^2=a*(r:ℤ)^2) : x=r ∧ p=a := by
  have w : p.toNat*x.toNat^2=a*r^2 := by
    have v : ((p.toNat:ℤ))*(x.toNat:ℤ)^2=a*(r:ℤ)^2 := by
      rw [Int.toNat_of_nonneg (by omega : 0≤ p),Int.toNat_of_nonneg (by omega : 0≤ x)]
      exact e
    exact_mod_cast v
  obtain ⟨u,v⟩ := SigmaCurve.forced g f (by omega : 1< x.toNat) (by omega) w
  omega

lemma match_step {a r : ℕ} {F G : ℤ[X]}
    (h : G*line y k^2=advance (line x u) F)
    (g : r.Prime) (f : a.Prime)
    (e : Row (x+u*t) r (F.eval t) a)
    (l : 1< y+k*t) (m : 1< G.eval t) :
    y+k*t=r ∧ G.eval t=a := by
  have w := congrArg (eval t) h
  simp only [advance,eval_sub,eval_add,eval_mul,eval_pow,line_eval,eval_one] at w
  apply forced g f l m
  unfold Row at e
  linear_combination w-e

#print axioms Sample.big
#print axioms forced
#print axioms match_step
end
end SigmaRays

/-! Prime trajectories and their short initial stretches carrying small rational cubics. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

structure Walk (N L : ℕ) (x p : ℕ → ℕ) : Prop where
  rows : ∀ i≤ L, SigmaThreeMin.Row N (x i) (p i)
  steps : ∀ i< L, SigmaThreeMin.Step N (x i) (p i) (x (i+1)) (p (i+1))

structure Covered (H K : ℕ) (x p : ℕ → ℕ) (S : ℕ → Chart) : Prop where
  small : ∀ i≤ K, (S i).Small H
  fits : ∀ i≤ K, (S i).Fits (x i) (p i)
  links : ∀ i< K, Linked H (x i) (x (i+1))

structure Trail (N L H K : ℕ) (x p : ℕ → ℕ) (S : ℕ → Chart) : Prop
    extends Walk N L x p, Covered H K x p S where
  sub : K≤ L
  high : H^21≤ N
  two : 2≤ H

lemma Walk.grow (a : Walk N L X₀ P₀) (l : i< j) (m : j≤ L) :
    P₀ i * X₀ i^2 < P₀ j * X₀ j^2 := by
  induction j, l using Nat.le_induction with
  | base =>
    have e := a.steps i m
    have u := e.eq
    have y := e.src.qp.pos
    unfold SigmaThreeMin.phi at u
    nlinarith [Nat.mul_pos e.src.ap.pos y]
  | succ j l ih =>
    have e := a.steps j m
    have u := e.eq
    have y := e.src.qp.pos
    unfold SigmaThreeMin.phi at u
    apply (ih (by omega)).trans
    nlinarith [Nat.mul_pos e.src.ap.pos y]

lemma Trail.large (a : Trail N L H K X₀ P₀ S) (l : i≤ K) :
    (H:ℤ)^21 < X₀ i ∧ (H:ℤ)< X₀ i ∧ (H:ℤ)< P₀ i := by
  have t := a.rows i (l.trans a.sub)
  have v := a.high
  have u := Nat.le_self_pow (by decide : (21:ℕ)≠0) H
  exact ⟨by exact_mod_cast v.trans_lt t.lq, by exact_mod_cast (u.trans v).trans_lt t.lq,
    by exact_mod_cast (u.trans v).trans_lt t.la⟩

lemma prime_coprime (s : 0< x) (p : i.Prime) (l : x< i) : IsCoprime x (i:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Nat.coprime_comm,p.coprime_iff_not_dvd]
  intro e
  have := Nat.le_of_dvd (by omega : 0< x.natAbs) e
  omega

#print axioms Walk.grow
#print axioms Trail.large
#print axioms prime_coprime
end
end SigmaRays

/-! Bound the displacement of each integral lift without bounding the intermediate slopes. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma carry (f : Ray B x y u v b) {s a : ℤ}
    (d : v*k=b*t) (tp : 0< t) (ap : 0< a)
    (g : a*x≤ k*s) : a*y≤ t*(s+a*B) := by
  have z := f.phi
  have h := (abs_le.mp f.uro).1
  have n : 0< B := f.bp.trans_le f.bro
  have o : 1≤ b*t := mul_pos f.bp tp
  apply le_of_mul_le_mul_left _ f.bp
  calc
    b*(a*y) = v*(a*x)+a*(-u) := by linear_combination -a*z
    _ ≤ v*(k*s)+a*B := add_le_add (mul_le_mul_of_nonneg_left g f.vp.le)
      (mul_le_mul_of_nonneg_left (by omega) ap.le)
    _ ≤ v*(k*s)+b*t*(a*B) := by
      exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) o)
    _ = b*(t*(s+a*B)) := by linear_combination s*d

lemma Trail.forward (a : Trail N L H K X₀ P₀ S) (l : i< K)
    (g : Sample (S i) (X₀ i) k P) (kp : 0< k) {s m : ℤ} (mp : 0< m)
    (j : m*X₀ i≤ k*s) :
    ∃ t : ℤ, ∃ Q : ℤ[X], 0< t ∧ m*X₀ (i+1)≤ t*(s+m*H) ∧
      Sample (S (i+1)) (X₀ (i+1)) t Q ∧
      Q*line (X₀ (i+1)) t^2=advance (line (X₀ i) k) P := by
  obtain ⟨u,v,b,f⟩ := a.links i l
  have r := a.steps i (l.trans_le a.sub)
  have y := a.small i l.le
  have z := a.small (i+1) l
  have hp : 2≤(H:ℤ) := by exact_mod_cast a.two
  have e := identity (cast_row r) f y z (a.fits i l.le) (a.fits (i+1) l) hp
    (a.large l.le).1
  obtain ⟨sq,_,qt⟩ := a.large (show i+1≤K from l)
  have lo : (S (i+1)).d*b^3 < X₀ (i+1) := by
    have := f.bp
    apply lt_of_le_of_lt _ sq
    have c : (S (i+1)).d*b^3 ≤ (H:ℤ)^4 := by
      rw [pow_succ' (H:ℤ) 3]
      exact mul_le_mul z.db (pow_le_pow_left₀ f.bp.le f.bro 3) (by positivity) (by positivity)
    exact c.trans (pow_le_pow_right₀ (by omega) (by decide))
  have u := prime_coprime (mul_pos z.dp (pow_pos f.bp 3)) r.dst.qp lo
  have v := prime_coprime f.bp r.dst.ap (f.bro.trans_lt qt)
  obtain ⟨t,Q,tp,d,h,w⟩ := transport f e y.dp.ne' z.dp.ne' (a.fits (i+1) l) u v g kp
  exact ⟨t,Q,tp,carry f d tp mp j,h,w⟩

#print axioms carry
#print axioms Trail.forward
end
end SigmaRays

/-! Match the translated template to all later occurrences of its starting point. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

def Hit (x p : ℕ → ℕ) (S : ℕ → Chart) (i j : ℕ) (k t : ℤ) :=
  (x i:ℤ)+k*t=x j ∧ (S i).Fits (x j) (p j)

lemma Trail.track (a : Trail N L H K X₀ P₀ S) (l : i< K) (m : j< L)
    (g : Sample (S i) (X₀ i) k P)
    (f : Sample (S (i+1)) (X₀ (i+1)) u Q)
    (e : Q*line (X₀ (i+1)) u^2=advance (line (X₀ i) k) P)
    (up : 0< u) (tp : 0≤ t)
    (hit : Hit X₀ P₀ S i j k t) :
    Hit X₀ P₀ S (i+1) (j+1) u t := by
  have y := a.small i l.le
  have w : P.eval t=P₀ j := by
    apply mul_left_cancel₀ y.dp.ne'
    rw [←g.value,hit.1]
    exact hit.2
  have r := a.steps j m
  have v := cast_row r
  rw [←hit.1,←w] at v
  obtain ⟨_,d,z⟩ := a.large (show i+1≤ K from l)
  have xp : 1<(X₀ (i+1):ℤ) := by exact_mod_cast (a.rows _ (le_trans l a.sub)).qp.one_lt
  have qp : 1<(P₀ (i+1):ℤ) := by exact_mod_cast (a.rows _ (le_trans l a.sub)).ap.one_lt
  have n := f.big (a.small _ l) (a.fits _ l) z d up tp
  obtain ⟨c,b⟩ := match_step e r.dst.qp r.dst.ap v
    (xp.trans_le (le_add_of_nonneg_right (mul_nonneg up.le tp))) (qp.trans_le n)
  refine ⟨c,?_⟩
  have q := f.value t
  rw [c,b] at q
  exact q

lemma Trail.preserve (a : Trail N L H K X₀ P₀ S) (l : i≤ K)
    (g : Sample (S i) (X₀ i) k P) (kp : 0< k) :
    (advance (line (X₀ i) k) P).leadingCoeff=(P*line (X₀ i) k^2).leadingCoeff := by
  have d := a.small i l
  have q := Chart.live d (a.fits _ l) (a.large l).2.2
  exact keep (by rwa [g.degree d.dp.ne' kp.ne']) (by rw [degree_line _ _ kp.ne'];decide)

#print axioms Trail.track
#print axioms Trail.preserve
end
end SigmaRays

/-! Propagate a single integral parameter across any length of the covered segment. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma Trail.segment (a : Trail N L H K X₀ P₀ S) (l : i+d≤ K)
    (g : Sample (S i) (X₀ i) k P) (kp : 0< k) :
    ∃ u : ℤ, ∃ Q : ℤ[X], 0< u ∧
      k*X₀ (i+d)≤ u*(X₀ i+k*H*d) ∧
      Sample (S (i+d)) (X₀ (i+d)) u Q ∧
      (Q*line (X₀ (i+d)) u^2).leadingCoeff=(P*line (X₀ i) k^2).leadingCoeff ∧
      ∀ j t, j+d≤ L → 0≤ t → Hit X₀ P₀ S i j k t → Hit X₀ P₀ S (i+d) (j+d) u t := by
  induction d with
  | zero => exact ⟨k,P,kp,by simp,g,rfl,fun _ _ _ _ e => e⟩
  | succ d ih =>
    obtain ⟨u,Q,up,m,f,b,w⟩ := ih (by omega)
    have r : i+d< K := by omega
    obtain ⟨v,F,vp,n,h,e⟩ := a.forward r f up kp m
    refine ⟨v,F,vp,?_,h,?_,?_⟩
    · push_cast
      rw [mul_add (k*H),mul_one,←add_assoc (X₀ i:ℤ)]
      exact n
    · rw [Nat.add_succ,e,a.preserve r.le f up,b]
    intro j t jh tp hit
    exact a.track r (by omega : j+d< L) f h e vp tp (w j t (by omega) tp hit)

lemma Trail.loop (a : Trail N L H K X₀ P₀ S) (l : i+d≤ K) (same : S (i+d)=S i) :
    (X₀ (i+d):ℤ)≤ X₀ i+(S i).d*H*d ∧
    ∀ j t, j+d≤ L → 0≤ t → Hit X₀ P₀ S i j (S i).d t →
      Hit X₀ P₀ S (i+d) (j+d) (S i).d t := by
  have v : i≤ K := by omega
  have s := a.fits _ v
  have p := a.small _ v
  obtain ⟨P,g⟩ := init s
  obtain ⟨u,Q,up,m,f,b,w⟩ := a.segment l g p.dp
  rw [same] at f
  have h := slope_equal f g (Chart.live p s (a.large v).2.2) up p.dp b
  subst u
  exact ⟨le_of_mul_le_mul_left m p.dp,w⟩

#print axioms Trail.segment
#print axioms Trail.loop
end
end SigmaRays

/-! A repeated cubic must recur at a strictly larger base, with the same translation repeated on each subsequent lap. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma Trail.rise (a : Trail N L H K X₀ P₀ S) (l : i+d≤ K)
    (same : S (i+d)=S i) (dp : 0< d) : X₀ i< X₀ (i+d) := by
  have v : i≤ K := by omega
  have s := a.fits _ l
  rw [same] at s
  have p := a.small _ v
  have m := a.large l
  by_contra! z
  have h := Chart.grow p s m.2.2 m.2.1 (Int.ofNat_le.mpr z)
  rw [show (S i).num (X₀ (i+d))=_ from s,show (S i).num (X₀ i)=_ from a.fits _ v] at h
  have o : P₀ (i+d)≤ P₀ i := by exact_mod_cast le_of_mul_le_mul_left h p.dp
  exact (a.toWalk.grow (Nat.lt_add_of_pos_right dp) (l.trans a.sub)).not_ge
    (Nat.mul_le_mul o (Nat.pow_le_pow_left z 2))

lemma Trail.lap (a : Trail N L H K X₀ P₀ S) (l : i+d≤ K)
    (same : S (i+d)=S i) (r0 : 0≤ r)
    (eq : (X₀ i:ℤ)+(S i).d*r=X₀ (i+d)) (m : i+j*d≤ L) :
    Hit X₀ P₀ S i (i+j*d) (S i).d (j*r) := by
  induction j with
  | zero =>
    have f := a.fits i (by omega)
    simpa [Hit] using f
  | succ j ih =>
    rw [Nat.succ_mul,←add_assoc] at m ⊢
    have e := (a.loop l same).2 (i+j*d) (j*r) m (by positivity) (ih (by omega))
    unfold Hit at e ⊢
    rw [same] at e
    refine ⟨?_,e.2⟩
    push_cast
    linear_combination eq+e.1

lemma progression_composite {x h : ℕ} (hp : 0< h) (large : h+1< x) :
    ∃ j≤ h, ¬(x+j*h).Prime := by
  let j := x%(h+1)
  have r := Nat.mod_add_div x (h+1)
  have g : j< h+1 := Nat.mod_lt _ (by omega)
  refine ⟨j,by omega,?_⟩
  intro p
  have b : h+1 ∣ x+j*h := by
    refine ⟨x/(h+1)+j,?_⟩
    change j+(h+1)*(x/(h+1))=x at r
    nlinarith
  rcases (Nat.dvd_prime p).mp b with e|e <;> omega

#print axioms Trail.rise
#print axioms Trail.lap
#print axioms progression_composite
end
end SigmaRays

/-! No two rows can have the same chart and the same base residue if enough actual prime rows follow. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma Trail.obstruction (a : Trail N L H K X₀ P₀ S)
    (slack : K*H^2+1≤ N) (room : K+(K*H^2)*K≤ L) (l : i+d≤ K)
    (same : S (i+d)=S i) (dp : 0< d)
    (res : (S i).d ∣ (X₀ (i+d):ℤ)-X₀ i) : False := by
  have ik : i≤ K := by omega
  have db := a.small i ik
  have u := a.rise l same dp
  obtain ⟨r,g⟩ := res
  have rp : 0< r := pos_of_mul_pos_right (by omega : 0<(S i).d*r) db.dp.le
  let h := X₀ (i+d)-X₀ i
  have hp : 0< h := by unfold h;omega
  have hr : (h:ℤ)=(S i).d*r := by unfold h;omega
  have hs : h≤ K*H^2 := by
    have z : (h:ℤ) ≤ (S i).d*H*d := by have := (a.loop l same).1;unfold h;omega
    have w : (h:ℤ)≤ (K:ℤ)*H^2 := by
      apply z.trans
      rw [mul_comm (K:ℤ),sq]
      exact mul_le_mul (mul_le_mul_of_nonneg_right db.db (Int.natCast_nonneg H))
        (Int.ofNat_le.mpr (by omega)) (by positivity) (by positivity)
    exact_mod_cast w
  have y := (a.rows _ (ik.trans a.sub)).lq
  obtain ⟨j,jh,bad⟩ := progression_composite hp (show h+1< X₀ i by omega)
  have jv : i+j*d≤ L := (Nat.add_le_add ik
    (Nat.mul_le_mul (jh.trans hs) (by omega : d≤ K))).trans room
  have t := (a.lap l same rp.le (by omega) jv).1
  have w : X₀ i+j*h=X₀ (i+j*d) := by
    have e : (X₀ i:ℤ)+j*(h:ℤ)=X₀ (i+j*d) := by rw [hr];linear_combination t
    exact_mod_cast e
  exact bad (w.symm ▸ (a.rows _ jv).qp)

#print axioms Trail.obstruction
end
end SigmaRays

/-! Count cubic charts together with one residue class of the input. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

def label (A : Chart) (x : ℕ) :=
  (A.d,(x:ℤ)%A.d,A.a₀,A.a₁,A.a₂,A.a₃)

def labels (H : ℕ) :=
  let R := Icc (-(H:ℤ)) (H:ℤ)
  Icc (1:ℤ) H ×ˢ Ico (0:ℤ) H ×ˢ R ×ˢ R ×ˢ R ×ˢ R

lemma label_mem (a : A.Small H) (x : ℕ) : label A x ∈ labels H := by
  have q := abs_le.mp a.b0
  have w := abs_le.mp a.b1
  have e := abs_le.mp a.b2
  have r := abs_le.mp a.b3
  have z := Int.emod_lt_of_pos (x:ℤ) a.dp
  have y := Int.emod_nonneg (x:ℤ) a.dp.ne'
  have u := a.db
  have v := a.dp
  simp only [label,labels,mem_product,mem_Icc,mem_Ico]
  exact ⟨⟨by omega,u⟩,⟨y,z.trans_le u⟩,q,w,e,r⟩

lemma labels_bound (a : 2≤ H) : (labels H).card≤ H^14 := by
  have u : (Icc (1:ℤ) H).card=H := by rw [Int.card_Icc];omega
  have v : (Ico (0:ℤ) H).card=H := by rw [Int.card_Ico];omega
  have t : (Icc (-(H:ℤ)) H).card≤ H^3 := by
    rw [Int.card_Icc]
    have h : (2:ℕ)^2≤ H^2 := Nat.pow_le_pow_left a 2
    have m := Nat.mul_le_mul_right H h
    rw [pow_succ];omega
  simp only [labels,card_product,u,v]
  calc
    _ ≤ H*(H*(H^3*(H^3*(H^3*H^3)))) := by gcongr
    _ = H^14 := by ring

lemma decode (l : label A i=label D j) :
    D=A ∧ A.d ∣ (j:ℤ)-i := by
  cases A
  cases D
  simp only [label,Prod.mk.injEq] at l
  obtain ⟨rfl,g,rfl,rfl,rfl,rfl⟩ := l
  exact ⟨rfl,Int.modEq_iff_dvd.mp g⟩

#print axioms label_mem
#print axioms labels_bound
#print axioms decode
end
end SigmaRays

/-! A numerical obstruction for an arbitrary initial chart cover, even if the rest of the chain has no affine relations. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma Trail.injective (a : Trail N L H K X₀ P₀ S)
    (slack : K*H^2+1≤ N) (room : K+(K*H^2)*K≤ L) :
    Set.InjOn (fun i => label (S i) (X₀ i)) ↑(range (K+1)) := by
  have aux (i j : ℕ) (h : i< j) (jK : j≤ K)
      (e : label (S i) (X₀ i)=label (S j) (X₀ j)) : False := by
    obtain ⟨r,w⟩ := decode e
    have t : i+(j-i)=j := by omega
    exact a.obstruction (i:=i) (d:=j-i) slack room (by omega) (by rwa [t])
      (by omega) (by rwa [t])
  intro i hi j hj e
  have ih := mem_range.mp hi
  have jh := mem_range.mp hj
  rcases lt_trichotomy i j with l|l|l
  · exact (aux i j l (by omega) e).elim
  · exact l
  exact (aux j i l (by omega) e.symm).elim

theorem Trail.short (a : Trail N L H K X₀ P₀ S)
    (slack : K*H^2+1≤ N) (room : K+(K*H^2)*K≤ L) : K< H^14 := by
  have f : (range (K+1)).card≤(labels H).card := by
    apply card_le_card_of_injOn _ _ (a.injective slack room)
    intro i hi
    exact label_mem (a.small i (Nat.le_of_lt_succ (mem_range.mp hi))) _
  rw [card_range] at f
  exact f.trans (labels_bound a.two)

lemma room_for_laps (p : 2≤ H) (s : H^31≤ N) (m : H^31≤ L) :
    H^14*H^2+1≤ N ∧ H^14+(H^14*H^2)*H^14≤ L := by
  have b : 1≤ H := by omega
  have d := Nat.pow_le_pow_right b (show 14≤30 by decide)
  have e := Nat.pow_le_pow_right b (show 16≤30 by decide)
  have q : 1≤ H^30 := Nat.one_le_pow 30 H b
  have w : 2*H^30≤ H^31 := by
    rw [pow_succ' H 30];exact Nat.mul_le_mul_right _ p
  rw [←pow_add,←pow_add]
  norm_num
  omega

#print axioms Trail.injective
#print axioms Trail.short
#print axioms room_for_laps
end
end SigmaRays

/-! Cover the first K+1 rows by their two outgoing links. Only the first K+2 steps need to satisfy the link hypothesis. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma linked_mono {X Y : ℕ} (f : Linked H X Y) (p : H≤ M) : Linked M X Y := by
  obtain ⟨u,v,b,f⟩ := f
  have t : (H:ℤ)≤ M := by exact_mod_cast p
  exact ⟨u,v,b,f.xp,f.yp,f.vp,f.bp,f.uro.trans t,f.vro.trans t,f.bro.trans t,f.phi⟩

lemma cover (a : Walk N L X₀ P₀) (p : 2≤ H) (m : H^32≤ N) (l : K+2≤ L)
    (links : ∀ i< K+2, Linked H (X₀ i) (X₀ (i+1))) :
    ∃ S, Covered (H^36) K X₀ P₀ S := by
  have h (i : ℕ) : ∃ A : Chart,
      i≤ K → A.Small ((H:ℤ)^36) ∧ A.Fits (X₀ i) (P₀ i) := by
    by_cases d : i≤ K
    · obtain ⟨A,q⟩ := recover (a.steps i (by omega)) (a.steps (i+1) (by omega))
        (links i (by omega)) (links (i+1) (by omega)) p m
      exact ⟨A,fun _ => q⟩
    exact ⟨⟨1,0,0,0,0⟩,fun h => (d h).elim⟩
  choose S hs using h
  refine ⟨S,fun i hi => ?_,fun i hi => (hs _ hi).2,?_⟩
  · rw [Nat.cast_pow];exact (hs i hi).1
  intro i hi
  exact linked_mono (links i (by omega)) (Nat.le_self_pow (by decide) H)

set_option exponentiation.threshold 1200 in
theorem escape (a : Walk N L X₀ P₀) (p : 2≤ H) (m : H^1116≤ N) (l : H^1116≤ L) :
    ∃ i< H^504+2, ¬Linked H (X₀ i) (X₀ (i+1)) := by
  have t : 1≤ H := by omega
  have hs : 2≤ H^36 := p.trans (Nat.le_self_pow (by decide) _)
  have lm : H^504+2≤ L := by
    have d := Nat.pow_le_pow_right t (show 504≤1115 by decide)
    have u := p.trans (Nat.le_self_pow (by decide : (1115:ℕ)≠0) H)
    have w : 2*H^1115≤ H^1116 := by
      rw [pow_succ' H 1115];exact Nat.mul_le_mul_right _ p
    omega
  by_contra! h
  obtain ⟨S,f⟩ := cover (K:=H^504) a p ((Nat.pow_le_pow_right t (by decide)).trans m) lm h
  rw [show H^504=(H^36)^14 by rw [←pow_mul]] at f
  have v : Trail N L (H^36) ((H^36)^14) X₀ P₀ S :=
    ⟨a,f,(by rw [←pow_mul,show 36*14=504 by decide];exact le_trans (Nat.le_add_right _ _) lm),
      (by rw [←pow_mul,show 36*21=756 by decide];exact (Nat.pow_le_pow_right t (show 756≤1116 by decide)).trans m),hs⟩
  obtain ⟨b,c⟩ := room_for_laps hs (by rwa [←pow_mul] : (H^36)^31≤ N)
    (by rwa [←pow_mul] : (H^36)^31≤ L)
  exact lt_irrefl _ (v.short b c)

#print axioms cover
#print axioms escape
end
end SigmaRays

/-! Count the possible cubic charts using just the two affine relations. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

def rays (H : ℕ) := Icc (-(H:ℤ)) H ×ˢ Icc (1:ℤ) H ×ˢ Icc (1:ℤ) H

def charts (H : ℕ) :=
  (rays H ×ˢ rays H).image (fun z => chart z.1.1 z.1.2.1 z.1.2.2 z.2.1 z.2.2.1 z.2.2.2)

lemma charts_card (h : 2≤ H) : (charts H).card≤ H^10 := by
  have p : (rays H).card≤ H^5 := by
    have u : (Icc (1:ℤ) H).card=H := by rw [Int.card_Icc];omega
    have t : (Icc (-(H:ℤ)) H).card≤ H^3 := by
      rw [Int.card_Icc]
      have a := Nat.pow_le_pow_left h 2
      have m := Nat.mul_le_mul_right H a
      rw [pow_succ];omega
    simp only [rays,card_product,u]
    exact (Nat.mul_le_mul_right (H*H) t).trans_eq (by ring)
  apply card_image_le.trans
  rw [card_product]
  exact (Nat.mul_le_mul p p).trans_eq (by ring)

lemma ray_mem {U V : ℕ} (f : Ray H U V u v b) : (u,v,b)∈rays H :=
  mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp f.uro),
    mem_product.mpr ⟨mem_Icc.mpr ⟨f.vp,f.vro⟩,mem_Icc.mpr ⟨f.bp,f.bro⟩⟩⟩

lemma chart_mem {U V W : ℕ} (f : Ray H U V u v b) (g : Ray H V W w t c) :
    chart u v b w t c∈charts H := by
  unfold charts
  refine mem_image.mpr ⟨((u,v,b),(w,t,c)),mem_product.mpr ⟨ray_mem f,ray_mem g⟩,rfl⟩

theorem table {X Y Z F G T : ℕ} (e : SigmaThreeMin.Step N X F Y G)
    (e' : SigmaThreeMin.Step N Y G Z T)
    (s : Linked H X Y) (s' : Linked H Y Z) (l : 2≤ H) (m : H^32≤ N) :
    ∃ A∈charts H, A.Small ((H:ℤ)^36) ∧ A.Fits X F := by
  obtain ⟨u,v,b,f⟩ := s
  obtain ⟨w,t,c,g⟩ := s'
  have a : 2≤(H:ℤ) := by exact_mod_cast l
  have h : F≤ Y^2*Z := by
    apply e.src.other.trans
    rw [show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left e.dst.lq.le 2) e'.dst.lq.le
  exact ⟨_,chart_mem f g,chart_small f g a,chart_fit (cast_row e) f (cast_row e') g
    (Int.natCast_nonneg _) (by exact_mod_cast h) a (by exact_mod_cast m.trans_lt e'.dst.lq)⟩

#print axioms charts_card
#print axioms table
end
end SigmaRays

/-! Only the charts actually generated by the small links need to be counted. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

lemma Trail.list_bound (a : Trail N L H K X₀ P₀ S)
    (slack : K*H^2+1≤ N) (room : K+(K*H^2)*K≤ L)
    (U : Finset Chart) (u : ∀ i≤ K, S i ∈ U) : K< U.card*H := by
  let f (i : ℕ) := (S i,(X₀ i:ℤ)%(S i).d)
  have s : (range (K+1)).card ≤ (U ×ˢ Ico (0:ℤ) H).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have l := Nat.le_of_lt_succ (mem_range.mp hi)
      have d := a.small i l
      exact mem_product.mpr ⟨u i l,mem_Ico.mpr
        ⟨Int.emod_nonneg _ d.dp.ne',(Int.emod_lt_of_pos _ d.dp).trans_le d.db⟩⟩
    intro i hi j hj e
    have v := Prod.mk.inj e
    apply a.injective slack room hi hj
    dsimp only [label]
    rw [v.2,v.1]
  rw [card_range,card_product,Int.card_Ico] at s
  simpa using s

lemma tabulate (a : Walk N L X₀ P₀) (p : 2≤ H) (m : H^32≤ N) (l : K+2≤ L)
    (links : ∀ i< K+2, Linked H (X₀ i) (X₀ (i+1))) :
    ∃ S, Covered (H^36) K X₀ P₀ S ∧ ∀ i≤ K, S i∈charts H := by
  have h (i : ℕ) : ∃ A : Chart,
      i≤ K → A∈charts H ∧ A.Small ((H:ℤ)^36) ∧ A.Fits (X₀ i) (P₀ i) := by
    by_cases d : i≤ K
    · obtain ⟨A,q⟩ := table (a.steps i (by omega)) (a.steps (i+1) (by omega))
        (links i (by omega)) (links (i+1) (by omega)) p m
      exact ⟨A,fun _ => q⟩
    exact ⟨⟨1,0,0,0,0⟩,fun h => (d h).elim⟩
  choose S hs using h
  refine ⟨S,⟨fun i hi => ?_,fun i hi => (hs _ hi).2.2,?_⟩,fun i hi => (hs i hi).1⟩
  · rw [Nat.cast_pow];exact (hs i hi).2.1
  intro i hi
  exact linked_mono (links i (by omega)) (Nat.le_self_pow (by decide) H)

#print axioms Trail.list_bound
#print axioms tabulate
end
end SigmaRays

/-! In a sufficiently long prime trajectory one of the initial base pairs has no small affine relation. -/

namespace SigmaRays
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaRatio

variable {u v b w t c B x y z p q r k : ℤ}
variable {N M i j h d : ℕ}
variable {A D : Chart} {P Q : ℤ[X]}
variable {H K L : ℕ} {X₀ P₀ : ℕ → ℕ} {S : ℕ → Chart}

set_option exponentiation.threshold 1000 in
theorem escape_early (a : Walk N L X₀ P₀) (p : 2≤ H) (m : H^756≤ N) (l : H^165≤ L) :
    ∃ i< H^46+2, ¬Linked H (X₀ i) (X₀ (i+1)) := by
  have t : 1≤ H := by omega
  have hs : 2≤ H^36 := p.trans (Nat.le_self_pow (by decide) _)
  have d := Nat.pow_le_pow_right t (show 46≤164 by decide)
  have u := p.trans (Nat.le_self_pow (by decide : (164:ℕ)≠0) H)
  have w : 2*H^164≤ H^165 := by rw [pow_succ' H 164];exact Nat.mul_le_mul_right _ p
  have z := Nat.pow_le_pow_right t (show 165≤756 by decide)
  have lm : H^46+2≤ L := by omega
  by_contra! h
  obtain ⟨S,f,g⟩ := tabulate (K:=H^46) a p ((Nat.pow_le_pow_right t (by decide)).trans m) lm h
  have v : Trail N L (H^36) (H^46) X₀ P₀ S :=
    ⟨a,f,by omega,by rw [←pow_mul];exact m,hs⟩
  have s : H^46*(H^36)^2=H^118 := by rw [←pow_mul,←pow_add]
  have b : H^46*(H^36)^2+1≤ N := by
    rw [s]
    have := Nat.pow_le_pow_right t (show 118≤164 by decide)
    omega
  have c : H^46+H^46*(H^36)^2*H^46≤ L := by rw [s,←pow_add];norm_num;omega
  have small := v.list_bound b c (charts H) g
  have huge := small.trans_le (Nat.mul_le_mul_right _ (charts_card p))
  rw [←pow_add] at huge
  exact lt_irrefl _ huge

theorem long_chain (a : Walk N L X₀ P₀) (p : 2≤ H) (m : H^756≤ N) (l : H^165≤ L) :
    ∃ i< H^46+2, ∀ v b : ℤ, 0< v → v≤ H → 0< b → b≤ H →
      (H:ℤ) < |v*X₀ i-b*X₀ (i+1)| := by
  have t := Nat.pow_le_pow_right (show 1≤ H by omega) (show 46≤164 by decide)
  have w : 2*H^164≤ H^165 := by rw [pow_succ' H 164];exact Nat.mul_le_mul_right _ p
  obtain ⟨i,ih,h⟩ := escape_early a p m l
  refine ⟨i,ih,?_⟩
  intro v b vp vh bp bh
  by_contra! f
  have u := p.trans (Nat.le_self_pow (by decide : (164:ℕ)≠0) H)
  have r := a.steps i (by omega)
  exact h ⟨_,v,b,by exact_mod_cast r.src.qp.pos,by exact_mod_cast r.dst.qp.pos,
    vp,bp,f,vh,bh,by ring⟩

#print axioms escape_early
#print axioms long_chain
end
end SigmaRays
