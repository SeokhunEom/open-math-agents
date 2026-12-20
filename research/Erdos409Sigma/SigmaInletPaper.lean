import SigmaTurningAll

/-! Three consecutive shifts in a quartic path cannot all be large. -/

/-! Scaled coefficients at a double zero away from the origin. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

lemma mag (h : 6≤|r|) : 1≤|beta r*r^3| ∧ |beta r*r^3|≤4 := by
  rw [abs_mul,abs_pow]
  refine ⟨?_,(SigmaGraph.beta_bounds h).2⟩
  have a := le_abs_self r
  have t : D r≤5/4*|r|^2 := by
    unfold D
    nlinarith [sq_abs r, mul_nonneg (sub_nonneg.mpr h) (show 0≤|r|+2 by linarith)]
  have e : 5/3*|r|≤|2*r+1| := by
    rcases le_total 0 r with e|e
    · rw [abs_of_nonneg e] at *
      linarith [le_abs_self (2*r+1)]
    rw [abs_of_nonpos e] at *
    linarith [neg_le_abs (2*r+1)]
  have b := SigmaGraph.positive r
  rw [beta,abs_div,abs_neg,abs_of_pos (by positivity : 0< D r^2),div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith only [pow_le_pow_left₀ b.le t 2,mul_le_mul_of_nonneg_right e
    (show 0≤|r|^3 by positivity),sq_nonneg (|r|^2)]

lemma cost (h : 6≤|r|) : -4≤ delta r*r^2 := by
  obtain ⟨_,b,_⟩ := SigmaGraph.large h
  have d := SigmaGraph.positive r
  rw [sq_abs] at b
  rw [delta,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have e : r*(r+1)≤ D r := by unfold D;linarith
  nlinarith only [mul_le_mul_of_nonneg_right b d.le,mul_le_mul_of_nonneg_right e
    (sq_nonneg r),sq_nonneg (D r)]

lemma lower (h : 6≤|r|) (p : 3≤ L*(z-r)^2+beta r*z+gamma r) : -1≤ L*r^4 := by
  have k : beta r*r≤2/3 := by
    have e := (SigmaGraph.beta_bounds h).2
    have w : 36≤ r^2 := by nlinarith [sq_abs r]
    have m : |beta r*r| *36≤4 := by
      rw [abs_mul]
      refine le_trans ?_ e
      rw [mul_assoc,show |r|^3=|r| *r^2 by rw [←sq_abs r]; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w (abs_nonneg _)) (abs_nonneg _)
    linarith [le_abs_self (beta r*r)]
  have d : 1≤ L*(z-r)^2+beta r*(z-r) := by
    linarith [(SigmaGraph.constants h).1]
  have c : 4*L+beta r^2≥0 := by
    rcases le_total 0 L with i|i
    · positivity
    nlinarith only [sq_nonneg (2*L*(z-r)+beta r),mul_le_mul_of_nonpos_left d i]
  have y : beta r^2*r^4≤4 := by
    have e := pow_le_pow_left₀ (abs_nonneg _) (mag h).2 2
    rw [sq_abs] at e
    have j : 4≤ r^2 := by nlinarith [sq_abs r]
    nlinarith only [e,mul_le_mul_of_nonneg_left j (show 0≤ beta r^2*r^4 by positivity)]
  nlinarith only [y,mul_nonneg c (show 0≤ r^4 by positivity)]

#print axioms mag
#print axioms cost
#print axioms lower
end
end SigmaInlet

/-! Two comparisons of the middle coefficients force a small ratio of the two translated zeros. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

structure Match (U V x u v b c : ℚ) : Prop where
  nz : x≠0
  low : -1≤ U
  attached : U=V*x^4
  span : u^2≤ v
  norm : x^2/2≤ v
  cap : v≤2*x^2
  left : 1≤|b|
  start : |b|≤4
  finish : |c|≤4
  constant : -4*x^2+280*x^4≤ U*(1-v)
  linear : 2*U*(1+u)=x^4*c-x*b

variable {U V : ℚ} (e : Match U V x u v b c)
include e

lemma Match.short : |x|<2 := by
  by_contra! t
  have h : 4≤ x^2 := by nlinarith [sq_abs x]
  have z : 1≤ v := by linarith [e.norm]
  have a := mul_le_mul_of_nonpos_right e.low (sub_nonpos.mpr z)
  nlinarith only [a,e.cap,h,e.constant,sq_nonneg (x^2-2)]

lemma Match.tight : |x|<1/3 := by
  have a : |u|≤3 := by
    rw [abs_le]
    have p : x^2≤4 := by nlinarith [sq_abs x,abs_nonneg x,e.short]
    constructor <;> nlinarith [sq_abs x,e.cap,e.span]
  have r : |1-u|≤4 := by
    exact (abs_sub _ _).trans (by rw [abs_one];linarith)
  have bnd : 2*U*(1-u^2)≤4*(4*x^4+4*|x|) := by
    calc
      _ = (1-u)*(x^4*c-x*b) := by rw [←e.linear];ring
      _ ≤ |(1-u)*(x^4*c-x*b)| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul]
        refine mul_le_mul r ((abs_sub _ _).trans ?_) (by positivity) (by norm_num)
        rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤x^4 by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left e.finish (show 0≤ x^4 by positivity),
          mul_le_mul_of_nonneg_left e.start (abs_nonneg x)]
  have d : 2*U*(1-v)≤2*U*(1-u^2)+4*x^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right e.low (sub_nonneg.mpr e.span),e.cap,sq_nonneg u]
  by_contra! t
  have hx := abs_nonneg x
  have y : x^2≤9*x^4 := by
    have f : 1≤9*x^2 := by nlinarith [sq_abs x]
    nlinarith only [mul_le_mul_of_nonneg_right f (sq_nonneg x)]
  have z : |x|≤27*x^4 := by nlinarith [y,sq_abs x]
  have j := pow_pos (sq_pos_of_ne_zero e.nz) 2
  nlinarith only [e.constant,d,bnd,y,z,j]

#print axioms Match.short
#print axioms Match.tight
end
end SigmaInlet

/-! The fourth-power scaling of the leading term forces disjoint ranges on the two sides. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

variable {U V : ℚ} (e : Match U V x u v b c)
include e

lemma Match.window : (1:ℚ)/2≤1+u ∧ 1+u≤3/2 := by
  have p := pow_le_pow_left₀ (abs_nonneg _) e.tight.le 2
  rw [sq_abs] at p
  constructor <;> nlinarith [e.cap,e.span]

lemma Match.before : |U|≤2 := by
  have k := congrArg abs e.linear
  rw [abs_mul,abs_mul,abs_of_pos (show 0<(2:ℚ) by norm_num),
    abs_of_pos (show 0<1+u by linarith [e.window.1])] at k
  have i : |x|^4≤(1/3:ℚ)^4 := pow_le_pow_left₀ (abs_nonneg _) e.tight.le 4
  have z := (abs_sub (x^4*c) (x*b))
  rw [abs_mul,abs_mul,abs_pow] at z
  nlinarith only [z,k,mul_le_mul i e.finish (abs_nonneg _) (by norm_num),
    mul_le_mul e.tight.le e.start (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left e.window.1 (abs_nonneg U)]

lemma Match.after : 2 < |V| := by
  have g : b=x^3*(c-2*V*(1+u)) := by
    apply mul_left_cancel₀ e.nz
    have h := e.linear
    rw [e.attached] at h
    linear_combination h
  by_contra! p
  have f : |c-2*V*(1+u)|≤10 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show 0<(2:ℚ) by norm_num),
      abs_of_pos (show 0<1+u by linarith [e.window.1])]
    nlinarith only [e.finish,mul_le_mul p e.window.2
      (show 0≤1+u by linarith [e.window.1]) (by norm_num)]
  have k := e.left
  rw [g,abs_mul,abs_pow] at k
  linarith only [k,mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) e.tight.le 3)
    f (abs_nonneg _) (by norm_num)]

#print axioms Match.window
#print axioms Match.before
#print axioms Match.after
end
end SigmaInlet

/-! The shift to the next double root determines all the lower coefficients in two consecutive graphs. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

structure Edge (P Q : ℚ[X]) (m r : ℚ) : Prop where
  deg : P.natDegree=2
  out : Q.natDegree=2
  nz : m≠0
  positive : ∃ z : ℚ,3≤ P.eval z
  law : ∀ x : ℚ,nextVal P (r+x)=state Q (m*x)

variable (e : Edge P Q m r)
include e

lemma Edge.lead : P.coeff 2=Q.coeff 2*m^4 := by
  have h := e.law
  unfold nextVal state at h
  have u (x : ℚ) : (r+x)^2+(r+x)+1=x^2+2*(r+1/2)*x+((r+1/2)^2+3/4) := by ring
  simp only [SigmaTurning.translate e.deg,SigmaTurning.expansion e.out,u] at h
  exact (SigmaTurning.compare rfl h).2.1

lemma Edge.coefficients :
    P.coeff 1=beta r-2*P.coeff 2*r ∧ P.coeff 0=gamma r+P.coeff 2*r^2 ∧
    Q.coeff 1*m^3=beta r+P.coeff 2*(2*r+1) ∧
    Q.coeff 0*m^2=delta r+P.coeff 2*D r := by
  have k : SigmaGraph.Row (P.coeff 2) r 1 (P.coeff 1) (P.coeff 0)
      (Q.coeff 1*m^3) (Q.coeff 0*m^2) := by
    intro x
    have h := e.law (x-r)
    rw [add_sub_cancel] at h
    unfold nextVal state at h
    rw [SigmaTurning.expansion e.deg,SigmaTurning.expansion e.out] at h
    unfold SigmaGraph.quad D
    unfold SigmaTurning.quadEval at h
    rw [e.lead] at h ⊢
    linear_combination -h
  simpa only [one_mul] using SigmaGraph.formulas k (.inl rfl)

lemma Edge.floor (h : 6≤|r|) : -1≤ P.coeff 2*r^4 := by
  obtain ⟨z,i⟩ := e.positive
  obtain ⟨u,v,_⟩ := e.coefficients
  rw [SigmaTurning.expansion e.deg,SigmaTurning.quadEval,u,v] at i
  apply lower (z:=z) h
  linarith only [i]

#print axioms Edge.lead
#print axioms Edge.coefficients
#print axioms Edge.floor
end
end SigmaInlet

/-! Rewrite the two transport identities in one dimensionless ratio. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

lemma far {r : ℚ} (h : 6≤|r|) : r≠0 := by
  rintro rfl
  norm_num at h

lemma size (h : 6≤|r|) (t : ℚ) :
    (t*(r+1/2))^2≤ t^2*D r ∧ (t*r)^2/2≤ t^2*D r ∧ t^2*D r≤2*(t*r)^2 := by
  have n := (SigmaGraph.large h).2.1
  rw [sq_abs] at n
  have a : D r≤2*r^2 := by
    have b : 36≤ r^2 := by nlinarith [sq_abs r]
    unfold D
    nlinarith [sq_nonneg (r-1)]
  rw [mul_pow,mul_pow]
  refine ⟨mul_le_mul_of_nonneg_left (by unfold D;nlinarith) (sq_nonneg _),?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left n (sq_nonneg t),
      mul_nonneg (sq_nonneg t) (sq_nonneg r)]
  nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg t)]

lemma link (e : Edge P Q m r) (f : Edge Q R n s) (h : 6≤|r|) (k : 18≤|s|) :
    Match (P.coeff 2*r^4) (Q.coeff 2*s^4) (m/s*r) (m/s*(r+1/2)) ((m/s)^2*D r)
      (beta r*r^3) (beta s*s^3) := by
  have z : 6≤|s| := by linarith
  have nz := far z
  have i := size h (m/s)
  obtain ⟨_,_,p,q⟩ := e.coefficients
  obtain ⟨y,w,_⟩ := f.coefficients
  rw [e.lead] at p q
  rw [w] at q
  rw [y] at p
  refine ⟨mul_ne_zero (div_ne_zero e.nz nz) (far h),e.floor h,?_,i.1,i.2.1,i.2.2,
    (mag h).1,(mag h).2,(mag z).2,?_,?_⟩
  · rw [e.lead]
    field_simp
  · have a : 280≤-(gamma s*s^2) := by
      have b := mul_le_mul_of_nonneg_right (SigmaGraph.constants z).1 (sq_nonneg s)
      nlinarith [sq_abs s]
    have b : -4*(m/s*r)^2+280*(m/s*r)^4≤
        (m/s*r)^2*(delta r*r^2)-(m/s*r)^4*(gamma s*s^2) := by
      nlinarith only [mul_le_mul_of_nonneg_left (cost h) (sq_nonneg (m/s*r)),
        mul_le_mul_of_nonneg_left a (show 0≤(m/s*r)^4 by positivity)]
    refine b.trans_eq ?_
    rw [e.lead]
    field_simp
    linear_combination -m^2*r^4*q
  rw [e.lead]
  field_simp
  linear_combination -m*r^4*p

#print axioms far
#print axioms size
#print axioms link
end
end SigmaInlet

/-! Among three successive quadratic transports at least one zero lies in a fixed interval. -/

namespace SigmaInlet
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaGraph (D beta gamma delta)
open SigmaTurning (nextVal state)
variable {r s t x y z d m n u v w a b c f g j L H A B C : ℚ}
variable {P Q R S : ℚ[X]}

theorem three (e : Edge P Q m r) (f : Edge Q R n s) (g : Edge R S j t) :
    |r|<6 ∨ |s|<18 ∨ |t|<18 := by
  by_contra! b
  have p := link e f b.1 b.2.1
  have h := link f g (by linarith [b.2.1]) b.2.2
  exact (not_lt_of_ge h.before) p.after

theorem three_shifts (p : P.natDegree=2) (q : Q.natDegree=2)
    (v : R.natDegree=2) (s₀ : S.natDegree=2)
    (a : 3≤ P.eval x) (b : 3≤ Q.eval y) (c : 3≤ R.eval z)
    (mn : m≠0) (nn : n≠0) (jn : j≠0)
    (e : ∀ l : ℚ,nextVal P l=state Q (m*(l-x)+y))
    (f : ∀ l : ℚ,nextVal Q l=state R (n*(l-y)+z))
    (g : ∀ l : ℚ,nextVal R l=state S (j*(l-z)+w)) :
    |x-y/m|<6 ∨ |y-z/n|<18 ∨ |z-w/j|<18 := by
  refine three (P:=P) (Q:=Q) (R:=R) (S:=S) (m:=m) (n:=n) (j:=j)
    ⟨p,q,mn,⟨_,a⟩,?_⟩ ⟨q,v,nn,⟨_,b⟩,?_⟩ ⟨v,s₀,jn,⟨_,c⟩,?_⟩
  · intro l
    rw [e];congr 1;field_simp;ring
  · intro l
    rw [f];congr 1;field_simp;ring
  intro l
  rw [g];congr 1;field_simp;ring

#print axioms three
#print axioms three_shifts
end
end SigmaInlet
