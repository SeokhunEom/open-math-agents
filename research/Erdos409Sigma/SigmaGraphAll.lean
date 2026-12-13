import Mathlib

/-! The coefficients forced by a double root at r, with estimates outside the interval of radius six. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def D (r : ℚ) := r^2+r+1
def beta (r : ℚ) := -(2*r+1)/D r^2
def gamma (r : ℚ) := -(r^3*(r+2))/D r^2
def delta (r : ℚ) := -(3*r*(r+1))/D r^2

lemma positive (r : ℚ) : 0< D r := by
  unfold D
  nlinarith [sq_nonneg (2*r+1)]

lemma large (hr : 6≤ |r|) : 31≤ D r ∧ 5*|r|^2≤6*D r ∧ 5*|r|≤ D r := by
  have f := neg_le_abs r
  have g : |r|^2=r^2 := sq_abs r
  unfold D
  refine ⟨?_,?_,?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.mpr hr)
    (show 0≤ |r|+5 by positivity),mul_nonneg (sub_nonneg.mpr hr) (abs_nonneg r)]

lemma constants (hr : 6≤ |r|) :
    gamma r≤ -(7/8) ∧ -(1/8)≤ delta r := by
  obtain ⟨u,_,v⟩ := large hr
  have w := neg_le_abs r
  have h := positive r
  have c : D r^2-r^3*(r+2)=3*D r-r-2 := by unfold D; ring
  have j : 3*r*(r+1)=3*(D r-1) := by unfold D; ring
  unfold gamma delta
  constructor
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right u h.le]
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right u h.le]

#print axioms positive
#print axioms large
#print axioms constants
end
end SigmaGraph

/-! The linear coefficients decay cubically, and their products with the norm are small. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma beta_bounds (hr : 6≤ |r|) :
    |beta r| * D r≤ 3/4 ∧ |beta r| * |r|^3≤4 := by
  obtain ⟨_,p,q⟩ := large hr
  have h := positive r
  have e : |beta r| * D r^2=|2*r+1| := by
    rw [beta,abs_div,abs_neg,abs_of_pos (pow_pos h 2),div_mul_cancel₀ _ (by positivity)]
  have n : |2*r+1|≤ 13/6*|r| := by
    rw [abs_le]
    constructor <;> linarith [neg_le_abs r,le_abs_self r]
  constructor
  · apply le_of_mul_le_mul_right _ h
    nlinarith only [e,n,q,abs_nonneg r]
  apply le_of_mul_le_mul_right _ (pow_pos h 2)
  have u := pow_le_pow_left₀ (by positivity) p 2
  have v := mul_le_mul_of_nonneg_right n (show 0≤ |r|^3 by positivity)
  calc
    _ = |2*r+1| * |r|^3 := by rw [←e];ring
    _ ≤ _ := v
    _ ≤ _ := by nlinarith only [u,sq_nonneg (D r)]

lemma beta_sign (hr : 0≤ r) : beta r≤0 :=
  div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

lemma jump (hr : 6≤ |r|) (hs : 6≤ |s|)
    (e : H*(s^2-D r)=delta r-gamma s) :
    3/4≤ H*(s^2-D r) := by
  rw [e]
  linarith only [(constants hr).2,(constants hs).1]

#print axioms beta_bounds
#print axioms beta_sign
#print axioms jump
end
end SigmaGraph

/-! An actual positive sample rules out nonpositive common leading coefficient. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma sign (hr : 6≤ |r|) (hx : 0< x)
    (pa : 0< H*(x-r)^2+beta r*x+gamma r)
    (e : 3/4≤ H*(s^2-D r)) : 0< H := by
  by_contra! h
  have l : -H*D r≥3/4 := by nlinarith only [e,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg s)]
  have bh : beta r≤ -H := by
    apply le_of_mul_le_mul_right _ (positive r)
    exact (mul_le_mul_of_nonneg_right (le_abs_self (beta r)) (positive r).le).trans
      ((beta_bounds hr).1.trans l)
  have n := (constants hr).1
  rcases le_or_gt 0 r with a|a
  · linarith only [pa,n,mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (x-r)),
      mul_nonpos_of_nonpos_of_nonneg (beta_sign a) hx.le]
  rw [abs_of_neg a] at hr
  have k : x≤ (x-r)^2 := by nlinarith [sq_nonneg (x-r-1)]
  linarith only [pa,n,mul_le_mul_of_nonneg_right bh hx.le,
    mul_le_mul_of_nonpos_left k h]

lemma bigger (h : 0< H) (e : 3/4≤ H*(t^2-D s)) : D s< t^2 := by
  by_contra! p
  linarith only [e,mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.mpr p)]

lemma relative (hs : 6≤ |s|) (h : D s< t^2) : 9/10 * |s|≤ |t| := by
  have k := (large hs).2.1
  by_contra! e
  nlinarith only [k,h,sq_abs t,pow_le_pow_left₀ (abs_nonneg t) e.le 2,sq_nonneg |s|]

#print axioms sign
#print axioms bigger
#print axioms relative
end
end SigmaGraph

/-! The second coefficient comparison costs a nonzero odd factor, yielding a cubic upper bound. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

lemma upper (hs : 6≤ |s|) (ht : 6≤ |t|) (hw : |w|=1)
    (u : 1≤ |2*t+w*(2*s+1)|) (h : 0< H) (l : D s< t^2)
    (e : H*(2*t+w*(2*s+1))=beta t-w*beta s) :
    H * |s|^3≤10 := by
  have b : H≤ |beta t| + |beta s| := by
    calc
      _ ≤ |H| * |2*t+w*(2*s+1)| := by rw [abs_of_pos h]; exact le_mul_of_one_le_right h.le u
      _ = |beta t-w*beta s| := by rw [←abs_mul,e]
      _ ≤ |beta t| + |w*beta s| := abs_sub _ _
      _ = _ := by rw [abs_mul,hw,one_mul]
  have k := relative hs l
  have q := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) k 3) (abs_nonneg (beta t))
  have z : |beta t| * |s|^3≤6 := by
    linarith only [q,(beta_bounds ht).2]
  linarith only [z,(beta_bounds hs).2,mul_le_mul_of_nonneg_right b
    (show 0≤ |s|^3 by positivity)]

lemma incompatible (hr : 6≤ |r|) (h : 0< H)
    (l : 3/4≤ H*(s^2-D r)) (u : H * |s|^3≤10) : False := by
  have d := (large hr).1
  have a : 0< s^2-D r := sub_pos.mpr (bigger h l)
  have b : 3/4 * |s|^3≤10*(s^2-D r) := by
    calc
      _ ≤ H*(s^2-D r) * |s|^3 := mul_le_mul_of_nonneg_right l (by positivity)
      _ = H * |s|^3*(s^2-D r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right u a.le
  rw [←sq_abs s] at b
  linarith only [d,b,abs_nonneg s,
    show 0≤(|s| - 9)^2*(3 * |s|+14) by positivity]

#print axioms upper
#print axioms incompatible
end
end SigmaGraph

/-! Canonical input and output for an arbitrary prescribed double root. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def U (H r x : ℚ) := H*(x-r)^2+beta r*x+gamma r
def V (H r x : ℚ) := H*D x+beta r*(x-r)+delta r

lemma identity (H r x : ℚ) :
    V H r x*(x-r)^2+1=(U H r x+1)*D x := by
  unfold V U beta delta gamma
  have h := (positive r).ne'
  field_simp
  unfold D
  ring

lemma zero_linear {k l : ℚ}
    (e : ∀ x : ℚ, (k*(x-r)+l)*(x-r)^2=(a*x+b)*D x) :
    a=0 ∧ b=0 ∧ k=0 ∧ l=0 := by
  have i : a*r+b=0 := by
    have eq : (a*r+b)*D r=0 := by simpa using (e r).symm
    exact (mul_eq_zero.mp eq).resolve_right (positive _).ne'
  have m : a*D r=0 := by
    have u := e (r+1)
    have v := e (r-1)
    have w := e (r+2)
    unfold D at u v w ⊢
    linear_combination (-6*u+2*v+w)/6-(2*r+1+(r^2+r+1)/2)*i
  have p := (mul_eq_zero.mp m).resolve_right (positive _).ne'
  subst a
  have q : b=0 := by simpa using i
  subst b
  have l₁ := e (r+1)
  have l₂ := e (r-1)
  exact ⟨rfl,rfl,by linarith,by linarith⟩

#print axioms identity
#print axioms zero_linear
end
end SigmaGraph

/-! Compare the constant and linear terms of two descriptions of the middle cofactor. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

def quad (H a b x : ℚ) := H*x^2+a*x+b
def Row (H r w a b c d : ℚ) : Prop :=
  ∀ x : ℚ, quad H c d (w*(x-r))*(w*(x-r))^2+1=(quad H a b x+1)*D x

lemma formulas (e : Row H r w a b c d) (ws : w=1 ∨ w= -1) :
    a=beta r-2*H*r ∧ b=gamma r+H*r^2 ∧
    c=w*(beta r+H*(2*r+1)) ∧ d=delta r+H*D r := by
  have f : ∀ x : ℚ,
      ((c*w-beta r-H*(2*r+1))*(x-r)+(d-delta r-H*D r))*(x-r)^2 =
      ((a-beta r+2*H*r)*x+(b-gamma r-H*r^2))*D x := by
    intro x
    have i := e x
    have j := identity H r x
    unfold quad at i
    unfold V U at j
    unfold D at i j ⊢
    rcases ws with rfl|rfl <;> linear_combination i-j
  obtain ⟨i,j,k,l⟩ := zero_linear f
  exact ⟨by linarith,by linarith,by rcases ws with rfl|rfl <;> linarith,by linarith⟩

lemma form_at (e : Row H r w a b c d) (ws : w=1 ∨ w= -1) (x : ℚ) :
    quad H a b x=U H r x := by
  obtain ⟨i,j,_⟩ := formulas e ws
  rw [quad,U,i,j]
  ring

lemma compare {v : ℚ} (e : Row H r w a b c d) (ws : w=1 ∨ w= -1)
    (e' : Row H s v c d f g) (vs : v=1 ∨ v= -1) :
    H*(s^2-D r)=delta r-gamma s ∧ H*(2*s+w*(2*r+1))=beta s-w*beta r := by
  obtain ⟨_,_,i,j⟩ := formulas e ws
  obtain ⟨k,l,_⟩ := formulas e' vs
  constructor <;> linarith only [i,j,k,l]

#print axioms formulas
#print axioms form_at
#print axioms compare
end
end SigmaGraph

/-! Three transitions with shifts of absolute value at least six cannot realize a common quadratic coefficient. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H : ℚ}

theorem impossible {u v i j : ℚ}
    (e₀ : Row H r w a b c d) (w₀ : w=1 ∨ w= -1)
    (e₁ : Row H s v c d f g) (w₁ : v=1 ∨ v= -1)
    (e₂ : Row H t u f g i j) (w₂ : u=1 ∨ u= -1)
    (hr : 6≤ |r|) (hs : 6≤ |s|) (ht : 6≤ |t|)
    (sep : 1≤ |2*t+v*(2*s+1)|)
    (xp : 0< x) (ap : 0< quad H a b x) : False := by
  have p := jump hr hs (compare e₀ w₀ e₁ w₁).1
  obtain ⟨m,n⟩ := compare e₁ w₁ e₂ w₂
  have q := jump hs ht m
  rw [form_at e₀ w₀] at ap
  have z := sign hr xp ap p
  have hv : |v|=1 := by rcases w₁ with rfl|rfl <;> norm_num
  exact incompatible hr z p (upper hs ht hv sep z (bigger z q) n)

def offset (x y : ℕ) (w : ℚ) : ℚ := (x:ℚ)-w*y

lemma wide {m n : ℕ} (a : 3≤ m) (b : 3≤ n) (p : Odd m) (q : Odd n)
    (i : m%3=2) (j : n%3=2) (mn : m≠n)
    (w₀ : w=1 ∨ w= -1) : 6≤ |offset m n w| := by
  obtain ⟨u,hu⟩ := p
  obtain ⟨v,hv⟩ := q
  unfold offset
  rcases w₀ with rfl|rfl
  · rcases lt_or_gt_of_ne mn with h|h
    · apply le_trans _ (neg_le_abs _)
      linarith [show (m:ℚ)+6≤ n by exact_mod_cast (by omega : m+6≤ n)]
    apply le_trans _ (le_abs_self _)
    linarith [show (n:ℚ)+6≤ m by exact_mod_cast (by omega : n+6≤ m)]
  apply le_trans _ (le_abs_self _)
  linarith [show (6:ℚ)≤ m+n by exact_mod_cast (by omega : 6≤ m+n)]

lemma separated (m n l : ℕ) (w₀ : w=1 ∨ w= -1) (w₁ : x=1 ∨ x= -1) :
    1≤ |2*offset n l x+w*(2*offset m n w+1)| := by
  have one (j : ℤ) : (1:ℚ)≤ |2*(j:ℚ)+1| := by
    exact_mod_cast (by rw [le_abs];omega : (1:ℤ)≤ |2*j+1|)
  unfold offset
  rcases w₀ with rfl|rfl <;> rcases w₁ with rfl|rfl
  · convert one ((m:ℤ)-l) using 2; push_cast; ring
  · convert one ((m:ℤ)+l) using 2; push_cast; ring
  · convert one (-(m:ℤ)-l-1) using 2; push_cast; ring
  · convert one (-(m:ℤ)+l-1) using 2; push_cast; ring

#print axioms impossible
#print axioms wide
#print axioms separated
end
end SigmaGraph

/-! A common nonzero quadratic term forces all base slopes to agree up to sign. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {r s t x y z w a b c d f g H u v h k : ℚ}

def Panel (x y a b u v h k H : ℚ) : Prop :=
  ∀ t : ℚ, quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t)

lemma equal_sq (e : Panel x y a b u v h k H) (n : H≠0) : v^2=u^2 := by
  have z := e 0
  have i := e 1
  have j := e 2
  have p := e (-1)
  have q := e (-2)
  unfold quad D at z i j p q
  apply mul_left_cancel₀ n
  linear_combination (q-4*p+6*z-4*i+j)/24

def slope (H x u h : ℚ) := h/u-2*H*x
def constant (H x u h a : ℚ) := H*x^2-h/u*x+a

lemma substitute (n : u≠0) (hc : H=f*u^2) :
    quad H h a t=quad f (slope f x u h) (constant f x u h a) (x+u*t) := by
  unfold quad slope constant
  rw [hc]
  field_simp
  ring

lemma orient (e : Panel x y a b u v h k H) (n : H≠0) (nu : u≠0)
    (hc : H=f*u^2) :
    ∃ w : ℚ, (w=1 ∨ w= -1) ∧ Row f (x-w*y) w
      (slope f x u h) (constant f x u h a) (slope f y v k) (constant f y v k b) := by
  have sv := equal_sq e n
  have nv : v≠0 := by intro p;rw [p,zero_pow (by decide)] at sv;exact pow_ne_zero 2 nu sv.symm
  have hd : H=f*v^2 := by rw [sv,hc]
  obtain ⟨w,h₁,h₂⟩ : ∃ w : ℚ, (w=1 ∨ w= -1) ∧ v=w*u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sv with p|p
    · exact ⟨1,Or.inl rfl,by simpa using p⟩
    exact ⟨-1,Or.inr rfl,by simpa using p⟩
  refine ⟨w,h₁,fun r => ?_⟩
  let t := (r-x)/u
  have m : x+u*t=r := by rw [show u*t=r-x from mul_div_cancel₀ _ nu,add_sub_cancel]
  have l : y+v*t=w*(r-(x-w*y)) := by
    rw [h₂, mul_assoc, show u*t=r-x from mul_div_cancel₀ _ nu]
    rcases h₁ with rfl|rfl <;> ring
  have p := e t
  rw [substitute nv hd,substitute nu hc,l,m] at p
  exact p

#print axioms equal_sq
#print axioms substitute
#print axioms orient
end
end SigmaGraph

-- The affine case and prime recovery from the earlier plane estimate.
-- Source: https://github.com/SeokhunEom/open-math-agents/blob/1c315afd5e265880ee1fa1b9357b1cbfa9d580d9/research/Erdos409Sigma/SigmaFlatAll.lean#L1-L505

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

/-! A chain segment determines an exact congruence for the initial cofactor. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {x y z a b c d e f n k i j : ℕ}

def tri (x : ℕ) := x^2+x+1

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*tri x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (tri x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (tri x) y).mpr d
  simp only [tri,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (tri x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

#print axioms disjoint
#print axioms recover
#print axioms recover_unique
end
end SigmaShape

/-! A rational root describes the input and the slope of the cofactor as a function of the base. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def norm (t : ℚ) := t^2+t+1

structure Tangent (x a : ℤ) (u h t : ℚ) : Prop where
  point : ((a:ℚ)+1)*norm t^2=norm t-(2*t+1)*(x-t)
  slope : h*norm t^2=-(2*t+1)*u

lemma norm_pos (t : ℚ) : 0< norm t := by
  unfold norm
  nlinarith [sq_nonneg (2*t+1)]

lemma Tangent.clear (p : Tangent x a u h t) {m n : ℤ}
    (r : (n:ℚ)*t=m) :
    Pin m n x a ∧
      h*(normF m n:ℚ)^2=-(lin m n:ℚ)*n^3*u := by
  have s : (normF m n:ℚ)=(n:ℚ)^2*norm t := by
    unfold normF norm
    push_cast
    rw [←r]
    ring
  have j : (lin m n:ℚ)=(n:ℚ)*(2*t+1) := by
    unfold lin
    push_cast
    rw [←r]
    ring
  constructor
  · unfold Pin
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [s,j,←r]
    linear_combination (n:ℚ)^4*p.point
  rw [s,j]
  linear_combination (n:ℚ)^4*p.slope

lemma represent (t : ℚ) : ∃ m n : ℤ, 0< n ∧ (n:ℚ)*t=m := by
  refine ⟨t.num,t.den,by exact_mod_cast t.den_pos,?_⟩
  rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num]

#print axioms Tangent.clear
#print axioms represent
end
end SigmaFlat

/-! The root gives an integral cubic after translation. Without translation, integrality is impossible for the middle pair. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma Tangent.int_cubic (p : Tangent x a u h t) :
    ∃ j : ℤ, 3*h*((x:ℚ)-t)^3=-u*(j:ℚ) := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  obtain ⟨j,hj⟩ := pin.gain np
  refine ⟨j,?_⟩
  have gd : (3:ℚ)*lin m n*((n:ℚ)*x-m)^3=(normF m n:ℚ)^2*j := by
    exact_mod_cast hj
  rw [←eq] at gd
  have hd : (normF m n:ℚ) ≠ 0 := by exact_mod_cast (SigmaRatio.positive np m).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination 3*((x:ℚ)-t)^3*sl-u*gd

lemma Tangent.no_int (p : Tangent x a u h t) (hu : u≠0)
    (xp : 0< x) (ap : 0< a) (xo : Odd x) (ea : Odd a) (nx : ¬3∣x)
    (j : ℤ) (ej : 3*h*(x:ℚ)^3= -u*(j:ℚ)) : False := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  apply pin.forbid np xp ap xo ea nx
  refine ⟨j,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  apply mul_left_cancel₀ hu
  linear_combination 3*(x:ℚ)^3*sl-(normF m n:ℚ)^2*ej

#print axioms Tangent.int_cubic
#print axioms Tangent.no_int
end
end SigmaFlat

/-! The top two coefficients in the transition identity show that the two base slopes vanish together. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def RowAt (x y a b u v h k s : ℚ) : Prop :=
  (b+s*k)*(y+s*v)^2+1=(a+s*h+1)*norm (x+s*u)

variable {X Y A B : ℚ}

lemma coeff (g : ∀ s : ℚ, RowAt X Y A B u v h k s) :
    k*v^2=h*u^2 ∧ B*v^2+2*k*Y*v=(A+1)*u^2+h*(2*X+1)*u ∧
    2*B*Y*v+k*Y^2=h*norm X+(A+1)*(2*X+1)*u := by
  unfold RowAt norm at *
  have p := g 1
  have m := g (-1)
  have z := g 0
  have q := g 2
  refine ⟨?_,?_,?_⟩
  · linear_combination (q-3*p+3*z-m)/6
  · linear_combination (p+m-2*z)/2
  · linear_combination (6*p-2*m-3*z-q)/6

lemma same (g : ∀ s : ℚ, RowAt X Y A B u v h k s)
    (pa : 0< A) (pb : 0< B) : u=0 ↔ v=0 := by
  obtain ⟨i,j,_⟩ := coeff g
  constructor
  · rintro rfl
    by_contra nv
    have nk : k=0 := (mul_eq_zero.mp (by simpa using i : k*v^2=0)).resolve_right
      (pow_ne_zero 2 nv)
    rw [nk] at j
    exact (mul_pos pb (sq_pos_of_ne_zero nv)).ne (by simpa using j.symm)
  rintro rfl
  by_contra nu
  have nh : h=0 := (mul_eq_zero.mp (by simpa using i.symm : h*u^2=0)).resolve_right
    (pow_ne_zero 2 nu)
  rw [nh] at j
  exact (mul_pos (by linarith : 0< A+1) (sq_pos_of_ne_zero nu)).ne (by simpa using j)

#print axioms coeff
#print axioms same
end
end SigmaFlat

/-! At the zero of the next base, the double factor fixes the two tangent equations. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

variable {X Y A B : ℚ}

lemma shifted (g : ∀ s : ℚ, RowAt X Y A B u v h k s) (t : ℚ) :
    ∀ s : ℚ, RowAt (X+t*u) (Y+t*v) (A+t*h) (B+t*k) u v h k s := by
  intro s
  unfold RowAt norm at *
  convert g (t+s) using 1 <;> ring

lemma at_root (g : ∀ s : ℚ, RowAt X 0 A B u v h k s) :
    (A+1)*norm X=1 ∧ h*norm X^2= -(2*X+1)*u := by
  have c : (A+1)*norm X=1 := by simpa [RowAt] using (g 0).symm
  have d := (coeff g).2.2
  refine ⟨c,?_⟩
  linear_combination -norm X*d-(2*X+1)*u*c

lemma tangent (g : ∀ s : ℚ, RowAt x y a b u v h k s) (t : ℚ)
    (r : (y:ℚ)+t*v=0) : Tangent x a u h (x+t*u) := by
  have f := shifted g t
  rw [r] at f
  obtain ⟨m,n⟩ := at_root f
  refine ⟨?_,n⟩
  linear_combination norm (x+t*u)*m-t*n

#print axioms shifted
#print axioms at_root
#print axioms tangent
end
end SigmaFlat

/-! Two consecutive affine identities through one admissible integer point force every base slope to vanish. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma cubic_transfer (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (nu : u≠0) (nv : v≠0) : ∃ j : ℤ, 3*k*(y:ℚ)^3= -v*(j:ℚ) := by
  let t : ℚ := -y/v
  have r : (y:ℚ)+t*v=0 := by rw [show t=(-y:ℚ)/v from rfl,div_mul_cancel₀ _ nv]; ring
  obtain ⟨j,m⟩ := (tangent g t r).int_cubic
  refine ⟨j,?_⟩
  have e : (y:ℚ)= -(t*v) := eq_neg_of_add_eq_zero_left r
  rw [e]
  apply mul_left_cancel₀ nu
  linear_combination v*m-3*u*v*t^3*(coeff g).1

theorem two (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (f : ∀ s : ℚ, RowAt y z b c v w k l s)
    (pa : 0< a) (pb : 0< b) (pc : 0< c)
    (py : 0< y) (yo : Odd y) (bo : Odd b) (ny : ¬3∣y) :
    u=0 ∧ v=0 ∧ w=0 := by
  have i := same g (by exact_mod_cast pa) (by exact_mod_cast pb)
  have j := same f (by exact_mod_cast pb) (by exact_mod_cast pc)
  by_cases nv : v=0
  · exact ⟨i.mpr nv,nv,j.mp nv⟩
  obtain ⟨d,hd⟩ := cubic_transfer g (mt i.mp nv) nv
  have nw := mt j.mpr nv
  have r : (z:ℚ)+(-z/w)*w=0 := by rw [div_mul_cancel₀ _ nw]; ring
  exact ((tangent f _ r).no_int nv py pb yo bo ny d hd).elim

#print axioms cubic_transfer
#print axioms two
end
end SigmaFlat

/-! Three transitions tested at a fixed sequence of integer bases. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {x y z i : ℕ} {u v H f h k : ℚ} {q a : ℕ → ℕ} {U₀ J : ℕ → ℚ}

structure Start (q a : ℕ → ℕ) : Prop where
  big : ∀ i≤3, 3≤ q i
  odd : ∀ i≤3, Odd (q i)
  md : ∀ i≤3, q i%3=2
  ne : ∀ i<3, q i≠q (i+1)
  pos : ∀ i≤3, 0< a i
  ao : Odd (a 1)

def Holds (q a : ℕ → ℕ) (U₀ J : ℕ → ℚ) (H : ℚ) :=
  ∀ i<3, Panel (q i) (q (i+1)) (a i) (a (i+1))
    (U₀ i) (U₀ (i+1)) (J i) (J (i+1)) H

lemma Start.wide (p : Start q a) (hi : i<3) (hw : u=1 ∨ u= -1) :
    6≤ |offset (q i) (q (i+1)) u| :=
  SigmaGraph.wide (p.big i hi.le) (p.big _ hi)
    (p.odd i hi.le) (p.odd _ hi) (p.md i hi.le) (p.md _ hi) (p.ne i hi) hw

lemma Holds.squares (p : Holds q a U₀ J H) (n : H≠0) (hi : i≤3) :
    U₀ i^2=U₀ 0^2 := by
  induction i with
  | zero => rfl
  | succ i ih => exact (equal_sq (p i hi) n).trans (ih (by omega))

def L (q : ℕ → ℕ) (U₀ J : ℕ → ℚ) (f : ℚ) (i : ℕ) :=
  slope f (q i) (U₀ i) (J i)
def K (q a : ℕ → ℕ) (U₀ J : ℕ → ℚ) (f : ℚ) (i : ℕ) :=
  constant f (q i) (U₀ i) (J i) (a i)

lemma Holds.row (p : Holds q a U₀ J H) (n : H≠0)
    (e : H=f*U₀ 0^2) (hi : i<3) :
    ∃ w : ℚ, (w=1 ∨ w= -1) ∧
      Row f (offset (q i) (q (i+1)) w) w
        (L q U₀ J f i) (K q a U₀ J f i)
        (L q U₀ J f (i+1)) (K q a U₀ J f (i+1)) := by
  have c : H=f*U₀ i^2 := by rw [p.squares n hi.le,e]
  exact orient (p i hi) n (fun z => n (by simpa [z] using c)) c

#print axioms Start.wide
#print axioms Holds.squares
#print axioms Holds.row
end
end SigmaGraph

/-! All three rows would be identities over the rationals. Both possible degrees force the four base slopes to vanish. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {x y z i : ℕ} {u v H f h k : ℚ} {q a : ℕ → ℕ} {U₀ J : ℕ → ℚ}

lemma Holds.higher (p : Start q a) (m : Holds q a U₀ J H) (n : H≠0)
    (u : U₀ 0≠0) : False := by
  let f := H/U₀ 0^2
  have hc : H=f*U₀ 0^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 u)).symm
  obtain ⟨w,j,r⟩ := m.row n hc (i:=0) (by decide)
  obtain ⟨v,h,s⟩ := m.row n hc (i:=1) (by decide)
  obtain ⟨b,k,t⟩ := m.row n hc (i:=2) (by decide)
  have q₀ := p.big 0 (by decide)
  have e : quad f (L q U₀ J f 0) (K q a U₀ J f 0) (q 0)=a 0 := by
    unfold quad L K slope constant
    ring
  exact impossible r j s h t k (p.wide (i:=0) (by decide) j)
    (p.wide (i:=1) (by decide) h) (p.wide (i:=2) (by decide) k)
    (separated (q 1) (q 2) (q 3) h k)
    (show 0<(q 0:ℚ) by exact_mod_cast (by omega : 0< q 0))
    (by rw [e];exact_mod_cast p.pos 0 (by decide))

lemma Holds.lower (p : Start q a) (m : Holds q a U₀ J 0) (hi : i≤3) :
    U₀ i=0 := by
  have r (j : ℕ) (hj : j<3) (s : ℚ) : SigmaFlat.RowAt
      ((q j:ℤ):ℚ) ((q (j+1):ℤ):ℚ) ((a j:ℤ):ℚ) ((a (j+1):ℤ):ℚ)
      (U₀ j) (U₀ (j+1)) (J j) (J (j+1)) s := by
    unfold SigmaFlat.RowAt SigmaFlat.norm
    push_cast
    have z := m j hj s
    unfold quad D at z
    convert z using 1 <;> ring
  have y := p.big 1 (by decide)
  have v : ¬3∣(q 1:ℤ) := by
    have l := p.md 1 (by decide)
    omega
  have h (j : ℕ) (hj : j≤3) : 0<(a j:ℤ) := by exact_mod_cast p.pos j hj
  obtain ⟨x₀,x₁,x₂⟩ := SigmaFlat.two (r 0 (by decide)) (r 1 (by decide))
    (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
    (by exact_mod_cast (show 0<q 1 by omega)) (by exact_mod_cast p.odd 1 (by decide)) (by exact_mod_cast p.ao) v
  have x₃ := (SigmaFlat.same (r 2 (by decide))
    (by exact_mod_cast p.pos 2 (by decide))
    (by exact_mod_cast p.pos 3 (by decide))).mp x₂
  interval_cases i <;> assumption

theorem Holds.rigid (p : Start q a) (m : Holds q a U₀ J H) (hi : i≤3) : U₀ i=0 := by
  by_cases n : H=0
  · subst H
    exact m.lower p hi
  have v : U₀ 0=0 := by_contra (m.higher p n)
  have e := m.squares n hi
  simpa [v] using e

#print axioms Holds.higher
#print axioms Holds.lower
#print axioms Holds.rigid
end
end SigmaGraph

/-! Divisor count from the offset reduction, with an explicit signed fiber budget. The exponent 256 is just a height allowance. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N l m : ℕ} {x y z : ℤ}
namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting


def Small (N l : ℕ) : Prop :=
  l≤4 ∨ ∃ M : ℕ, M≤ N^256 ∧ l≤4*M.divisors.card

lemma Small.mono (h : Small N l) (b : m≤ l) : Small N m := by
  rcases h with h|⟨M,k,h⟩
  · exact Or.inl (b.trans h)
  exact Or.inr ⟨M,k,b.trans h⟩

lemma uniform {d : ℕ} (hd : 0< d) :
    ∃ C : ℕ, ∀ N l : ℕ, 2≤ N → Small N l → l^d≤ C*N := by
  obtain ⟨M,hM,e⟩ := FactorCounting.exists_card_divisors_pow_le
    (show 1≤ d*256 by omega)
  refine ⟨4^d*M,fun N l hn s => ?_⟩
  rw [mul_assoc]
  rcases s with s|⟨B,b,s⟩
  · exact (Nat.pow_le_pow_left s d).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have t : B.divisors.card^d≤ M*N := by
    by_contra! h
    have r := Nat.pow_lt_pow_left h (show 256≠0 by decide)
    rw [mul_pow M N,←pow_mul B.divisors.card d] at r
    exact r.not_ge ((e B).trans
      (Nat.mul_le_mul (Nat.le_self_pow (by decide) _) b))
  exact (Nat.pow_le_pow_left s d).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ t)

#print axioms Small.mono
#print axioms uniform
end
end SigmaGraph

/-! Elementary height bookkeeping for integer resultants. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N l m : ℕ} {x y z : ℤ}
def Size (N l : ℕ) (x : ℤ) := |x|≤(N:ℤ)^l

lemma Size.weaken (a : Size N l x) (hn : 2≤ N) (w : l≤ m) : Size N m x :=
  a.trans (pow_le_pow_right₀ (by omega : (1:ℤ)≤ N) w)

lemma Size.small (a : Size N 256 x) : x.natAbs≤ N^256 := by
  exact_mod_cast (show (x.natAbs:ℤ)≤(N:ℤ)^256 by simpa [Size] using a)

lemma Size.neg (a : Size N l x) : Size N l (-x) := by simpa [Size] using a

lemma Size.mul (a : Size N l x) (b : Size N m y) : Size N (l+m) (x*y) := by
  unfold Size at *
  rw [abs_mul,pow_add]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

lemma Size.power (a : Size N l x) (p : ℕ) : Size N (l*p) (x^p) := by
  unfold Size at *
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) a p

lemma Size.add (a : Size N l x) (b : Size N m y) (hn : 2≤ N) :
    Size N (max l m+1) (x+y) := by
  have t : |x|≤(N:ℤ)^max l m := a.weaken hn (le_max_left _ _)
  have s : |y|≤(N:ℤ)^max l m := b.weaken hn (le_max_right _ _)
  unfold Size
  rw [pow_succ]
  refine (abs_add_le _ _).trans ((add_le_add t s).trans ?_)
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)

lemma Size.sub (a : Size N l x) (b : Size N m y) (hn : 2≤ N) :
    Size N (max l m+1) (x-y) := by rw [sub_eq_add_neg]; exact a.add b.neg hn

lemma twoSize (hn : 2≤ N) : Size N 1 2 := by simp [Size]; omega

#print axioms Size.weaken
#print axioms Size.small
#print axioms Size.neg
#print axioms Size.mul
#print axioms Size.power
#print axioms Size.add
#print axioms Size.sub
#print axioms twoSize
end
end SigmaGraph

/-! An integer linear or quadratic divisor gives at most four inputs per positive divisor of a fixed nonzero integer. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d x y z r j k : ℤ}
def Q (a b c t : ℤ) := a*t^2+b*t+c

lemma fibers (h : a≠0 ∨ b≠0) (S : Finset ℤ) (v : ℤ) :
    (S.filter (fun t => Q a b c t=v)).card≤2 := by
  let T := S.filter (fun t => Q a b c t=v)
  change T.card≤2
  rcases T.eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  have row (y : ℤ) (hy : y∈T) (ne : y≠x) : a*(y+x)+b=0 := by
    have t : Q a b c y=Q a b c x :=
      (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
    unfold Q at t
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination t
  by_cases s : ∀ y∈T,y=x
  · exact (card_le_card (show T⊆{x} by intro y hy;simpa using s y hy)).trans (by simp)
  push Not at s
  obtain ⟨y,hy,ny⟩ := s
  have e := row y hy ny
  have ha : a≠0 := by
    intro f
    exact h.resolve_left (not_not.mpr f) (by simpa [f] using e)
  apply le_trans _ (card_le_two (a:=x) (b:=y))
  apply card_le_card
  intro z hz
  by_cases hzx : z=x
  · simp [hzx]
  have hzy : z=y := by
    apply mul_left_cancel₀ ha
    linear_combination row z hz hzx-e
  simp [hzy]

lemma few (h : a≠0 ∨ b≠0) (nz : r≠0) (w : Size N 256 r)
    (p : ∀ t∈S,Q a b c t∣r) : Small N S.card := by
  let T := r.natAbs.divisors
  let U := T.image (fun (d : ℕ) => (d:ℤ)) ∪ T.image (fun (d : ℕ) => -(d:ℤ))
  have m (t : ℤ) (ht : t∈S) : Q a b c t∈U := by
    have md : (Q a b c t).natAbs∈T :=
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr (p t ht),Int.natAbs_ne_zero.mpr nz⟩
    apply mem_union.mpr
    rcases Int.natAbs_eq (Q a b c t) with e|e
    · exact Or.inl (mem_image.mpr ⟨_,md,e.symm⟩)
    exact Or.inr (mem_image.mpr ⟨_,md,e.symm⟩)
  have hu : U.card≤2*T.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  refine Or.inr ⟨r.natAbs,w.small,?_⟩
  have z := card_le_mul_card_image_of_maps_to m 2 (fun v _ => fibers h S v)
  change S.card≤4*T.card
  omega

#print axioms fibers
#print axioms few
end
end SigmaGraph

/-! The resultant controls a linear remainder. At resultant zero the complementary factor divides the square of the remaining slope. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
def resultant (a b c j k : ℤ) := a*k^2-b*j*k+c*j^2

lemma res_eq (a b c j k t : ℤ) :
    j^2*Q a b c t=(j*t+k)*Q 0 (a*j) (b*j-a*k) t+resultant a b c j k := by
  unfold Q resultant
  ring

lemma remainder (hn : 2≤ N) (nz : a≠0)
    (ha : Size N 30 a) (hb : Size N 30 b) (hc : Size N 30 c)
    (hj : Size N 95 j) (hk : Size N 95 k)
    (n : ∀ t∈S,Q a b c t≠0)
    (p : ∀ t∈S,Q a b c t∣j*t+k) :
    Small N S.card ∨ (j=0 ∧ k=0) := by
  by_cases h : resultant a b c j k=0
  · by_cases nj : j=0
    · subst j
      have v : a*k^2=0 := by simpa [resultant] using h
      exact Or.inr ⟨rfl,by simpa using (mul_eq_zero.mp v).resolve_left nz⟩
    left
    refine few (a:=0) (b:=a*j) (c:=b*j-a*k) (Or.inr (mul_ne_zero nz nj))
      (pow_ne_zero 2 nj) ((hj.power 2).weaken hn (by decide)) ?_
    intro t ht
    have u := res_eq a b c j k t
    obtain ⟨w,hw⟩ := p t ht
    rw [h,add_zero,hw] at u
    refine ⟨w,?_⟩
    apply mul_left_cancel₀ (n t ht)
    linear_combination u
  left
  have w : Size N 256 (resultant a b c j k) :=
    (((ha.mul (hk.power 2)).sub ((hb.mul hj).mul hk) hn).add
      (hc.mul (hj.power 2)) hn).weaken hn (by decide)
  refine few (a:=a) (b:=b) (c:=c) (Or.inl nz) h w ?_
  intro t ht
  rw [show resultant a b c j k=j^2*Q a b c t-(j*t+k)*Q 0 (a*j) (b*j-a*k) t by
    rw [res_eq a b c j k t];ring]
  exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (p t ht) _)

#print axioms res_eq
#print axioms remainder
end
end SigmaGraph

/-! A pseudo-division identity for a cubic over a nonzero denominator controls both divisibility and exact polynomial interpolation. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
def P (d e f g t : ℤ) := d*t^3+e*t^2+f*t+g

def Fits (S : Finset ℤ) (A : ℤ → ℤ) : Prop :=
  ∃ H u w : ℚ, ∀ t∈S,(A t:ℚ)=quad H u w t

structure Data (N : ℕ) (S : Finset ℤ) (A : ℤ → ℤ) (a b c d e f g : ℤ) : Prop where
  hn : 2≤ N
  ha : Size N 30 a
  hb : Size N 30 b
  hc : Size N 30 c
  hd : Size N 30 d
  he : Size N 30 e
  hf : Size N 30 f
  hg : Size N 30 g
  nz : ∀ t∈S,Q a b c t≠0
  atPt : ∀ t∈S,A t*Q a b c t=P d e f g t

lemma Data.divide (s : Data N S A a b c d e f g) {l m n : ℤ} (z : k≠0)
    (r : ℤ → ℤ) (e₀ : ∀ t, k*P d e f g t=Q l m n t*Q a b c t+r t) :
    (∀ t∈S,Q a b c t∣r t) ∧ ((∀ t∈S,r t=0) → Fits S A) := by
  have p (t : ℤ) (ht : t∈S) : r t=Q a b c t*(k*A t-Q l m n t) := by
    have h := e₀ t
    rw [←s.atPt t ht] at h
    linear_combination -h
  refine ⟨fun t ht => ⟨_,p t ht⟩,fun h => ⟨l/k,m/k,n/k,fun t ht => ?_⟩⟩
  have m₀ : k*A t=Q l m n t :=
    sub_eq_zero.mp ((mul_eq_zero.mp ((p t ht).symm.trans (h t ht))).resolve_left (s.nz t ht))
  have m₁ : (k:ℚ)*A t=l*(t:ℚ)^2+m*t+n := by unfold Q at m₀; exact_mod_cast m₀
  have nz : (k:ℚ)≠0 := by exact_mod_cast z
  unfold quad
  field_simp
  linear_combination m₁

#print axioms Data.divide
end
end SigmaGraph

/-! Many integral specializations of a cubic divided by a quadratic force an exact polynomial graph of degree at most two, with a proviso for constant denominators. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {a b c d e f g x y z r j k : ℤ} {A : ℤ → ℤ}
lemma Data.second (s : Data N S A a b c d e f g) (z : a≠0) :
    Small N S.card ∨ Fits S A := by
  let n := a*e-b*d
  let i := a^2*f-a*d*c-n*b
  let w := a^2*g-n*c
  have hn := s.hn
  have h : Size N 61 n := (s.ha.mul s.he).sub (s.hb.mul s.hd) hn
  have hi : Size N 95 i :=
    ((((s.ha.power 2).mul s.hf).sub ((s.ha.mul s.hd).mul s.hc) hn).sub
      (h.mul s.hb) hn).weaken hn (by decide)
  have hw : Size N 95 w :=
    (((s.ha.power 2).mul s.hg).sub (h.mul s.hc) hn).weaken hn (by decide)
  obtain ⟨u,v⟩ := s.divide (l:=0) (m:=a*d) (n:=n) (pow_ne_zero 2 z)
    (fun t => i*t+w) (by intro t; unfold Q P i w n; ring)
  rcases remainder hn z s.ha s.hb s.hc hi hw s.nz u with b|⟨p,q⟩
  · exact Or.inl b
  exact Or.inr (v (by intro t _;simp [p,q]))

lemma Data.first (s : Data N S A 0 b c d e f g) (z : b≠0) :
    Small N S.card ∨ Fits S A := by
  let l := b^2*d
  let m := b^2*e-b*c*d
  let n := b^2*f-b*c*e+c^2*d
  let w := b^3*g-n*c
  have hn := s.hn
  have h : Size N 92 n :=
    (((s.hb.power 2).mul s.hf).sub ((s.hb.mul s.hc).mul s.he) hn).add
      ((s.hc.power 2).mul s.hd) hn
  have hw : Size N 256 w :=
    (((s.hb.power 3).mul s.hg).sub (h.mul s.hc) hn).weaken hn (by decide)
  obtain ⟨u,v⟩ := s.divide (l:=l) (m:=m) (n:=n) (pow_ne_zero 3 z)
    (fun _ => w) (by intro t; unfold Q P w l m n; ring)
  by_cases p : w=0
  · exact Or.inr (v (fun _ _ => p))
  exact Or.inl (few (Or.inr z) p hw u)

theorem Data.alternative (s : Data N S A a b c d e f g)
    (constant_case : a=0 → b=0 → d=0) :
    Small N S.card ∨ Fits S A := by
  by_cases p : a=0
  case neg => exact s.second p
  by_cases q : b=0
  case neg => subst a;exact s.first q
  have w := constant_case p q
  subst a b d
  rcases S.eq_empty_or_nonempty with h|⟨t,ht⟩
  · exact Or.inl (Or.inl (by simp [h]))
  have z : c≠0 := by simpa [Q] using s.nz t ht
  exact Or.inr ((s.divide (l:=e) (m:=f) (n:=g) z (fun _ => 0)
    (by intro r;unfold P Q;ring)).2 (fun _ _ => rfl))

#print axioms Data.second
#print axioms Data.first
#print axioms Data.alternative
end
end SigmaGraph

/-! Clear the cube of the integer scale in the first transition. Its denominator cannot vanish at any positive integer base. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y u v w k m X Y A B t : ℤ}
structure Chart (N : ℕ) where
  x : ℤ
  y : ℤ
  u : ℤ
  v : ℤ
  k : ℤ
  w : ℤ
  m : ℤ
  hn : 2≤ N
  nz : m≠0
  hx : Size N 3 x
  hy : Size N 3 y
  hu : Size N 4 u
  hv : Size N 4 v
  hk : Size N 6 k
  hw : Size N 7 w
  hm : Size N 4 m

namespace Chart
variable (s : Chart N)

def a := s.m*(s.v^2-s.u^2)
def b := s.m^2*(2*s.y*s.v-2*s.x*s.u-s.u)
def c := s.m^3*(s.y^2-s.x^2-s.x-1)
def d := -s.w*s.v^2
def e := s.m*(s.u^2-s.k*s.v^2-2*s.w*s.y*s.v)
def f := s.m^2*(2*s.x*s.u+s.u-2*s.k*s.y*s.v-s.w*s.y^2)
def g := s.m^3*(s.x^2+s.x-s.k*s.y^2)

lemma const_case (ha : s.a=0) (hb : s.b=0) : s.d=0 := by
  have p := (mul_eq_zero.mp ha).resolve_left s.nz
  have q := (mul_eq_zero.mp hb).resolve_left (pow_ne_zero 2 s.nz)
  have e : s.v=0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp p) with h|h
    · have r : (2*s.y-2*s.x-1)*s.u=0 := by rw [h] at q;linear_combination q
      rw [h]
      exact (mul_eq_zero.mp r).resolve_left (by omega)
    have r : (-2*s.y-2*s.x-1)*s.u=0 := by rw [h] at q;linear_combination q
    simp [h,(mul_eq_zero.mp r).resolve_left (by omega)]
  simp [d,e]

lemma value (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t) :
    Q s.a s.b s.c t=s.m^3*(Y^2-X^2-X-1) := by
  unfold Q a b c
  linear_combination s.m*(s.m*X+(s.m*s.x+s.u*t)+s.m)*px -
    s.m*(s.m*Y+(s.m*s.y+s.v*t))*py

lemma den (hx : 0< X) (hy : 0< Y)
    (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t) :
    Q s.a s.b s.c t≠0 := by
  rw [s.value px py]
  apply mul_ne_zero (pow_ne_zero 3 s.nz)
  rcases le_or_gt Y X with h|h
  · nlinarith
  nlinarith [show X+1≤ Y by omega]

end Chart

#print axioms Chart.const_case
#print axioms Chart.value
#print axioms Chart.den
end
end SigmaGraph

/-! Every integral specialization on the rational line satisfies the claimed cubic quotient, including at the reference point. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y u v w k m X Y A B t : ℤ}
namespace Chart
variable (s : Chart N)

lemma formula (px : s.m*X=s.m*s.x+s.u*t) (py : s.m*Y=s.m*s.y+s.v*t)
    (pk : s.m*(B-A)=s.m*s.k+s.w*t)
    (p : B*Y^2+1=(A+1)*(X^2+X+1)) :
    A*Q s.a s.b s.c t=P s.d s.e s.f s.g t := by
  rw [s.value px py]
  unfold P d e f g
  linear_combination s.m^3*p+s.m*(s.m*X+s.m*s.x+s.u*t+s.m)*px-
    (s.m*Y)^2*pk-(s.m*s.k+s.w*t)*(s.m*Y+s.m*s.y+s.v*t)*py

lemma pack {A : ℤ → ℤ} (h : ∀ t∈S, ∃ X Y B : ℤ, 0< X ∧ 0< Y ∧
      s.m*X=s.m*s.x+s.u*t ∧ s.m*Y=s.m*s.y+s.v*t ∧
      s.m*(B-A t)=s.m*s.k+s.w*t ∧ B*Y^2+1=(A t+1)*(X^2+X+1)) :
    Data N S A s.a s.b s.c s.d s.e s.f s.g := by
  have hn := s.hn
  have p := twoSize hn
  have z : Size N 0 1 := by simp [Size]
  refine ⟨hn,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (s.hm.mul ((s.hv.power 2).sub (s.hu.power 2) hn)).weaken hn (by decide)
  · exact ((s.hm.power 2).mul ((((p.mul s.hy).mul s.hv).sub
      ((p.mul s.hx).mul s.hu) hn).sub s.hu hn)).weaken hn (by decide)
  · exact ((s.hm.power 3).mul ((((s.hy.power 2).sub (s.hx.power 2) hn).sub
      s.hx hn).sub z hn)).weaken hn (by decide)
  · exact (s.hw.neg.mul (s.hv.power 2)).weaken hn (by decide)
  · exact (s.hm.mul (((s.hu.power 2).sub (s.hk.mul (s.hv.power 2)) hn).sub
      (((p.mul s.hw).mul s.hy).mul s.hv) hn)).weaken hn (by decide)
  · exact ((s.hm.power 2).mul (((((p.mul s.hx).mul s.hu).add s.hu hn).sub
      (((p.mul s.hk).mul s.hy).mul s.hv) hn).sub (s.hw.mul (s.hy.power 2)) hn)).weaken hn (by decide)
  · exact ((s.hm.power 3).mul (((s.hx.power 2).add s.hx hn).sub
      (s.hk.mul (s.hy.power 2)) hn)).weaken hn (by decide)
  · intro t ht
    obtain ⟨X,Y,B,hx,hy,px,py,_⟩ := h t ht
    exact s.den hx hy px py
  intro t ht
  obtain ⟨X,Y,B,_,_,px,py,pk,p⟩ := h t ht
  exact s.formula px py pk p

end Chart

#print axioms Chart.formula
#print axioms Chart.pack
end
end SigmaGraph

/-! Five points suffice to test the degree-four transition polynomial. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {x y a b u v h k H : ℚ}
open Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47583886fc5d1cd6d437f2e13443badd31c0e694/proofs/opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2.H1.lean#L147-L157 (via LTS Wiki)
private lemma eq_zero_of_five_roots {P : Polynomial ℚ} (hdeg : P.natDegree ≤ 4)
    (R : Finset ℚ) (hcard : 5 ≤ R.card) (hroots : ∀ r ∈ R, P.IsRoot r) :
    P = 0 := by
  by_contra hne
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    exact (Polynomial.mem_roots hne).mpr (hroots r (Finset.mem_def.mpr hr))
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega


lemma extend (p : 5≤ S.card)
    (e : ∀ t∈S, quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t)) :
    Panel x y a b u v h k H := by
  let F : Polynomial ℚ :=
    (C H*X^2+C k*X+C b)*(C y+C v*X)^2+1-
    (C H*X^2+C h*X+C a+1)*((C x+C u*X)^2+(C x+C u*X)+1)
  have b₁ : F.natDegree≤4 := by
    unfold F
    compute_degree!
  have ev (t : ℚ) : F.eval t=0 ↔
      quad H k b t*(y+v*t)^2+1=(quad H h a t+1)*D (x+u*t) := by
    simp [F,quad,D,sub_eq_zero]
  have r : 5≤(S.image (fun z : ℤ => (z:ℚ))).card := by
    rw [card_image_of_injective _ Int.cast_injective]
    exact p
  have z := eq_zero_of_five_roots b₁ _ r (by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact (ev j).mpr (e j hj))
  intro t
  exact (ev t).mp (by rw [z,eval_zero])

#print axioms extend
end
end SigmaGraph

/-! Four consecutive prime pairs and their natural integer height bounds in the quintic box. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
def Box (N : ℕ) (a q : ℕ → ℕ) : Prop :=
  (∀ i≤3, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
    a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) ∧
  (∀ i<3, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

structure Series (N : ℕ) where
  a : ℕ → ℕ
  q : ℕ → ℕ
  mem : Box N a q

namespace Series
variable (r : Series N)

def step (i : ℕ) := (r.a i:ℤ)-r.a 0

lemma start (hn : 2≤ N) : Start r.q r.a := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have w := (r.mem.1 i hi).2.2.2.2.2.2.1
    omega
  · intro i hi
    obtain ⟨_,p,_,_,_,_,x,_⟩ := r.mem.1 i hi
    exact p.odd_of_ne_two (by omega)
  · exact fun i hi => (r.mem.1 i hi).2.2.2.2.1
  · intro i hi eq
    obtain ⟨p,t,k,_⟩ := r.mem.1 i hi.le
    have e := r.mem.2 i hi
    rw [←eq] at e
    have d : r.q i∣r.a i := by
      have z : r.a i+r.q i*((r.a i+1)*(r.q i+1))=r.q i*(r.a (i+1)*r.q i) := by
        linarith only [e]
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,z⟩
    exact k ((Nat.prime_dvd_prime_iff_eq t p).mp d).symm
  · exact fun i hi => (r.mem.1 i hi).1.pos
  obtain ⟨p,_,_,_,_,w,_⟩ := r.mem.1 1 (by decide)
  exact p.odd_of_ne_two (by omega)

lemma sizes (hn : 2≤ N) (hi : i≤3) :
    Size N 3 (r.q i) ∧ Size N 5 (r.a i) := by
  obtain ⟨p,t,_,_,_,_,_,s⟩ := r.mem.1 i hi
  have u := (Nat.le_mul_of_pos_left _ p.pos).trans s
  have v := (Nat.le_mul_of_pos_right _ (pow_pos t.pos 2)).trans s
  have bound : r.q i≤ N^3 := by
    by_contra! e
    have w := Nat.pow_lt_pow_left e (by decide : 2≠0)
    rw [←pow_mul] at w
    exact w.not_ge (u.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  unfold Size
  rw [abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast And.intro bound v

lemma steps (hn : 2≤ N) (hi : i≤3) : Size N 6 (r.step i) :=
  (r.sizes hn hi).2.sub (r.sizes hn (i:=0) (by decide)).2 hn

end Series

#print axioms Series.start
#print axioms Series.sizes
#print axioms Series.steps
end
end SigmaGraph

/-! An integer parameter taken from one varying base clears every affine interpolation formula simultaneously. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def moveQ (r s : Series N) (j : ℕ) : ℤ := (s.q j:ℤ)-r.q j
def shift (r s : Series N) (j : ℕ) : ℤ := s.step j-r.step j

structure Aligned (r s w : Series N) (m t : ℤ) : Prop where
  bases : ∀ i≤3, m*(w.q i:ℤ)=m*r.q i+moveQ r s i*t
  steps : ∀ i≤3, m*w.step i=m*r.step i+shift r s i*t

lemma line_chart (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0)
    (e : ∀ t∈S,Aligned r s (F t) (moveQ r s j) t) :
    Small N S.card ∨ Fits S (fun t => (F t).a 0) := by
  have base (i : ℕ) (hi : i≤3) : Size N 4 (moveQ r s i) :=
    (s.sizes hn hi).1.sub (r.sizes hn hi).1 hn
  let C : Chart N :=
    ⟨r.q 0,r.q 1,moveQ r s 0,moveQ r s 1,r.step 1,shift r s 1,moveQ r s j,hn,nz,
    (r.sizes hn (i:=0) (by decide)).1,(r.sizes hn (i:=1) (by decide)).1,
    base 0 (by decide),base 1 (by decide),r.steps hn (by decide),
    (s.steps hn (i:=1) (by decide)).sub (r.steps hn (i:=1) (by decide)) hn,base j hj⟩
  refine (C.pack ?_).alternative C.const_case
  intro t ht
  have p := (F t).start hn
  have f := e t ht
  refine ⟨(F t).q 0,(F t).q 1,(F t).a 1,?_,?_,f.bases 0 (by decide),
    f.bases 1 (by decide),f.steps 1 (by decide),?_⟩
  · have u := p.big 0 (by decide)
    omega
  · have u := p.big 1 (by decide)
    omega
  exact_mod_cast (F t).mem.2 0 (by decide)

lemma fraction {x y z : ℤ} (n : m≠0) (e : m*x=m*y+z*t) :
    (x:ℚ)=y+(z:ℚ)/m*t := by
  have u : (m:ℚ)≠0 := by exact_mod_cast n
  have f : (m:ℚ)*x=m*y+z*t := by exact_mod_cast e
  field_simp
  linear_combination f

#print axioms line_chart
#print axioms fraction
end
end SigmaGraph

/-! The same quadratic term occurs in every cofactor. Five points then force a stationary base at every coordinate. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
lemma samples (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0)
    (e : ∀ t∈S,Aligned r s (F t) (moveQ r s j) t) (o : 0∈S) (fr : F 0=r) :
    Small N S.card := by
  rcases line_chart hn hj nz e with z|⟨H,u,b,p⟩
  · exact z
  by_cases h : S.card≤4
  · exact Or.inl h
  let m := moveQ r s j
  let U (i : ℕ) := (moveQ r s i:ℚ)/m
  let J (i : ℕ) := u+(shift r s i:ℚ)/m
  have at₀ : b=r.a 0 := by simpa [fr,quad] using (p 0 o).symm
  have bases (t : ℤ) (ht : t∈S) (i : ℕ) (hi : i≤3) :
      ((F t).q i:ℚ)=r.q i+U i*t := by
    simpa only [Int.cast_natCast] using fraction nz ((e t ht).bases i hi)
  have cof (t : ℤ) (ht : t∈S) (i : ℕ) (hi : i≤3) :
      ((F t).a i:ℚ)=quad H (J i) (r.a i) t := by
    have y := fraction nz ((e t ht).steps i hi)
    have x := p t ht
    rw [at₀] at x
    unfold Series.step at y
    unfold quad J m at *
    push_cast at y x
    linear_combination x+y
  have w : Holds r.q r.a U J H := by
    intro i hi
    apply extend (S:=S) (by omega)
    intro t ht
    rw [←cof t ht i hi.le,←cof t ht _ hi,←bases t ht i hi.le,←bases t ht _ hi]
    unfold D
    exact_mod_cast (F t).mem.2 i hi
  have z := w.rigid (r.start hn) hj
  have n : (m:ℚ)≠0 := by exact_mod_cast nz
  exact (n ((div_eq_zero_iff.mp z).resolve_right n)).elim

#print axioms samples
end
end SigmaGraph

/-! The first three bases already pin the first cofactor in the quintic box. Matching all bases therefore recovers every entry. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def Same (r s : Series N) : Prop := ∀ i≤3,r.q i=s.q i ∧ r.a i=s.a i

lemma recover_all (h : ∀ i≤3,r.q i=s.q i) : Same r s := by
  obtain ⟨_,_,_,_,_,_,nx,w⟩ := r.mem.1 0 (by decide)
  obtain ⟨_,py,_,_,my,_,ny,_⟩ := r.mem.1 1 (by decide)
  obtain ⟨_,pz,_,_,mz,_,nz,_⟩ := r.mem.1 2 (by decide)
  have b := (s.mem.1 0 (by decide)).2.2.2.2.2.2.2
  have f := s.mem.2 0 (by decide)
  have g := s.mem.2 1 (by decide)
  rw [←h 0 (by decide)] at b
  rw [←h 0 (by decide),←h 1 (by decide)] at f
  rw [←h 1 (by decide),←h 2 (by decide)] at g
  have t : r.a 0=s.a 0 :=
    SigmaShape.recover_unique nx ny nz py my pz mz w b
      (r.mem.2 0 (by decide)) (r.mem.2 1 (by decide)) f g
  intro i hi
  refine ⟨h i hi,?_⟩
  induction i with
  | zero => exact t
  | succ i ih =>
    have e := s.mem.2 i hi
    rw [←h i (by omega),←h _ hi,←ih (by omega)] at e
    have pos := (r.mem.1 (i+1) hi).2.1.pos
    exact Nat.eq_of_mul_eq_mul_right (pow_pos pos 2)
      (Nat.add_right_cancel ((r.mem.2 i hi).trans e.symm))

lemma Aligned.same {v : Series N} (n : m≠0)
    (p : Aligned r s w m t) (q : Aligned r s v m t) : Same w v := by
  apply recover_all
  intro i hi
  exact_mod_cast (mul_left_cancel₀ n ((p.bases i hi).trans (q.bases i hi).symm))

#print axioms recover_all
#print axioms Aligned.same
end
end SigmaGraph

/-! Enumerate a representative for each attained integer base displacement. This also handles lines of unrestricted rational height. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
theorem aligned_list (hn : 2≤ N) (hj : j≤3) (nz : moveQ r s j≠0) :
    ∃ T : Finset (Series N), Small N T.card ∧
      ∀ w, Aligned r s w (moveQ r s j) (moveQ r w j) → ∃ v∈T,Same w v := by
  let E (t : ℤ) := ∃ w,Aligned r s w (moveQ r s j) t
  have zero : Aligned r s r (moveQ r s j) 0 := by
    constructor <;> intros <;> simp
  let T := (Icc (-(N:ℤ)^4) ((N:ℤ)^4)).filter E
  let F (t : ℤ) := if t=0 then r else if h : E t then Classical.choose h else r
  have o : 0∈T := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by simp,by positivity⟩,r,zero⟩
  have f (t : ℤ) (ht : t∈T) : Aligned r s (F t) (moveQ r s j) t := by
    by_cases e : t=0
    · subst t
      simpa [F] using zero
    have ex := (mem_filter.mp ht).2
    unfold F
    simp only [e,ex,↓reduceIte,↓reduceDIte]
    exact Classical.choose_spec ex
  have b := samples hn hj nz f o (by simp [F])
  refine ⟨T.image F,b.mono card_image_le,fun w p => ?_⟩
  have u : Size N 4 (moveQ r w j) := (w.sizes hn hj).1.sub (r.sizes hn hj).1 hn
  have v : moveQ r w j∈T := mem_filter.mpr
    ⟨mem_Icc.mpr (abs_le.mp u),w,p⟩
  exact ⟨_,mem_image_of_mem F v,Aligned.same nz p (f _ v)⟩

#print axioms aligned_list
end
end SigmaGraph

/-! The observation keeps the four bases and the cofactor differences from the first row. It does not retain the first cofactor. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
abbrev Obs := Fin 4 × Bool → ℚ

def observe (a q : ℕ → ℕ) (i : Fin 4 × Bool) : ℚ :=
  if i.2 then (a i.1:ℚ)-a 0 else (q i.1:ℚ)

def Lives (p d : Obs) (r : Series N) : Prop :=
  ∃ t : ℚ,observe r.a r.q=p+t • d

variable {p d : Obs}

lemma aligned (hj : j≤3) (hr : Lives p d r) (hs : Lives p d s) (hw : Lives p d w) :
    Aligned r s w (moveQ r s j) (moveQ r w j) := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hs
  obtain ⟨z,hz⟩ := hw
  have col (i : Fin 4 × Bool) :
      ((s.q j:ℚ)-r.q j)*(observe w.a w.q i-observe r.a r.q i)=
      (observe s.a s.q i-observe r.a r.q i)*((w.q j:ℚ)-r.q j) := by
    let l : Fin 4 × Bool := (⟨j,Nat.lt_succ_of_le hj⟩,false)
    change (observe s.a s.q l-observe r.a r.q l)*(observe w.a w.q i-observe r.a r.q i)=
      (observe s.a s.q i-observe r.a r.q i)*(observe w.a w.q l-observe r.a r.q l)
    rw [hx,hy,hz]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  constructor
  · intro i hi
    apply Int.cast_injective (α:=ℚ)
    unfold moveQ
    push_cast
    have e := col (⟨i,Nat.lt_succ_of_le hi⟩,false)
    simp only [observe,Bool.false_eq_true,↓reduceIte] at e
    linear_combination e
  intro i hi
  apply Int.cast_injective (α:=ℚ)
  unfold moveQ shift Series.step
  push_cast
  have e := col (⟨i,Nat.lt_succ_of_le hi⟩,true)
  simp only [observe,↓reduceIte] at e
  linear_combination e

theorem lines (hn : 2≤ N) (p d : Obs) :
    ∃ T : Finset (Series N), Small N T.card ∧
      ∀ w, Lives p d w → ∃ v∈T,Same w v := by
  by_cases h : ∃ r : Series N,Lives p d r
  case neg => exact ⟨∅,Or.inl (by simp),fun w hw => (h ⟨w,hw⟩).elim⟩
  obtain ⟨r,hr⟩ := h
  by_cases b : ∃ s : Series N,Lives p d s ∧ ∃ j≤3,moveQ r s j≠0
  · obtain ⟨s,hs,j,hj,h⟩ := b
    obtain ⟨T,b,g⟩ := aligned_list hn hj h
    exact ⟨T,b,fun w hw => g w (aligned hj hr hs hw)⟩
  refine ⟨{r},Or.inl (by simp),fun w hw => ⟨r,mem_singleton_self _,?_⟩⟩
  apply recover_all
  intro i hi
  have e : moveQ r w i=0 := by_contra (fun ne => b ⟨w,hw,i,hi,ne⟩)
  exact_mod_cast sub_eq_zero.mp e

#print axioms aligned
#print axioms lines
end
end SigmaGraph

/-! Uniform small candidate sets for one affine line or for a finite collection of lines. Constants and direction vectors can depend on the box. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ} {S : Finset ℤ} {i j : ℕ} {m t : ℤ}
variable {r s w : Series N} {F : ℤ → Series N}
def pair (a q : ℕ → ℕ) : ℤ × ℤ := ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0)

theorem single (hn : 2≤ N) (p d : Obs) :
    ∃ T : Finset (ℤ × ℤ), Small N T.card ∧
      ∀ a q, Box N a q → (∃ t : ℚ,observe a q=p+t • d) → pair a q∈T := by
  obtain ⟨T,b,g⟩ := lines hn p d
  refine ⟨T.image (fun x => pair x.a x.q),b.mono card_image_le,fun a q h l => ?_⟩
  obtain ⟨y,hy,e⟩ := g ⟨a,q,h⟩ l
  have f : q 0=y.q 0 ∧ a 0=y.a 0 := e 0 (by decide)
  have k : q 1=y.q 1 ∧ a 1=y.a 1 := e 1 (by decide)
  exact mem_image.mpr ⟨y,hy,by simp [pair,f.1,f.2,k.1,k.2]⟩

def Covers (L : Finset (Obs × Obs)) (a q : ℕ → ℕ) : Prop :=
  ∃ l∈L,∃ t : ℚ,observe a q=l.1+t • l.2

theorem family {d : ℕ} (hd : 0< d) :
    ∃ C : ℕ, ∀ N≥2, ∀ L : Finset (Obs × Obs), ∃ T : Finset (ℤ × ℤ),
      T.card^d≤ L.card^d*(C*N) ∧ ∀ a q, Box N a q → Covers L a q → pair a q∈T := by
  obtain ⟨C,e⟩ := uniform hd
  refine ⟨C,fun N hn L => ?_⟩
  rcases L.eq_empty_or_nonempty with rfl|p
  · refine ⟨∅,le_of_eq (by simp [zero_pow hd.ne']),?_⟩
    simp [Covers]
  choose T h using fun l : Obs × Obs => single hn l.1 l.2
  obtain ⟨i,_,m⟩ := L.exists_max_image (fun j => (T j).card) p
  refine ⟨L.biUnion T,?_,?_⟩
  · have b : (L.biUnion T).card≤ L.card*(T i).card := by
      apply card_biUnion_le.trans
      simpa using (sum_le_sum m)
    apply (Nat.pow_le_pow_left b d).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (e N _ hn (h i).1)
  rintro a q u ⟨l,v,w⟩
  exact mem_biUnion.mpr ⟨l,v,(h l).2 a q u w⟩

#print axioms single
#print axioms family
end
end SigmaGraph

/-! Any covered window of three consecutive transitions suffices. A power saving for the number of lines yields a power saving for the common list of differences. -/

namespace SigmaGraph
noncomputable section
open Finset
open scoped Classical

variable {N : ℕ}
theorem hit (h : ℕ) :
    ∃ B : ℕ, ∀ N≥ B, ∀ L : Finset (Obs × Obs), L.card^(h+1)≤ N^h →
      ∃ T : Finset (ℤ × ℤ), T.card^(3*h+2+1)≤ N^(3*h+2) ∧
      ∀ k : ℕ, ∀ a q : ℕ → ℕ,
      (∀ i≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
        a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
      (∀ i< k+1, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      (∃ j, j+3≤ k+1 ∧ Covers L (fun i => a (j+i)) (fun i => q (j+i))) →
      ∃ i< k,((q (i+1):ℤ)-q i,(a (i+1):ℤ)-a i)∈T := by
  obtain ⟨C,f⟩ := family (show 0<(h+1)*3 by omega)
  refine ⟨max C 2,fun N hn L l => ?_⟩
  obtain ⟨T,b,e⟩ := f N (by omega) L
  refine ⟨T,?_,?_⟩
  · rw [show 3*h+2+1=(h+1)*3 by omega,show 3*h+2=h*3+2 by omega]
    apply b.trans
    rw [pow_add,pow_mul L.card,pow_mul N, sq]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left l 3) (Nat.mul_le_mul_right _ (by omega))
  rintro k a q u v ⟨j,hj,l⟩
  have w : Box N (fun i => a (j+i)) (fun i => q (j+i)) := by
    refine ⟨fun i hi => u (j+i) (by omega),?_⟩
    intro i hi
    simpa only [Nat.add_assoc] using v (j+i) (by omega)
  exact ⟨j,by omega,e _ _ w l⟩

#print axioms hit
end
end SigmaGraph
