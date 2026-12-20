import SigmaHazelPaper
import SigmaInletPaper

/-! A ninth-power test on quartic paths via 18th-power divisibility and three successive contacts. -/

/-! At a nonincreasing slope order the cleared norm must pay for a small quadratic coefficient. -/

namespace SigmaHolly
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable (w : Contact c d h s x y a z u v)
include w

lemma cost (r : ord d ≤ ord c) :
    6*ord d ≤ ord h+2*ord u := by
  by_cases t₀ : ord d=0
  · omega
  have t : Deep p (ord d) d := .of_le le_rfl
  have j : Deep p (ord d) c := .of_le r
  have m : Deep p (ord d) z := by
    rw [w.diff]
    exact (t.right x).sub (j.right y)
  have n : Deep p (2*ord d) u := by
    rw [w.norm,sq,sq,two_mul]
    exact ((m.mul m).add (m.mul t)).add (t.mul t)
  have r₀ := n.le w.nonzero.1
  have k : Deep p (6*ord d) (u^2*(h*y^2)) := by
    have s₀ := (Deep.of_le (p:=p) (x:=d^4) (order_pow w.right 4).ge)
    rw [show u^2*(h*y^2)=((a+1)*d^2)*u^2-d^4*u+d^4*c*(2*z+d)*y by
      linear_combination u^2*w.cofactor - u*y*w.slope - (u-c*(2*z+d)*y)*w.product]
    have e₀ := ((t.mul t).left (a+1)).mul (n.mul n)
    rw [sq,sq]
    exact ((e₀.down (by omega)).sub ((s₀.mul n).down (by omega))).add
      ((((s₀.mul j).mul ((m.left 2).add t)).right y).down (by omega))
  have g := k.le (mul_ne_zero (pow_ne_zero 2 w.nonzero.1)
    (mul_ne_zero w.quad (pow_ne_zero 2 w.value)))
  rw [padicValInt.mul (pow_ne_zero 2 w.nonzero.1) (mul_ne_zero w.quad (pow_ne_zero 2 w.value)),
    order_pow w.nonzero.1,padicValInt.mul w.quad (pow_ne_zero 2 w.value),
    order_pow w.value,w.unit (by omega)] at g
  omega

lemma combined : 18*ord d ≤ 9*ord h+4*ord c+2*ord u := by
  rcases le_or_gt (ord d) (ord c) with r|r
  · have := cost w r
    have := w.fall r
    omega
  have := w.rise r
  omega

#print axioms cost
#print axioms combined
end
end SigmaHolly

/-! A bounded translated zero improves the exponent for the product of two consecutive slopes. -/

namespace SigmaHolly
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L : ℤ}
variable (w : Contact c d h s x y a z u v)
include w

theorem divides : d^18 ∣ h^9*c^4*u^2 := by
  have m := pow_ne_zero 18 w.right
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero 9 w.quad)
    (pow_ne_zero 4 w.left)) (pow_ne_zero 2 w.nonzero.1)
  rw [←Int.natAbs_dvd_natAbs,←Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr m) (Int.natAbs_ne_zero.mpr n)]
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    change padicValInt p (d^18) ≤ padicValInt p (h^9*c^4*u^2)
    rw [order_pow w.right,padicValInt.mul
      (mul_ne_zero (pow_ne_zero 9 w.quad) (pow_ne_zero 4 w.left)) (pow_ne_zero 2 w.nonzero.1),
      padicValInt.mul (pow_ne_zero 9 w.quad) (pow_ne_zero 4 w.left),
      order_pow w.quad,order_pow w.left,order_pow w.nonzero.1]
    exact combined w
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

lemma norm_bound (t : |z|≤18*|d|) : |u|≤343*|d|^2 := by
  rw [abs_of_pos w.pos,w.norm]
  have e := pow_le_pow_left₀ (abs_nonneg z) t 2
  have j := mul_le_mul_of_nonneg_right t (abs_nonneg d)
  rw [←abs_mul] at j
  nlinarith only [e,sq_abs z,sq_abs d,(le_abs_self _).trans j]

theorem gain (t : |z|≤18*|d|) :
    |c*d|^14 ≤ 343^2*|h*c^2|^9 := by
  have n := mul_ne_zero (mul_ne_zero (pow_ne_zero 9 w.quad)
    (pow_ne_zero 4 w.left)) (pow_ne_zero 2 w.nonzero.1)
  have j := Int.le_of_dvd (abs_pos.mpr n) (show |d^18| ∣ |h^9*c^4*u^2| by
    rw [abs_of_nonneg (show 0≤ d^18 by positivity),dvd_abs]
    exact divides w)
  rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_pow] at j
  have k := j.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg u) (norm_bound w t) 2) (by positivity))
  rw [abs_mul,abs_mul,abs_pow]
  apply le_of_mul_le_mul_right _ (show 0< |d|^4 by have := abs_pos.mpr w.right;positivity)
  convert mul_le_mul_of_nonneg_left k (pow_nonneg (abs_nonneg c) 14) using 1 <;> ring

#print axioms divides
#print axioms norm_bound
#print axioms gain
end
end SigmaHolly

/-! The rational change of variable at a sample has slope given by the quotient of the integral leading coefficients. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}

structure Site (L : ℤ) (t : ℕ) (f : Frame) where
  base : ℤ[X]
  other : ℤ[X]
  q : ℕ
  a : ℕ
  large : 3≤ a
  positive : q≠0
  unit : Int.gcd base.leadingCoeff (q:ℤ)=1
  degree : Quartic f
  model : IntegralRow f L base other
  record : Record f t q a

namespace Site
variable (x : Site L t f) (y : Site L t g)

def c := x.base.leadingCoeff

lemma nz : x.c≠0 := leading x.model.base (by rw [x.degree.linear];decide)

def slope : ℚ := (y.c:ℚ)/(x.c:ℚ)

lemma slope_ne : x.slope y≠0 :=
  div_ne_zero (by exact_mod_cast y.nz) (by exact_mod_cast x.nz)

lemma big : 3≤(chart f).eval (x.q:ℚ) := by
  rw [x.degree.value x.record]
  exact_mod_cast x.large

lemma transport (e : start g=finish f) (l : ℚ) :
    nextVal (chart f) l=state (chart g) (x.slope y*(l-x.q)+y.q) := by
  let w := (l-x.q)/(x.c:ℚ)
  let u := (t:ℚ)+w
  have a : f.1.eval u=l := by
    rw [show u=(t:ℚ)+w from rfl,line x.model.base x.degree.linear x.record.1]
    change (x.c:ℚ)*((l-x.q)/(x.c:ℚ))+x.q=l
    have z : (x.c:ℚ)≠0 := by exact_mod_cast x.nz
    field_simp
    ring
  have b : g.1.eval u=x.slope y*(l-x.q)+y.q := by
    rw [show u=(t:ℚ)+w from rfl,line y.model.base y.degree.linear y.record.1]
    unfold slope w c
    ring
  have m := congrArg (Polynomial.eval u) e.symm
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
    ←x.degree.recover,←y.degree.recover,eval_comp,a,b] at m
  exact m
end Site

#print axioms Site
#print axioms Site.c
#print axioms Site.nz
#print axioms Site.slope
#print axioms Site.slope_ne
#print axioms Site.big
#print axioms Site.transport
end
end SigmaHolly

/-! In three consecutive transitions one pair of slopes satisfies the strict improvement from two thirds to nine fourteenths. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}

namespace Site
variable (x : Site L t f) (y : Site L t g)
variable (x₀ : Site L t f₀) (x₁ : Site L t f₁) (x₂ : Site L t f₂) (x₃ : Site L t f₃)

lemma improve (e : start g=finish f)
    (b : |(x.q:ℚ)-(y.q:ℚ)/x.slope y|≤18) :
    |x.c*y.c|^14≤343^2*|L|^9 := by
  obtain ⟨s,z,u,v,w⟩ := contact x.degree y.degree x.model y.model e x.record y.record
    y.positive y.unit
  conv_rhs => rw [←x.model.product]
  apply gain w
  change |z|≤18*|y.c|
  have j : (z:ℚ)=((x.q:ℚ)-(y.q:ℚ)/x.slope y)*y.c := by
    rw [w.diff]
    push_cast
    change (y.c:ℚ)*x.q-x.c*y.q=_
    rw [slope,div_div_eq_mul_div]
    have t₀ : (y.c:ℚ)≠0 := by exact_mod_cast y.nz
    field_simp
  have m := mul_le_mul_of_nonneg_right b (abs_nonneg (y.c:ℚ))
  rw [←abs_mul,←j] at m
  exact_mod_cast m

theorem product (e : start f₁=finish f₀)
    (d : start f₂=finish f₁) (l : start f₃=finish f₂) :
    |x₀.c*x₁.c|^14≤343^2*|L|^9 ∨ |x₁.c*x₂.c|^14≤343^2*|L|^9 ∨
    |x₂.c*x₃.c|^14≤343^2*|L|^9 := by
  rcases SigmaInlet.three_shifts x₀.degree.degree x₁.degree.degree x₂.degree.degree
    x₃.degree.degree x₀.big x₁.big x₂.big (x₀.slope_ne x₁) (x₁.slope_ne x₂)
    (x₂.slope_ne x₃) (x₀.transport x₁ e) (x₁.transport x₂ d) (x₂.transport x₃ l) with u|u|u
  · exact .inl (x₀.improve x₁ e (by linarith))
  · exact .inr (.inl (x₁.improve x₂ d u.le))
  · exact .inr (.inr (x₂.improve x₃ l u.le))
end Site

#print axioms Site.improve
#print axioms Site.product
end
end SigmaHolly

/-! At one end of a selected edge the tenth power of the slope is controlled by the ninth power of the quadratic coefficient. -/

namespace SigmaHolly
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L : ℤ}
variable {m n A B C H D : ℤ}

def Light (c h : ℤ) := |c|^10≤343^2*|h|^9

lemma pick (p : |c*d|^14≤343^2*|L|^9) (w : h*c^2=L) (x : c≠0)
    (t : |c|≤|d|) : Light c h := by
  have m := pow_le_pow_left₀ (by positivity : 0≤|c| *|c|)
    (mul_le_mul_of_nonneg_left t (abs_nonneg c)) 14
  rw [abs_mul,←w,abs_mul,abs_pow] at p
  have := abs_pos.mpr x
  unfold Light
  apply le_of_mul_le_mul_right _ (show 0< |c|^18 by positivity)
  convert m.trans p using 1 <;> ring

lemma choose (p : |c*d|^14≤343^2*|L|^9) (w : h*c^2=L) (r : s*d^2=L)
    (x : c≠0) (y : d≠0) : Light c h ∨ Light d s := by
  rcases le_total |c| |d| with t|t
  · exact .inl (pick p w x t)
  · exact .inr (pick (by rwa [mul_comm d c]) r y t)

lemma Light.coarse (l : Light c h) (p : c≠0) : |c|≤4*|h| := by
  have a : 1≤|c| := by have := abs_pos.mpr p;omega
  unfold Light at l
  apply le_of_pow_le_pow_left₀ (show (9:ℕ)≠0 by decide) (by positivity)
  calc
    _ ≤ |c|^10 := by
      rw [pow_succ _ 9]
      exact le_mul_of_one_le_right (by positivity) a
    _ ≤ _ := l
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

#print axioms Light
#print axioms pick
#print axioms choose
#print axioms Light.coarse
end
end SigmaHolly

/-! Absorb the linear contact error when the next base exceeds sixty-four slope units. -/

namespace SigmaHolly
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L : ℤ}
variable {m n A B C H D : ℤ}

lemma Light.large (l : Light c h) (w : Contact c d h s x y a z u v)
    (e : 3≤ a) (p : 64*|d|≤ y) : |h| *y^2 ≤ 4*a*|d|^2 := by
  have yd : 0< y := by have := abs_pos.mpr w.right;omega
  have b : 8*|c| *|d|≤|h| *y :=
    calc
      _ ≤ 32*|h| *|d| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg d)
        linarith only [l.coarse w.left]
      _ ≤ _ := by
        rw [mul_right_comm,mul_comm 32]
        nlinarith only [mul_le_mul_of_nonneg_left p (abs_nonneg h),
          mul_nonneg (abs_nonneg h) (abs_nonneg d)]
  linarith only [w.coarse (by omega) yd.le,mul_le_mul_of_nonneg_right b yd.le,
    mul_le_mul_of_nonneg_right e (sq_nonneg |d|)]

lemma cancel_powers (pc : 0< C) (pd : 0< D) (py : 0< y)
    (hc : 0≤ H) (px : 0≤ x) (pb : 0≤ B)
    (l : C^10≤343^2*H^9) (s : H*y^2≤4*a*D^2)
    (j : D*x≤2*C*y) (r : a^9≤ B^8*x^10) :
    y≤64*B*D := by
  apply le_of_pow_le_pow_left₀ (show (8:ℕ)≠0 by decide) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0< C^10*y^10 by positivity)
  calc
    _ = C^10*y^18 := by ring
    _ ≤ (343^2*H^9)*y^18 := mul_le_mul_of_nonneg_right l (by positivity)
    _ = 343^2*(H*y^2)^9 := by ring
    _ ≤ 343^2*(4*a*D^2)^9 := by gcongr
    _ = (343^2*4^9*D^18)*a^9 := by ring
    _ ≤ (343^2*4^9*D^18)*(B^8*x^10) := by gcongr
    _ = (343^2*4^9*B^8*D^8)*(D*x)^10 := by ring
    _ ≤ (343^2*4^9*B^8*D^8)*(2*C*y)^10 := by gcongr
    _ = (343^2*4^9*2^10)*(B^8*D^8*C^10*y^10) := by ring
    _ ≤ 64^8*(B^8*D^8*C^10*y^10) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring

#print axioms Light.large
#print axioms cancel_powers
end
end SigmaHolly

/-! One row with a small slope suffices for a uniform sample count under the ninth-power test. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHazel (Contact spread tiny prime_unit quartic)
variable {c d h s x y a z u v : ℤ}

def Fits (N B : ℕ) (f : Frame) (T : Finset ℕ) :=
  ∀ t∈T,∃ q a : ℕ,Row N q a ∧ Record f t q a ∧ a^9≤ B^8*q^10

lemma short (w : Contact c d h s (q:ℤ) (r:ℤ) (A:ℤ) z u v)
    (p : Light c h) (l : 4*d.natAbs≤ q) (m : r≠0)
    (e : 3≤ A) (o : 0< B) (k : A^9≤ B^8*q^10) :
    r≤64*B*d.natAbs := by
  by_cases n : 64*d.natAbs ≤ r
  · have j : 4*|d|≤(q:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast l
    have y₀ : 0<(r:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero m
    have t := p.large w (by exact_mod_cast e) (by rw [←Int.natCast_natAbs];exact_mod_cast n)
    have g := cancel_powers (B:=(B:ℤ)) (abs_pos.mpr w.left) (abs_pos.mpr w.right)
      y₀ (abs_nonneg h) (by positivity : 0≤(q:ℤ)) (by positivity) p t
      (w.modified j y₀.le) (by exact_mod_cast k)
    rw [←Int.natCast_natAbs] at g
    exact_mod_cast g
  exact (not_le.mp n).le.trans (Nat.mul_le_mul_right _ (by omega))

theorem one (l : L≠0) (s : 16*L.natAbs≤ N^2) (o : 0< B) (e : 2≤ N)
    (p : Quartic f) (q' : Quartic g)
    (m : IntegralRow f L F G) (n : IntegralRow g L H J) (d : start g=finish f)
    (u : Fits N B f T) (v : Fits N B g T) (t : Light F.leadingCoeff G.leadingCoeff) :
    T.card≤64*B+1 := by
  have i := tiny s l n.product
  have nz := leading n.base (by rw [q'.linear];decide)
  apply spread (B:=64*B) n.base q'.linear
  intro r j
  obtain ⟨_,_,a,k,x⟩ := u r j
  obtain ⟨_,_,b,w,_⟩ := v r j
  obtain ⟨_,_,_,_,g⟩ := contact p q' m n d k w b.primeQ.ne_zero
    (prime_unit i b.primeQ b.lowQ nz)
  exact ⟨_,w.1,short g t (i.trans a.lowQ.le) b.primeQ.ne_zero
    (Nat.lt_of_le_of_lt e a.lowA) o x⟩

#print axioms Fits
#print axioms short
#print axioms one
end
end SigmaHolly

/-! Choose a site at one input and count all inputs at whichever edge has the stronger slope bound. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHazel (Contact spread tiny prime_unit quartic)
variable {c d h s x y a z u v : ℤ}

lemma site (l : L≠0) (s : 16*L.natAbs≤ N^2) (e : 2≤ N) (u : Fits N B f T)
    (p : Quartic f) (r : ∃ F G,IntegralRow f L F G)
    (m : t∈T) : Nonempty (Site L t f) := by
  obtain ⟨F,G,d⟩ := r
  obtain ⟨q,a,h,j,_⟩ := u _ m
  have n := leading d.base (by rw [p.linear];decide)
  exact ⟨⟨F,G,q,a,Nat.lt_of_le_of_lt e h.lowA,h.primeQ.ne_zero,
    prime_unit (tiny s l d.product) h.primeQ h.lowQ n,p,d,j⟩⟩

lemma two (l : L≠0) (s : 16*L.natAbs≤ N^2) (o : 0< B) (e : 2≤ N)
    (x₀ : Site L t f₀) (x₁ : Site L t f₁)
    (w : Quartic f₂) (p : ∃ F G,IntegralRow f₂ L F G)
    (r : start f₁=finish f₀) (v : start f₂=finish f₁)
    (u₀ : Fits N B f₀ T) (u₁ : Fits N B f₁ T) (u₂ : Fits N B f₂ T)
    (g : |x₀.c*x₁.c|^14≤343^2*|L|^9) : T.card≤64*B+1 := by
  rcases choose g x₀.model.product x₁.model.product x₀.nz x₁.nz with b|b
  · exact one l s o e x₀.degree x₁.degree x₀.model x₁.model r u₀ u₁ b
  obtain ⟨_,_,j⟩ := p
  exact one l s o e x₁.degree w x₁.model j v u₁ u₂ b

theorem five (l : L≠0) (s : 16*L.natAbs≤ N^2) (o : 0< B) (d : 2≤ N)
    (w : Family 4 K Z) (p : IntegralPath K Z L) (e : 4≤ K)
    (r : ∀ i≤4,Fits N B (Z i) T) : T.card≤64*B+1 := by
  rcases T.eq_empty_or_nonempty with v|⟨t,v⟩
  · rw [v,card_empty];omega
  have pick (i) (j : i≤4) := site l s d (r i j) (quartic w (j.trans e)) (p i (j.trans e)) v
  obtain ⟨a⟩ := pick 0 (by decide)
  obtain ⟨b⟩ := pick 1 (by decide)
  obtain ⟨c⟩ := pick 2 (by decide)
  obtain ⟨z⟩ := pick 3 (by decide)
  rcases a.product b c z (w.step 0 (by omega)) (w.step 1 (by omega)) (w.step 2 (by omega))
    with h|h|h
  · exact two l s o d a b (quartic w (show 2≤ K by omega)) (p _ (by omega))
      (w.step 0 (by omega)) (w.step 1 (by omega))
      (r _ (by decide)) (r _ (by decide)) (r _ (by decide)) h
  · exact two l s o d b c (quartic w (show 3≤ K by omega)) (p _ (by omega))
      (w.step 1 (by omega)) (w.step 2 (by omega))
      (r _ (by decide)) (r _ (by decide)) (r _ (by decide)) h
  · exact two l s o d c z (quartic w (show 4≤ K by omega)) (p _ (by omega))
      (w.step 2 (by omega)) (w.step 3 (by omega))
      (r _ (by decide)) (r _ (by decide)) (r _ (by decide)) h

#print axioms site
#print axioms two
#print axioms five
end
end SigmaHolly

/-! Translate the stronger test onto the common integral progression and compare the remaining cardinalities. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHazel (Contact spread tiny prime_unit quartic)
variable {c d h s x y a z u v : ℤ}

lemma Fits.adjusted {b c : ℕ} (w : Fits N B f S) (u : ∀ t∈T,b+c*t∈S) :
    Fits N B (adjust b c f) T := by
  intro t e
  obtain ⟨q,a,r,⟨g,h⟩,l⟩ := w _ (u t e)
  refine ⟨q,a,r,?_,l⟩
  simp only [Record,adjust,SigmaIntegralPaths.within_eval,g,h,and_self]

lemma transfer {b c : ℕ} (w : Family 4 K Z) (e : 4≤ K)
    (a : Realized N K Z S) (r : ∀ i≤4,Fits N B (Z i) S)
    (h : SigmaIntegralPaths.Kept (start (Z 0)) S T b c)
    (p : 16≤ T.card) (n : 2≤ N) (l : 256*SigmaLattice.cost 4^2≤ N)
    (u : N^7< T.card^8) (b₀ : 0< B) : T.card≤64*B+1 := by
  obtain ⟨F,g⟩ := h.integral
  have m : Models F (within (start (Z 0)) b c) := g
  have y := m.degree
  rw [SigmaIntegralPaths.within_deg _ _ h.pos,w.degree_start] at y
  have j : SigmaLattice.RangeBound F T 1 (N^5) := by
    intro i t
    obtain ⟨_,x,f,d⟩ := SigmaIntegralPaths.initial a (h.from_set i t)
    have z : (within (start (Z 0)) b c).eval (i:ℚ)=((x:ℤ):ℚ) := by
      rw [SigmaIntegralPaths.within_eval,f,Int.cast_natCast]
    rw [m.one.eval z,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,one_mul,one_mul]
    exact d
  have o := SigmaLattice.volume y p j
  rw [one_mul] at o
  have z : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
    (by intro x;rw [x,natDegree_zero] at y;omega)
  exact five z (SigmaHazel.room (by omega) l u o) b₀ n (SigmaHazel.shifted w h.pos)
    (SigmaIntegralPaths.integral_path w a (by omega) h m.lc) e
    (fun i v => (r i v).adjusted h.from_set)


lemma surplus (k₀ : 6≤ k) (n : 65^(4*k)≤ N) (j : 0< B) (s : B^k≤ N^(k-1))
    (w : N^(4*k-3)< t^(4*k)) : 64*B+1< t := by
  by_contra! b
  apply w.not_ge
  calc
    _ ≤ (65*B)^(4*k) := Nat.pow_le_pow_left (by omega) _
    _ = 65^(4*k)*(B^k)^4 := by rw [mul_pow,←pow_mul,mul_comm k 4]
    _ ≤ N*(N^(k-1))^4 := Nat.mul_le_mul n (Nat.pow_le_pow_left s _)
    _ = _ := by rw [←pow_mul,←pow_succ',show (k-1)*4+1=4*k-3 by omega]

#print axioms Fits.adjusted
#print axioms transfer
#print axioms surplus
end
end SigmaHolly

/-! A power saving for rational quartic paths under the ninth-power cofactor bound on five sites. -/

namespace SigmaHolly
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHazel (Contact spread tiny prime_unit quartic)
variable {c d h s x y a z u v : ℤ}

open SigmaIntegralPaths (initial keep)
open SigmaLattice (IntegralAt)

theorem sparse (k : ℕ) (h : 6≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,0< B → B^k≤ N^(k-1) →
    ∀ K : ℕ,4≤ K → ∀ Z,Family 4 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      (∀ i≤4,Fits N B (Z i) S) → S.card^(2*k)≤ N^(2*k-1) := by
  filter_upwards [keep 4 (4*k) (by decide) (by omega),eventually_ge_atTop (65^(4*k)),
    eventually_ge_atTop (256*SigmaLattice.cost 4^2),eventually_ge_atTop (16^8),
    eventually_ge_atTop (4^(2*k)),eventually_ge_atTop 2] with N d p l f j n
  intro B b u K e Z w S a r
  by_contra! high
  have t : 4< S.card := by
    by_contra! g
    exact high.not_ge ((Nat.pow_le_pow_left g _).trans
      (j.trans (Nat.le_self_pow (by omega) _)))
  have v (t) (k : t∈S) : t≤ N^2 ∧ IntegralAt (start (Z 0)) t := by
    obtain ⟨b,x,g,_⟩ := initial a k
    exact ⟨b,x,by simpa using g⟩
  obtain ⟨T,y,z,g,o⟩ := d _ w.degree_start S t v
  obtain ⟨t₀,t₁⟩ := SigmaHazel.retained h (by omega) high o
  have j₀ : 16≤ T.card := (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).mp
    (f.trans ((Nat.le_self_pow (by decide) _).trans t₁.le))
  exact (surplus h p b u t₀).not_ge (transfer w e a r g j₀ n l t₁ b)

#print axioms sparse
end
end SigmaHolly
