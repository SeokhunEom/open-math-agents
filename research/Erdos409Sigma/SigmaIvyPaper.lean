import SigmaCypressPaper

/-! A sixth-power congruence and the slope exponent 67/216 for quartic paths. -/

/-! A high pair of orders gives a common depth for both the normalized norm and the linear coefficient error. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma orders (w : Contact c d h s x y a z u v) (m : ord d≤ ord c)
    (b : ord h+2*ord c+2*ord 3<4*ord d) :
    ord c+ord d< ord u ∧ (2*z+d)≠0 ∧ ord (2*z+d)=ord d := by
  have l := SigmaHolly.cost w m
  have j : ord c+ord d< ord u := by omega
  have t := Deep.of_le (p:=p) (le_refl (ord d))
  have k : Deep p (ord d) (2*z+d) := by
    rw [w.diff]
    exact (((t.right x).sub ((Deep.of_le m).right y)).left 2).add t
  have r : ¬Deep p (ord d+1) (2*z+d) := by
    intro e
    by_cases g : 2*ord d+2≤ ord u
    · exact w.incompatible (.of_le g) e
    have a₀ : Deep p (2*ord d+1) (3*d^2) := by
      rw [w.identity,sq (2*z+d)]
      exact ((Deep.of_le (p:=p) (x:=u) (by omega)).left 4).sub ((e.mul e).down (by omega))
    have g₀ := a₀.le (mul_ne_zero (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right))
    rw [padicValInt.mul (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right),order_pow w.right] at g₀
    omega
  have n : 2*z+d≠0 := fun q => r (show (p:ℤ)^(ord d+1)∣2*z+d by rw [q];exact dvd_zero _)
  exact ⟨j,n,le_antisymm (le_of_not_gt fun e => r (.of_le e)) (k.le n)⟩

#print axioms orders
end
end SigmaIvy

/-! Recover lower bounds for both orders in the double root equation. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma edge (w : Contact c d h s x y a z u v) (drop : ord d≤ ord c)
    (big : ord h+2*ord c+2*ord 3<4*ord d) :
    Deep p (ord h) (d*s-2*h*y) := by
  obtain ⟨j,n,k⟩ := orders w drop big
  have b := mul_ne_zero w.left n
  have o : ord (c*(2*z+d)) = ord c+ord d := by rw [padicValInt.mul w.left n,k]
  have x₀ : Deep p (ord c+ord d+1) (y*(c*(2*z+d))-u-y*(c*(2*z+d))) := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (Deep.of_le j)
  obtain ⟨e,t⟩ := x₀.order
    (by rw [padicValInt.mul w.value b,o,w.unit (by omega)];omega) (mul_ne_zero w.value b)
  have g : Deep p (ord h) ((a+1)*d^2-h*y^2) :=
    (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega)).sub
      ((Deep.of_le le_rfl).right _)
  have r := g.mul (Deep.of_le (p:=p) o.ge)
  rw [show ((a+1)*d^2-h*y^2)*(c*(2*z+d))=(d*s-2*h*y)*(y*(c*(2*z+d))-u) by
    linear_combination w.slope - c*(2*z+d)*w.cofactor] at r
  exact r.cancel (by omega) e

lemma depth (w : Contact c d h s x y a z u v) (m : ord d≤ ord c)
    (b : ord h+2*ord c+2*ord 3<4*ord d) :
    2*ord u≥4*ord d+4*ord d-(ord h+2*ord c) ∧
    2*ord v≥ ord h+3*ord d-ord c := by
  obtain ⟨_,n,k⟩ := orders w m b
  have a₁ := (edge w m b).mul (Deep.of_le (p:=p) (le_refl (ord u)))
  rw [eq_neg_of_add_eq_zero_left w.slope] at a₁
  have a₂ : Deep p (ord h+ord u) (v*c*(2*z+d)) := dvd_neg.mp a₁
  have a₃ := a₂.le (mul_ne_zero (mul_ne_zero w.nonzero.2 w.left) n)
  rw [padicValInt.mul (mul_ne_zero w.nonzero.2 w.left) n,
    padicValInt.mul w.nonzero.2 w.left,k] at a₃
  have := w.total (p:=p)
  have := SigmaHolly.cost w m
  omega

#print axioms edge
#print axioms depth
end
end SigmaIvy

/-! Simultaneous congruences for the norm and the translated first derivative. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

def Ready (p k : ℕ) (d s h y u : ℤ) : Prop :=
  Deep p (2*padicValInt p d+k) u ∧ Deep p (padicValInt p h+k) (d*s-h*y)

lemma ready (w : Contact c d h s x y a z u v) (m : ord d≤ ord c)
    (b : ord h+2*ord c+2*ord 3<4*ord d)
    (i : ord h+2*ord c+2*k≤4*ord d+1) :
    Ready p k d s h y u := by
  obtain ⟨m₀,m₁⟩ := depth w m b
  refine ⟨.of_le (by omega),?_⟩
  have q : Deep p (ord h+k) ((d*s-h*y)*y) := by
    rw [show (d*s-h*y)*y=(a+1)*d^2-v by rw [w.cofactor];ring]
    exact (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega)).sub
      (.of_le (by omega))
  exact q.cancel (by rw [w.unit (by omega)];omega) w.value

lemma align (w : Contact c d h s x y a z u v) (g : Contact d r b t y n A Z U V)
    (o : SigmaFern.Turn c d h s t x y) (l : h*c^2=b*d^2) :
    h*c*(r*(2*z+d)+c*Z)=(r*t-b*n)*d^3-r*(d*s-h*y)*c^2 := by
  rw [w.diff,g.diff]
  unfold SigmaFern.Turn at o
  linear_combination -r*o - d*n*l

#print axioms Ready
#print axioms ready
#print axioms align
end
end SigmaIvy

/-! The middle coefficient transports the first contact to the second modulo the common power. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma matching (w : Contact c d h s x y a z u v) (g : Contact d r b t y n A Z U V)
    (o : SigmaFern.Turn c d h s t x y) (l : h*c^2=b*d^2) (d₀ : ord c=ord d)
    (s₀ : ord r≤ ord d) (i : Ready p k d s h y u) (j : Ready p k r t b n U) :
    Deep p (ord c+ord r+k) (r*(2*z+d)+c*Z) := by
  have e : ord h+2*ord c=ord b+2*ord d := by
    rw [←order_pow w.left,←order_pow w.right,
      ←padicValInt.mul w.quad (pow_ne_zero 2 w.left),l,
      padicValInt.mul g.quad (pow_ne_zero 2 w.right)]
  have a₀ := j.2.mul (Deep.of_le (p:=p) (order_pow w.right 3).ge)
  have b₀ := ((Deep.of_le (p:=p) (le_refl (ord r))).mul i.2).mul
    (Deep.of_le (p:=p) (order_pow w.left 2).ge)
  have f := (a₀.down (by omega : ord r+(ord h+k)+2*ord c≤ ord b+k+3*ord d)).sub b₀
  rw [←align w g o l,mul_comm (h*c)] at f
  exact f.cancel (by rw [padicValInt.mul w.quad w.left];omega) (mul_ne_zero w.quad w.left)

omit [Fact p.Prime]

lemma power (a₀ : Deep p e x) (b₀ : Deep p e y) (q : ℕ) :
    Deep p (q*e) (x^q) ∧ (Deep p (e+k) (x-y) → Deep p (q*e+k) (x^q-y^q)) := by
  induction q with
  | zero =>
    simp only [zero_mul,pow_zero,sub_self]
    exact ⟨by simp [Deep],fun _ => dvd_zero _⟩
  | succ q ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ]
    refine ⟨ih.1.mul a₀,fun w => ?_⟩
    rw [show x^q*x-y^q*y=x^q*(x-y)+(x^q-y^q)*y by ring]
    exact ((ih.1.mul w).down (by omega)).add (((ih.2 w).mul b₀).down (by omega))

lemma pow (q : ℕ) (w : Deep p e x) : Deep p (q*e) (x^q) :=
  (power (k:=0) w w q).1

lemma neg (w : Deep p e x) : Deep p e (-x) := dvd_neg.mpr w

#print axioms matching
#print axioms power
#print axioms pow
#print axioms neg
end
end SigmaIvy

/-! The matched contact cubics force a sixth-power congruence on the slopes. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}

lemma cube (a₀ : Deep p e x) (b₀ : Deep p e y) (n : Deep p (2*e+k) (x^2+x*y+y^2)) :
    Deep p (6*e+k) (x^6-y^6) := by
  have g := (a₀.sub b₀).mul n
  rw [show (x-y)*(x^2+x*y+y^2)=x^3-y^3 by ring] at g
  have j := g.mul ((pow 3 a₀).add (pow 3 b₀))
  rw [show (x^3-y^3)*(x^3+y^3)=x^6-y^6 by ring] at j
  exact j.down (by omega)

lemma sixth (a₀ : Deep p e x) (b₀ : Deep p e y) (n : Deep p (2*e+k) (x^2+3*y^2)) :
    Deep p (6*e+k) (x^6+27*y^6) := by
  have j := (power (pow 2 a₀) (neg ((pow 2 b₀).left 3)) (k:=k) 3).2 (by rwa [sub_neg_eq_add])
  rw [show (x^2)^3-(-(3*y^2))^3=x^6+27*y^6 by ring] at j
  exact j.down (by omega)

lemma merge (a₀ : Deep p e x) (b₀ : Deep p e d) (c₀ : Deep p e c)
    (z₀ : Deep p f Z) (r₀ : Deep p f r)
    (n : Deep p (2*e+k) (x^2+3*d^2)) (m : Deep p (2*f+k) (Z^2+Z*r+r^2))
    (g : Deep p (e+f+k) (r*x+c*Z)) :
    Deep p (6*e+k+6*f) ((c^6+27*d^6)*r^6) := by
  have j₁ := (sixth a₀ b₀ n).mul (pow 6 r₀)
  have j₂ := (power (r₀.mul a₀) (neg (c₀.mul z₀) |>.down (by omega)) (k:=k) 6).2
    (by rw [sub_neg_eq_add];exact g.down (by omega))
  have j₃ := (cube z₀ r₀ m).mul (pow 6 c₀)
  have t := (j₁.sub (j₂.down (by omega))).sub (j₃.down (by omega))
  convert t using 1
  ring

#print axioms cube
#print axioms sixth
#print axioms merge
end
end SigmaIvy

/-! Compute the congruence on two slopes when the next base has a possibly smaller order. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma congruent (w : Contact c d h s x y a z u v) (g : Contact d r b t y n A Z U V)
    (o : SigmaFern.Turn c d h s t x y) (l : h*c^2=b*d^2) (d₀ : ord c=ord d)
    (s₀ : ord r≤ ord d) (i : Ready p k d s h y u) (j : Ready p k r t b n U) :
    Deep p (6*ord c+k) (c^6+27*d^6) := by
  have c₀ := Deep.of_le (p:=p) (le_refl (ord c))
  have d₁ := Deep.of_le (p:=p) d₀.le
  have r₀ := Deep.of_le (p:=p) (le_refl (ord r))
  have b₀ : Deep p (ord c) (2*z+d) := by
    rw [w.diff]
    exact (((d₁.right x).sub (c₀.right y)).left 2).add d₁
  have e₀ : Deep p (ord r) Z := by
    rw [g.diff]
    exact (r₀.right y).sub ((Deep.of_le s₀).right n)
  have f : Deep p (2*ord c+k) ((2*z+d)^2+3*d^2) := by
    rw [w.identity,add_sub_cancel,d₀]
    exact i.1.left _
  have z₀ : Deep p (2*ord r+k) (Z^2+Z*r+r^2) := by rw [←g.norm];exact j.1
  have u₀ := merge b₀ d₁ c₀ e₀ r₀ f z₀ (matching w g o l d₀ s₀ i j)
  exact u₀.cancel (by rw [order_pow g.right]) (pow_ne_zero 6 g.right)

#print axioms congruent
end
end SigmaIvy

/-! A long plateau gives two sixth-power congruences and a restriction on the ratio of alternate slopes. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}

lemma triple (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁)
    (i : ord x.c=ord y.c) (j : ord z.c≤ ord y.c)
    (s : ord L+2*ord 3<4*ord z.c) (v : ord L+2*k≤4*ord z.c+1) :
    Deep p (6*ord x.c+k) (x.c^6+27*y.c^6) := by
  obtain ⟨⟨_,_,_,w⟩,r⟩ := record x y e
  obtain ⟨⟨_,_,_,g⟩,_⟩ := record y z b
  have a₀ := total (p:=p) x
  have a₁ := total (p:=p) y
  exact congruent w g r ((height x).trans (height y).symm) i j
    (ready w i.ge (by omega) (by omega)) (ready g j (by omega) (by omega))

lemma plateau (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂) (w : Site L t f₃)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁) (d : start f₃=finish f₂)
    (i : ord x.c=ord y.c) (j : ord y.c=ord z.c) (l : ord w.c≤ ord z.c)
    (s : ord L+2*ord 3<4*ord w.c) (v : ord L+2*k≤4*ord w.c+1) :
    Deep p (6*ord x.c+k) (x.c^6-729*z.c^6) := by
  have g := triple x y z e b i j.ge (by omega) (by omega : ord L+2*k≤4*ord z.c+1)
  have u := triple y z w b d j l s v
  rw [←i] at u
  have a := g.sub (u.left 27)
  convert a using 1
  ring

#print axioms triple
#print axioms plateau
end
end SigmaIvy

/-! A linear combination of local order bounds, including the two-step congruence. -/

namespace SigmaIvy
noncomputable section


def Link (L a b : ℕ) := 2*a≤ L ∧ 2*b≤ L ∧ 3*(a+b)≤2*L ∧ (a< b → 2*(a+b)≤ L)

lemma linear {L a b c d q u j : ℕ}
    (i : Link L a b) (g : Link L b c) (t : Link L c d)
    (n : 6*min a c≤ q)
    (e : 2*min c d≤ u) (w : 6*d+2*c≤ L+2*u ∨ c< d)
    (v : 2*c+d> L → 4*d+2*c≤ L+u)
    (y : L+2*j<4*d → d≤ c → a=b ∧ b=c ∧ 12*a+4*d≤2*q+L) :
    24*a+48*b+134*c+86*d≤67*L+26*u+4*q+4*j := by
  unfold Link at i g t
  obtain ⟨a₀,a₁,a₂,a₃⟩ := i
  obtain ⟨_,b₁,b₂,b₃⟩ := g
  obtain ⟨_,c₁,c₂,c₃⟩ := t
  have ab : 2*b+a≤ L := by
    by_cases k : a< b
    · have := a₃ k
      omega
    omega
  rcases w with w|w
  · by_cases r : c< d
    · have := c₃ r
      omega
    have h := le_of_not_gt r
    by_cases z : L+2*j<4*d
    · obtain ⟨_,_,_⟩ := y z h
      omega
    by_cases l : 2*c+d> L
    · have := v l
      by_cases p : b< c
      · have := b₃ p
        omega
      omega
    by_cases p : b< c
    · have := b₃ p
      omega
    omega
  have := c₃ w
  omega

#print axioms Link
#print axioms linear
end
end SigmaIvy

/-! The local inequalities for two consecutive base slopes and for the final contact norm. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}

lemma linked (x : Site L t f) (y : Site L t g) (e : start g=finish f) :
    Link (ord L) (ord x.c) (ord y.c) := by
  obtain ⟨⟨_,_,_,w⟩,_⟩ := record x y e
  have a₀ := total (p:=p) x
  have a₁ := total (p:=p) y
  refine ⟨by omega,by omega,?_,fun r => ?_⟩
  · rcases le_or_gt (ord y.c) (ord x.c) with l|l
    · have := w.fall l
      omega
    have := w.rise l
    omega
  have := w.rise r
  omega

lemma norm (x : Site L t f) (y : Site L t g) {s z u v : ℤ}
    (w : Contact x.c y.c (h x) s x.q y.q x.a z u v) :
    2*min (ord x.c) (ord y.c)≤ ord u ∧
    (6*ord y.c+2*ord x.c≤ ord L+2*ord u ∨ ord x.c< ord y.c) ∧
    (2*ord x.c+ord y.c> ord L → 4*ord y.c+2*ord x.c≤ ord L+ord u) := by
  have a₀ := total (p:=p) x
  have a₁ := w.total (p:=p)
  refine ⟨?_,?_,fun i => ?_⟩
  · have c₀ := Deep.of_le (p:=p) (min_le_left (ord x.c) (ord y.c))
    have d₀ := Deep.of_le (p:=p) (min_le_right (ord x.c) (ord y.c))
    have z₀ : Deep p (min (ord x.c) (ord y.c)) z := by
      rw [w.diff]
      exact (d₀.right _).sub (c₀.right _)
    apply Deep.le _ w.nonzero.1
    rw [w.norm,sq,sq,two_mul]
    exact ((z₀.mul z₀).add (z₀.mul d₀)).add (d₀.mul d₀)
  · rcases le_or_gt (ord y.c) (ord x.c) with r|r
    · have := SigmaHolly.cost w r
      omega
    exact .inr r
  have q := Deep.of_le (p:=p) (le_refl (ord y.c))
  have r : Deep p (ord (h x)+1) (v-(h x)*y.q^2) := by
    rw [w.cofactor,show h x*(y.q:ℤ)^2-s*y.q*y.c+(x.a+1)*y.c^2-h x*y.q^2=
      (x.a+1)*y.c*y.c-s*y.q*y.c by ring]
    exact ((q.left _).sub (q.left _)).down (by omega)
  have z₀ := (r.order (by
    rw [padicValInt.mul w.quad (pow_ne_zero 2 w.value),order_pow w.value,w.unit (by omega)]
    omega) (mul_ne_zero w.quad (pow_ne_zero 2 w.value))).2
  omega

#print axioms linked
#print axioms norm
end
end SigmaIvy

/-! Estimate a fixed integral product using the sixth-power obstruction on alternating slopes. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}

def gap (a c : ℤ) := a^6-729*c^6

lemma equal_force {a c : ℤ} (na : a≠0) (nc : c≠0)
    (f : padicValInt 3 a=padicValInt 3 c) : gap a c≠0 := by
  intro r
  have j : a^6=(3*c)^6 := by rw [mul_pow,show (3:ℤ)^6=729 by decide];exact sub_eq_zero.mp r
  have t := congrArg (padicValInt 3) j
  rw [order_pow na,order_pow (mul_ne_zero (by decide : (3:ℤ)≠0) nc),
    padicValInt.mul (by decide : (3:ℤ)≠0) nc] at t
  have u := (show Deep 3 1 3 by simp [Deep]).le (by decide : (3:ℤ)≠0)
  omega

lemma weight (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂) (w : Site L t f₃)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁) (d : start f₃=finish f₂)
    (o : gap x.c z.c≠0) {s j u v : ℤ}
    (r : Contact z.c w.c (h z) s z.q w.q z.a j u v) :
    24*ord x.c+48*ord y.c+134*ord z.c+86*ord w.c ≤
      67*ord L+26*ord u+4*ord (gap x.c z.c)+4*ord 3 := by
  obtain ⟨a₀,a₁,a₂⟩ := norm (p:=p) z w r
  apply linear (linked x y e) (linked y z b) (linked z w d) _ a₀ a₁ a₂
  · intro m l
    have s₀ : High p w := by unfold High;omega
    have s₁ : High p z := by unfold High;omega
    have j₀ := high_previous y z w b d s₁ s₀
    have s₂ : High p y := by unfold High;omega
    have i₀ := high_previous x y z e b s₂ s₁
    let k := (4*ord w.c+1-ord L)/2
    have t := (plateau x y z w e b d i₀ j₀ l m
      (by unfold k;omega : ord L+2*k≤4*ord w.c+1)).le o
    refine ⟨i₀,j₀,?_⟩
    unfold k at t
    unfold gap
    omega
  apply Deep.le _ o
  exact (pow 6 (Deep.of_le (min_le_left _ _))).sub ((pow 6 (Deep.of_le (min_le_right _ _))).left 729)

#print axioms gap
#print axioms equal_force
#print axioms weight
end
end SigmaIvy

/-! A four-row integer divisibility from the local weights at every prime. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}

omit [Fact p.Prime]

lemma bound {a b c d : ℤ} (i j k l : ℕ) (x : a≠0) (y : b≠0) (z : c≠0) (w : d≠0) :
    a^i*b^j*c^k*d^l≠0 ∧ ∀ (p : ℕ) [Fact p.Prime],
      padicValInt p (a^i*b^j*c^k*d^l)=
        i*padicValInt p a+j*padicValInt p b+k*padicValInt p c+l*padicValInt p d := by
  have u := mul_ne_zero (pow_ne_zero i x) (pow_ne_zero j y)
  have v := mul_ne_zero u (pow_ne_zero k z)
  refine ⟨mul_ne_zero v (pow_ne_zero l w),fun _ _ => ?_⟩
  rw [padicValInt.mul v (pow_ne_zero l w),padicValInt.mul u (pow_ne_zero k z),
    padicValInt.mul (pow_ne_zero i x) (pow_ne_zero j y),order_pow x,order_pow y,order_pow z,order_pow w]

theorem divides (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂) (w : Site L t f₃)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁) (d : start f₃=finish f₂)
    (o : gap x.c z.c≠0) (l : L≠0) {s j u v : ℤ}
    (r : Contact z.c w.c (h z) s z.q w.q z.a j u v) :
    x.c^24*y.c^48*z.c^134*w.c^86 ∣ L^67*u^26*(gap x.c z.c)^4*3^4 := by
  obtain ⟨a₀,a₁⟩ := bound 24 48 134 86 x.nz y.nz z.nz w.nz
  obtain ⟨b₀,b₁⟩ := bound 67 26 4 4 l r.nonzero.1 o (by decide : (3:ℤ)≠0)
  rw [←Int.natAbs_dvd_natAbs,←Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr a₀) (Int.natAbs_ne_zero.mpr b₀)]
  intro q
  by_cases hq : q.Prime
  · let : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_def _ hq,Nat.factorization_def _ hq]
    exact (a₁ q).le.trans ((weight (p:=q) x y z w e b d o r).trans (b₁ q).ge)
  rw [Nat.factorization_eq_zero_of_not_prime _ hq]
  exact Nat.zero_le _

#print axioms bound
#print axioms divides
end
end SigmaIvy

/-! Use the larger of the alternating slopes to pay for the sixth-power expression. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}
variable {a b c d u m₀ : ℤ}

def cost : ℤ := 343^26*730^4*3^4

lemma estimate (x : 0< a) (y : 0< b) (z : 0< c) (w : 0< d)
    (t : 0≤ m₀) (i : m₀≤ a) (j : m₀≤ b) (k : m₀≤ c) (l : m₀≤ d)
    (g : a^24*b^48*c^134*d^86≤|L|^67*(343*d^2)^26*(730*(max a c)^6)^4*3^4) :
    m₀^216≤ cost*|L|^67 := by
  have q : m₀^24*(max a c)^24≤ a^24*c^24 := by
    rw [←mul_pow,←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    rcases le_total a c with h|h
    · rw [max_eq_right h]
      exact mul_le_mul_of_nonneg_right i z.le
    rw [max_eq_left h,mul_comm]
    exact mul_le_mul_of_nonneg_left k x.le
  have r : m₀^48≤ b^48 := pow_le_pow_left₀ t j _
  have s : m₀^110≤ c^110 := pow_le_pow_left₀ t k _
  have f : m₀^34≤ d^34 := pow_le_pow_left₀ t l _
  apply le_of_mul_le_mul_right _ (show 0<(max a c)^24*d^52 by positivity)
  calc
    _ = (m₀^24*(max a c)^24)*m₀^48*m₀^110*m₀^34*d^52 := by ring
    _ ≤ (a^24*c^24)*b^48*c^110*d^34*d^52 := by gcongr
    _ = a^24*b^48*c^134*d^86 := by ring
    _ ≤ |L|^67*(343*d^2)^26*(730*(max a c)^6)^4*3^4 := g
    _ = _ := by unfold cost;ring

lemma abs_gap (a c : ℤ) : |gap a c|≤730*(max |a| |c|)^6 := by
  have x := pow_le_pow_left₀ (abs_nonneg a) (le_max_left |a| |c|) 6
  have z := pow_le_pow_left₀ (abs_nonneg c) (le_max_right |a| |c|) 6
  unfold gap
  apply (abs_sub_le _ 0 _).trans
  simp only [sub_zero,zero_sub,abs_neg,abs_mul,abs_pow]
  rw [show |(729:ℤ)|=729 by decide]
  linarith only [x,z]

#print axioms cost
#print axioms estimate
#print axioms abs_gap
end
end SigmaIvy

/-! A contact in the fixed real interval forces a small slope among four sites. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}
variable {a b c d u m₀ : ℤ}

theorem crossing (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂) (w : Site L t f₃)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁) (d : start f₃=finish f₂)
    (o : gap x.c z.c≠0) (l : L≠0)
    (r : |(z.q:ℚ)-(w.q:ℚ)/z.slope w|≤18) (t₀ : 0≤ m₀)
    (j₀ : m₀≤|x.c|) (j₁ : m₀≤|y.c|) (j₂ : m₀≤|z.c|) (j₃ : m₀≤|w.c|) :
    m₀^216≤ cost*|L|^67 := by
  obtain ⟨⟨s,u,v,j⟩,_⟩ := record z w d
  have y₀ : |s|≤18*|w.c| := by
    have j₄ : (s:ℚ)=((z.q:ℚ)-(w.q:ℚ)/z.slope w)*w.c := by
      rw [j.diff]
      push_cast
      rw [Site.slope,div_div_eq_mul_div]
      have t₁ : (w.c:ℚ)≠0 := by exact_mod_cast w.nz
      field_simp
    have i := mul_le_mul_of_nonneg_right r (abs_nonneg (w.c:ℚ))
    rw [←abs_mul,←j₄] at i
    exact_mod_cast i
  have n := (bound 67 26 4 4 l j.nonzero.1 o (by decide : (3:ℤ)≠0)).1
  have g := Int.le_of_dvd (abs_pos.mpr n) (show
    |x.c^24*y.c^48*z.c^134*w.c^86| ∣ |L^67*u^26*(gap x.c z.c)^4*3^4| by
      rw [abs_dvd,dvd_abs]
      exact divides x y z w e b d o l j)
  simp only [abs_mul,abs_pow,show |(3:ℤ)|=3 by decide] at g
  have g₀ := SigmaHolly.norm_bound j y₀
  have g₁ := abs_gap x.c z.c
  apply estimate (abs_pos.mpr x.nz) (abs_pos.mpr y.nz) (abs_pos.mpr z.nz)
    (abs_pos.mpr w.nz) t₀ j₀ j₁ j₂ j₃
  exact g.trans (by gcongr)

#print axioms crossing
end
end SigmaIvy

/-! On seven integral quartic sites a slope after the first one has exponent at most 67/216 up to a fixed constant. -/

namespace SigmaIvy
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic chart)
open SigmaTurning (nextVal state)
open SigmaHazel (line leading contact)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}
variable {f₀ f₁ f₂ f₃ : Frame} {F₀ F₁ F₂ F₃ G₀ G₁ G₂ G₃ : ℤ[X]}
variable {q₀ q₁ q₂ q₃ a₀ a₁ a₂ a₃ : ℕ}
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
open SigmaHazel (Deep)
open SigmaFern (h height record total High high_previous)
open SigmaCypress (Good)
variable {f₄ f₅ f₆ f₇ : Frame}
variable {a b c d u m₀ : ℤ}

theorem seven (l : L≠0)
    (a : Site L t f₀) (b : Site L t f₁) (c : Site L t f₂) (d : Site L t f₃)
    (e : Site L t f₄) (f : Site L t f₅) (g : Site L t f₆)
    (t₀ : start f₁=finish f₀) (t₁ : start f₂=finish f₁) (t₂ : start f₃=finish f₂)
    (t₃ : start f₄=finish f₃) (t₄ : start f₅=finish f₄) (t₅ : start f₆=finish f₅)
    (i₀ : Good a) (i₁ : Good b) (i₂ : Good c) (i₃ : Good d) (i₄ : Good e) (i₅ : Good f)
    (i₆ : Good g) (j : 0≤ m₀) (j₁ : m₀≤|b.c|) (j₂ : m₀≤|c.c|) (j₃ : m₀≤|d.c|)
    (j₄ : m₀≤|e.c|) (j₅ : m₀≤|f.c|) (j₆ : m₀≤|g.c|) :
    m₀^216≤ cost*|L|^67 := by
  have t₀₁ := SigmaCypress.equal a b c d t₀ t₁ t₂ i₀ i₁ i₂ i₃
  have t₁₂ := SigmaCypress.equal b c d e t₁ t₂ t₃ i₁ i₂ i₃ i₄
  have t₂₃ := SigmaCypress.equal c d e f t₂ t₃ t₄ i₂ i₃ i₄ i₅
  have t₃₄ := SigmaCypress.equal d e f g t₃ t₄ t₅ i₃ i₄ i₅ i₆
  rcases SigmaInlet.three_shifts d.degree.degree e.degree.degree f.degree.degree
    g.degree.degree d.big e.big f.big (d.slope_ne e) (e.slope_ne f) (f.slope_ne g)
    (d.transport e t₃) (e.transport f t₄) (f.transport g t₅) with r|r|r
  · exact crossing b c d e t₁ t₂ t₃ (equal_force b.nz d.nz (t₀₁.trans t₁₂))
      l (by linarith) j j₁ j₂ j₃ j₄
  · exact crossing c d e f t₂ t₃ t₄ (equal_force c.nz e.nz (t₁₂.trans t₂₃))
      l r.le j j₂ j₃ j₄ j₅
  exact crossing d e f g t₃ t₄ t₅ (equal_force d.nz f.nz (t₂₃.trans t₃₄))
    l r.le j j₃ j₄ j₅ j₆

#print axioms seven
end
end SigmaIvy

/-! The small slope estimate bounds the leading coefficient of the quadratic cofactor from below. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}

variable {C H D : ℤ}

def Light (c h : ℤ) := |c|^82≤ cost*|h|^67

lemma light (k : |c|^216≤ cost*|L|^67) (e : h*c^2=L) (n : c≠0) : Light c h := by
  rw [←e,abs_mul,abs_pow] at k
  have := abs_pos.mpr n
  unfold Light
  apply le_of_mul_le_mul_right _ (show 0< |c|^134 by positivity)
  rw [←pow_add,show (82:ℕ)+134=216 by decide]
  rw [mul_pow,←pow_mul,←mul_assoc] at k
  exact k

lemma Light.coarse (l : Light c h) (p : c≠0) : |c|≤16*|h| := by
  have a : 1≤|c| := by have := abs_pos.mpr p;omega
  unfold Light at l
  apply le_of_pow_le_pow_left₀ (show (67:ℕ)≠0 by decide) (by positivity)
  calc
    _ ≤ |c|^82 := pow_le_pow_right₀ a (by decide)
    _ ≤ _ := l
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right (by norm_num [cost]) (by positivity)

#print axioms Light
#print axioms light
#print axioms Light.coarse
end
end SigmaIvy

/-! Cancel the slope powers in the evaluated quadratic inequalities. -/

namespace SigmaIvy
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}

variable {C H D : ℤ}

lemma Light.large (l : Light c h) (w : Contact c d h s x y a z u v)
    (e : 3≤ a) (p : 1024*|d|≤ y) : |h| *y^2 ≤ 4*a*|d|^2 := by
  have yd : 0< y := by have := abs_pos.mpr w.right;omega
  have b : 8*|c| *|d|≤|h| *y :=
    calc
      _ ≤ 128*|h| *|d| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg d)
        linarith only [l.coarse w.left]
      _ ≤ _ := by
        rw [mul_right_comm,mul_comm 128]
        nlinarith only [mul_le_mul_of_nonneg_left p (abs_nonneg h),
          mul_nonneg (abs_nonneg h) (abs_nonneg d)]
  linarith only [w.coarse (by omega) yd.le,mul_le_mul_of_nonneg_right b yd.le,
    mul_le_mul_of_nonneg_right e (sq_nonneg |d|)]

lemma cancel_powers (pc : 0< C) (pd : 0< D) (py : 0< y)
    (hc : 0≤ H) (px : 0≤ x) (pb : 0≤ B)
    (l : C^82≤ cost*H^67) (s : H*y^2≤4*a*D^2)
    (j : D*x≤2*C*y) (r : a^67≤ B^52*x^82) :
    y≤1024*B*D := by
  have cn : 0≤ cost := by norm_num [cost]
  apply le_of_pow_le_pow_left₀ (show (52:ℕ)≠0 by decide) (by positivity)
  apply le_of_mul_le_mul_right _ (show 0< C^82*y^82 by positivity)
  calc
    _ = C^82*y^134 := by ring
    _ ≤ (cost*H^67)*y^134 := mul_le_mul_of_nonneg_right l (by positivity)
    _ = cost*(H*y^2)^67 := by ring
    _ ≤ cost*(4*a*D^2)^67 := by gcongr
    _ = (cost*4^67*D^134)*a^67 := by ring
    _ ≤ (cost*4^67*D^134)*(B^52*x^82) := by gcongr
    _ = (cost*4^67*B^52*D^52)*(D*x)^82 := by ring
    _ ≤ (cost*4^67*B^52*D^52)*(2*C*y)^82 := by gcongr
    _ = (cost*4^67*2^82)*(B^52*D^52*C^82*y^82) := by ring
    _ ≤ 1024^52*(B^52*D^52*C^82*y^82) :=
      mul_le_mul_of_nonneg_right (by norm_num [cost]) (by positivity)
    _ = _ := by ring

#print axioms Light.large
#print axioms cancel_powers
end
end SigmaIvy

/-! Count samples at a small slope under the new cofactor test. -/

namespace SigmaIvy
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
  ∀ t∈T,∃ q a : ℕ,Row N q a ∧ Record f t q a ∧ a^67≤ B^52*q^82 ∧ q%3=2 ∧ a%3=1

lemma short (w : Contact c d h s (q:ℤ) (r:ℤ) (A:ℤ) z u v)
    (p : Light c h) (l : 4*d.natAbs≤ q) (m : r≠0)
    (e : 3≤ A) (o : 0< B) (k : A^67≤ B^52*q^82) :
    r≤1024*B*d.natAbs := by
  by_cases n : 1024*d.natAbs ≤ r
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
    T.card≤1024*B+1 := by
  have i := tiny s l n.product
  have nz := leading n.base (by rw [q'.linear];decide)
  apply spread (B:=1024*B) n.base q'.linear
  intro r j
  obtain ⟨_,_,a,k,x,_⟩ := u r j
  obtain ⟨_,_,b,w,_⟩ := v r j
  obtain ⟨_,_,_,_,g⟩ := contact p q' m n d k w b.primeQ.ne_zero
    (prime_unit i b.primeQ b.lowQ nz)
  exact ⟨_,w.1,short g t (i.trans a.lowQ.le) b.primeQ.ne_zero
    (Nat.lt_of_le_of_lt e a.lowA) o x⟩

#print axioms Fits
#print axioms short
#print axioms one
end
end SigmaIvy

/-! Choose the sites from one actual sample and compare the six candidate slopes. -/

namespace SigmaIvy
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
open SigmaHolly (Site)
open SigmaCypress (Good)

lemma site (l : L≠0) (s : 16*L.natAbs≤ N^2) (e : 2≤ N) (u : Fits N B f T)
    (p : Quartic f) (r : ∃ F G,IntegralRow f L F G)
    (m : t∈T) : ∃ x : Site L t f,Good x := by
  obtain ⟨F,G,d⟩ := r
  obtain ⟨q,a,h,j,_,y⟩ := u _ m
  have n := leading d.base (by rw [p.linear];decide)
  exact ⟨⟨F,G,q,a,Nat.lt_of_le_of_lt e h.lowA,h.primeQ.ne_zero,
    prime_unit (tiny s l d.product) h.primeQ h.lowQ n,p,d,j⟩,y⟩

lemma min_power {a b m : ℤ} (u : 0≤ a) (v : 0≤ b) :
    (min a b)^216≤ m ↔ a^216≤ m ∨ b^216≤ m := by
  rcases le_total a b with h|h
  · rw [min_eq_left h]
    have := pow_le_pow_left₀ u h 216
    omega
  rw [min_eq_right h]
  have := pow_le_pow_left₀ v h 216
  omega

lemma selected (s : Site L t f) (y : Quartic g) (d : ∃ F G,IntegralRow g L F G)
    (l : L≠0) (j : 16*L.natAbs≤ N^2) (o : 0< B) (e : 2≤ N)
    (h : start g=finish f) (u : Fits N B f T) (v : Fits N B g T)
    (w : |s.c|^216≤ cost*|L|^67) : T.card≤1024*B+1 := by
  obtain ⟨_,_,p⟩ := d
  exact one l j o e s.degree y s.model p h u v (light w s.model.product s.nz)

#print axioms site
#print axioms min_power
#print axioms selected
end
end SigmaIvy

/-! An integral quartic path has at most 1024 B plus one samples passing the test on eight rows. -/

namespace SigmaIvy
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
open SigmaHolly (Site)
open SigmaCypress (Good)

theorem eight (l : L≠0) (s : 16*L.natAbs≤ N^2) (o : 0< B) (d : 2≤ N)
    (w : Family 4 K Z) (p : IntegralPath K Z L) (e : 7≤ K)
    (r : ∀ i≤7,Fits N B (Z i) T) : T.card≤1024*B+1 := by
  rcases T.eq_empty_or_nonempty with v|⟨t,v⟩
  · rw [v,card_empty];omega
  have pick (i) (j : i≤7) := site l s d (r i j) (quartic w (j.trans e)) (p i (j.trans e)) v
  obtain ⟨x₀,g₀⟩ := pick 0 (by decide)
  obtain ⟨x₁,g₁⟩ := pick 1 (by decide)
  obtain ⟨x₂,g₂⟩ := pick 2 (by decide)
  obtain ⟨x₃,g₃⟩ := pick 3 (by decide)
  obtain ⟨x₄,g₄⟩ := pick 4 (by decide)
  obtain ⟨x₅,g₅⟩ := pick 5 (by decide)
  obtain ⟨x₆,g₆⟩ := pick 6 (by decide)
  let m := (min |x₁.c| (min |x₂.c| (min |x₃.c| (min |x₄.c| (min |x₅.c| |x₆.c|)))))
  have j := seven (m₀:=m) l x₀ x₁ x₂ x₃ x₄ x₅ x₆
    (w.step 0 (by omega)) (w.step 1 (by omega)) (w.step 2 (by omega))
    (w.step 3 (by omega)) (w.step 4 (by omega)) (w.step 5 (by omega))
    g₀ g₁ g₂ g₃ g₄ g₅ g₆
    (by unfold m;positivity)
    (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
    (by unfold m;omega) (by unfold m;omega) (by unfold m;omega)
  unfold m at j
  rw [min_power] at j <;> try positivity
  rw [min_power] at j <;> try positivity
  rw [min_power] at j <;> try positivity
  rw [min_power] at j <;> try positivity
  rw [min_power] at j <;> try positivity
  rcases j with h|h|h|h|h|h
  · exact selected x₁ (quartic w (show 2≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 1 (by omega)) (r _ (by decide)) (r _ (by decide)) h
  · exact selected x₂ (quartic w (show 3≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 2 (by omega)) (r _ (by decide)) (r _ (by decide)) h
  · exact selected x₃ (quartic w (show 4≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 3 (by omega)) (r _ (by decide)) (r _ (by decide)) h
  · exact selected x₄ (quartic w (show 5≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 4 (by omega)) (r _ (by decide)) (r _ (by decide)) h
  · exact selected x₅ (quartic w (show 6≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 5 (by omega)) (r _ (by decide)) (r _ (by decide)) h
  · exact selected x₆ (quartic w (show 7≤ K by omega)) (p _ (by omega)) l s o d
      (w.step 6 (by omega)) (r _ (by decide)) (r _ (by decide)) h

#print axioms eight
end
end SigmaIvy

/-! Pass to an arithmetic progression where the integral estimate applies. -/

namespace SigmaIvy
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

lemma transfer {b c : ℕ} (w : Family 4 K Z) (e : 7≤ K)
    (a : Realized N K Z S) (r : ∀ i≤7,Fits N B (Z i) S)
    (h : SigmaIntegralPaths.Kept (start (Z 0)) S T b c)
    (p : 16≤ T.card) (n : 2≤ N) (l : 256*SigmaLattice.cost 4^2≤ N)
    (u : N^7< T.card^8) (b₀ : 0< B) : T.card≤1024*B+1 := by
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
  exact eight z (SigmaHazel.room (by omega) l u o) b₀ n (SigmaHazel.shifted w h.pos)
    (SigmaIntegralPaths.integral_path w a (by omega) h m.lc) e
    (fun i v => (r i v).adjusted h.from_set)


lemma surplus (k₀ : 6≤ k) (n : 1025^(4*k)≤ N) (j : 0< B) (s : B^k≤ N^(k-1))
    (w : N^(4*k-3)< t^(4*k)) : 1024*B+1< t := by
  by_contra! b
  apply w.not_ge
  calc
    _ ≤ (1025*B)^(4*k) := Nat.pow_le_pow_left (by omega) _
    _ = 1025^(4*k)*(B^k)^4 := by rw [mul_pow,←pow_mul,mul_comm k 4]
    _ ≤ N*(N^(k-1))^4 := Nat.mul_le_mul n (Nat.pow_le_pow_left s _)
    _ = _ := by rw [←pow_mul,←pow_succ',show (k-1)*4+1=4*k-3 by omega]

#print axioms Fits.adjusted
#print axioms transfer
#print axioms surplus
end
end SigmaIvy

/-! A uniform saving for rational quartic paths under the improved relative size bound. -/

namespace SigmaIvy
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
    ∀ K : ℕ,7≤ K → ∀ Z,Family 4 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      (∀ i≤7,Fits N B (Z i) S) → S.card^(2*k)≤ N^(2*k-1) := by
  filter_upwards [keep 4 (4*k) (by decide) (by omega),eventually_ge_atTop (1025^(4*k)),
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
end SigmaIvy
