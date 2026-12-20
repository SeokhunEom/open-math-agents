import SigmaHollyPaper

/-! A prime order obstruction to two consecutive large slopes after a change of order. -/

/-! A high order of the linear coefficient forces a stronger fall at the next contact. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma squeeze (w : Contact c d h s x y a z u v)
    (r : ord d≤ ord c) (j : ord h<2*ord d)
    (k : Deep p (ord h+1) (s*d)) :
    3*ord d≤ ord c+ord h+ord 3 := by
  by_contra! bad
  have l : Deep p (ord h+1) (v-h*y^2) := by
    rw [w.cofactor,show h*y^2-s*y*d+(a+1)*d^2-h*y^2=(a+1)*d^2-s*d*y by ring]
    exact (((Deep.of_le (order_pow (p:=p) w.right 2).ge).left _).down (by omega)).sub (k.right y)
  have v₀ := (l.order (by
    rw [padicValInt.mul w.quad (pow_ne_zero 2 w.value),order_pow w.value,w.unit (by omega)]
    omega) (mul_ne_zero w.quad (pow_ne_zero 2 w.value))).2
  have u₀ := w.total (p:=p)
  have m : Deep p (ord h) (d*s-2*h*y) := by
    rw [mul_comm d]
    exact (k.down (by omega)).sub (((Deep.of_le le_rfl).left 2).right y)
  have a₀ : Deep p (ord h+ord u) ((2*z+d)*(v*c)) := by
    rw [mul_comm,eq_neg_of_add_eq_zero_right w.slope]
    exact dvd_neg.mpr (m.mul (Deep.of_le le_rfl))
  have a₁ : Deep p (ord d+ord 3+1) (2*z+d) :=
    a₀.cancel (by rw [padicValInt.mul w.nonzero.2 w.left];omega) (mul_ne_zero w.nonzero.2 w.left)
  have g : Deep p (2*ord d+ord 3+1) (3*d^2) := by
    rw [w.identity,sq (2*z+d)]
    exact ((Deep.of_le (p:=p) (x:=u) (by omega)).left 4).sub ((a₁.mul a₁).down (by omega))
  have i := g.le (mul_ne_zero (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right))
  rw [padicValInt.mul (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right),order_pow w.right] at i
  omega

#print axioms squeeze
end
end SigmaFern

/-! Use the cubic coefficient to transport a rising slope order to the linear term of the output. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

def Turn (c d h s t x y : ℤ) :=
  t*d^3=h*c*d*(2*x+1)+(d*s-2*h*y)*c^2

lemma after (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (l : ord c< ord d) :
    Deep p (min (4*ord d) (ord h+ord c+ord d)) (t*d^3) := by
  have a₀ := w.norm_order l
  have b₀ := w.total (p:=p)
  have d₀ := Deep.of_le (p:=p) (le_refl (ord d))
  have c₀ := Deep.of_le (p:=p) (le_refl (ord c))
  have j : Deep p (ord c) z := by
    rw [w.diff]
    exact ((d₀.down l.le).right x).sub (c₀.right y)
  have e : Deep p (4*ord d) (v*c*(2*z+d)) :=
    (((Deep.of_le (le_refl (ord v))).mul c₀).mul
      ((j.left 2).add (d₀.down l.le))).down (by omega)
  have m : Deep p (4*ord d) ((d*s-2*h*y)*u) := by
    rw [eq_neg_of_add_eq_zero_left w.slope]
    exact dvd_neg.mpr e
  have n : Deep p (4*ord d-2*ord c) (d*s-2*h*y) :=
    m.cancel (by omega) w.nonzero.1
  rw [o,sq]
  have j₁ := (((Deep.of_le (p:=p) (le_refl (ord h))).mul c₀).mul d₀).right (2*x+1)
  exact (j₁.down (by omega)).add ((n.mul (c₀.mul c₀)).down (by omega))

#print axioms Turn
#print axioms after
end
end SigmaFern

/-! After a rise above one fourth of the total order, the next two orders satisfy a sharper weighted bound. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma peak (w : Contact c d h s x y a z u v) (k : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (e : ord h+2*ord c=ord b+2*ord d)
    (up : ord c< ord d) (high : ord b<2*ord d) :
    3*ord r≤ ord d+ord b+ord 3 := by
  have g := w.rise up
  have m : ord r≤ ord d := by
    by_contra! z
    have := k.rise z
    omega
  by_contra! bad
  have j := after w o up
  have v₁ : Deep p (ord b+1) (t*r) := by
    apply Deep.cancel (y:=d^3) (i:=min (4*ord d) (ord h+ord c+ord d)+ord r)
    · rw [mul_right_comm]
      exact j.mul (.of_le le_rfl)
    · rw [order_pow w.right]
      omega
    · exact pow_ne_zero 3 w.right
  exact bad.not_ge (squeeze k m (by omega) v₁)

lemma after_peak (w : Contact c d h s x y a z u v) (k : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (e : ord h+2*ord c=ord b+2*ord d)
    (up : ord c< ord d) (high : ord b<2*ord d) :
    3*(4*ord r)+4*ord d≤4*(ord b+2*ord d)+4*ord 3 := by
  have := peak w k o e up high
  omega

#print axioms peak
#print axioms after_peak
end
end SigmaFern

/-! A fall to a still large order makes the derivative of the norm a unit after dividing by the outgoing slope. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma unit (w : Contact c d h s x y a z u v) (drop : ord d< ord c)
    (big : ord h+2*ord c<4*ord d) :
    ord c+ord d< ord u ∧ ¬Deep p 1 (2*x+1) ∧ (2*z+d)≠0 ∧ ord (2*z+d)=ord d := by
  have i := SigmaHolly.cost w drop.le
  have k : ¬Deep p (ord d+1) (2*z+d) :=
    w.incompatible (.of_le (by omega))
  have g : ¬Deep p 1 (2*x+1) := by
    intro a₀
    apply k
    rw [w.diff,show 2*(d*x-c*y)+d=d*(2*x+1)-c*(2*y) by ring]
    exact ((Deep.of_le le_rfl).mul a₀).sub ((Deep.of_le drop).right _)
  have j : 2*z+d≠0 := fun y => k (show (p:ℤ)^(ord d+1)∣2*z+d by rw [y];exact dvd_zero _)
  have t := Deep.of_le (p:=p) (le_refl (ord d))
  have l : Deep p (ord d) (2*z+d) := by
    rw [w.diff]
    exact (((t.right x).sub ((Deep.of_le drop.le).right y)).left 2).add t
  exact ⟨by omega,g,j,le_antisymm (le_of_not_gt fun o => k (.of_le o)) (l.le j)⟩

#print axioms unit
end
end SigmaFern

/-! When both adjacent slope orders are large, the first derivative term has the full order of the quadratic coefficient. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma inner (w : Contact c d h s x y a z u v) (drop : ord d< ord c)
    (big : ord h+2*ord c<4*ord d) :
    Deep p (ord h) (d*s-2*h*y) := by
  obtain ⟨j,_,n,k⟩ := unit w drop big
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

#print axioms inner
end
end SigmaFern

/-! Dropping between two large slope orders makes the next linear coefficient too small for a second such step. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma lost (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (drop : ord d< ord c) (big : ord h+2*ord c<4*ord d) :
    ¬Deep p (ord h+2*ord c) (t*d^3) := by
  intro z₀
  have g := inner w drop big
  have r := (g.mul (Deep.of_le (p:=p) (order_pow w.left 2).ge))
  have j := z₀.sub r
  rw [o,add_sub_cancel_right,mul_comm (h*c*d)] at j
  have n := mul_ne_zero w.quad w.left
  exact (unit w drop big).2.1 (j.cancel
    (by rw [padicValInt.mul n w.right,padicValInt.mul w.quad w.left];omega)
    (mul_ne_zero n w.right))

lemma tied (w : Contact c d h s x y a z u v) (eq : ord d=ord c)
    (big : ord h<2*ord d) : Deep p (ord h) (s*d) := by
  have b : ord h≤ ord v := by
    by_contra! j
    have r : Deep p (ord v+1) ((d*s-2*h*y)*y+v) := by
      rw [show (d*s-2*h*y)*y+v=(a+1)*d^2-h*y^2 by rw [w.cofactor];ring]
      exact (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega)).sub
        ((Deep.of_le j).right _)
    have m : Deep p (ord v) ((d*s-2*h*y)*y) := by
      rw [←add_sub_cancel_right ((d*s-2*h*y)*y) v]
      exact (r.down (by omega)).sub (Deep.of_le le_rfl)
    have k : Deep p (ord v) (d*s-2*h*y) := m.cancel (by rw [w.unit (by omega)];omega) w.value
    have u₀ := w.total (p:=p)
    have a₀ : Deep p (ord v+ord u) ((2*z+d)*(v*c)) := by
      rw [mul_comm,eq_neg_of_add_eq_zero_right w.slope]
      exact dvd_neg.mpr (k.mul (Deep.of_le le_rfl))
    exact w.incompatible (.of_le (by omega)) (a₀.cancel
      (by rw [padicValInt.mul w.nonzero.2 w.left];omega) (mul_ne_zero w.nonzero.2 w.left))
  have j : Deep p (ord h) (s*d*y) := by
    rw [show s*d*y=h*y^2+(a+1)*d^2-v by rw [w.cofactor];ring]
    exact (((Deep.of_le le_rfl).right _).add
      (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega))).sub (.of_le b)
  exact j.cancel (by rw [w.unit (by omega)];omega) w.value

#print axioms lost
#print axioms tied
end
end SigmaFern

/-! Two consecutive large orders force the preceding order to equal the first one. -/

namespace SigmaFern
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma entry (w : Contact c d h s x y a z u v)
    (first : ord h<2*ord c) (second : ord h+2*ord c<4*ord d) :
    Deep p (ord h+2*ord c) (s*c^3) := by
  have k : ord d≤ ord c := by
    by_contra! z
    have := w.rise z
    omega
  have j : Deep p (ord h) (d*s) := by
    rcases k.eq_or_lt with i|i
    · rw [mul_comm]
      exact tied w i (by omega)
    have g := (inner w i second).add (((Deep.of_le (p:=p) (le_refl (ord h))).left 2).right y)
    rwa [sub_add_cancel] at g
  apply Deep.cancel (y:=d) (i:=ord h+3*ord c) _ (by omega) w.right
  rw [mul_comm _ d,←mul_assoc]
  exact j.mul (.of_le (order_pow w.left 3).ge)

theorem previous (w : Contact c d h s x y a z u v) (k : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (e : ord h+2*ord c=ord b+2*ord d)
    (first : ord b+ord 3<2*ord d) (second : ord b+2*ord d+ord 3<4*ord r) :
    ord c=ord d := by
  rcases lt_trichotomy (ord c) (ord d) with down|eq|up
  · have := peak w k o e down (by omega)
    omega
  · exact eq
  apply False.elim
  apply lost w o up (by omega)
  rw [e]
  exact entry k (by omega) (by omega)

#print axioms entry
#print axioms previous
end
end SigmaFern

/-! Extract the cubic coefficient of the quartic polynomial identity around the common sample. -/

namespace SigmaFern
noncomputable section


lemma third {H B A C U I J W D Y : ℚ}
    (e : ∀ t : ℚ,(H*t^2+B*t+A+1)*((C*t+U)^2+(C*t+U)+1)-1=
      (I*t^2+J*t+W)*(D*t+Y)^2)
    (z : H*C^2=I*D^2) :
    J*D^3=H*C*D*(2*U+1)+(D*B-2*H*Y)*C^2 := by
  have a := e 2
  have b := e (-2)
  have c := e 1
  have d := e (-1)
  linear_combination -D/12*a + D/12*b + D/6*c - D/6*d + 2*Y*z

#print axioms third
end
end SigmaFern

/-! Keep the same translated linear coefficient on both sides of each interior site. -/

namespace SigmaFern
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
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p

def h (x : Site L t f) := x.other.leadingCoeff

def linear (x : Site L t f) : ℤ :=
  (quad x.model.cofactor x.degree.two x.record.2).choose

lemma height (x : Site L t f) : h x*x.c^2=L := x.model.product

lemma record (x : Site L t f) (y : Site L t g) (e : start g=finish f) :
    (∃ z u v : ℤ,Contact x.c y.c (h x) (linear x) x.q y.q x.a z u v) ∧
    Turn x.c y.c (h x) (linear x) (linear y) x.q y.q := by
  have k (w : ℚ) : f.2.eval (t+w:ℚ)=(h x:ℚ)*w^2+linear x*w+x.a :=
    (quad x.model.cofactor x.degree.two x.record.2).choose_spec w
  have l (w : ℚ) : g.2.eval (t+w:ℚ)=(h y:ℚ)*w^2+linear y*w+y.a :=
    (quad y.model.cofactor y.degree.two y.record.2).choose_spec w
  have j (w : ℚ) := congrArg (Polynomial.eval (t+w:ℚ)) e.symm
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
    line x.model.base x.degree.linear x.record.1,
    line y.model.base y.degree.linear y.record.1,k,l] at j
  have d : (y.base.leadingCoeff:ℚ)≠0 := by exact_mod_cast y.nz
  have b := extract_shift d j rfl
  constructor
  · refine ⟨_,_,_,x.nz,y.nz,leading x.model.cofactor (by rw [x.degree.two];decide),
      by exact_mod_cast y.positive,y.unit,rfl,rfl,rfl,?_,?_⟩
    · exact_mod_cast b.1
    exact_mod_cast b.2
  have z := third j (by exact_mod_cast (height x).trans (height y).symm)
  unfold Turn
  exact_mod_cast z

#print axioms h
#print axioms linear
#print axioms height
#print axioms record
end
end SigmaFern

/-! Translate the prime order estimates to three successive integral charts. -/

namespace SigmaFern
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
open SigmaHolly (Site)
open SigmaHazel (Contact quad extract_shift order_pow)
variable {p : ℕ} [Fact p.Prime]
local notation "ord" => padicValInt p

lemma total (x : Site L t f) : ord (h x)+2*ord x.c=ord L := by
  have u : h x≠0 := leading x.model.cofactor (by rw [x.degree.two];decide)
  rw [←order_pow x.nz,←padicValInt.mul u (pow_ne_zero 2 x.nz),height]

def High (p : ℕ) (x : Site L t f) := padicValInt p L+padicValInt p 3<4*padicValInt p x.c

theorem high_previous (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂)
    (o : start f₁=finish f₀) (b : start f₂=finish f₁)
    (r : High p y) (j : High p z) : ord x.c=ord y.c := by
  obtain ⟨⟨_,_,_,e⟩,w⟩ := record x y o
  obtain ⟨⟨_,_,_,k⟩,_⟩ := record y z b
  unfold High at r j
  have g := total (p:=p) y
  exact previous e k w ((total x).trans g.symm) (by omega) (by omega)

theorem high_peak (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂)
    (o : start f₁=finish f₀) (b : start f₂=finish f₁)
    (r : High p y) (j : ord x.c< ord y.c) :
    ord y.c+3*ord z.c≤ ord L+ord 3 := by
  obtain ⟨⟨_,_,_,e⟩,w⟩ := record x y o
  obtain ⟨⟨_,_,_,k⟩,_⟩ := record y z b
  unfold High at r
  have g := total (p:=p) y
  have := peak e k w ((total x).trans g.symm) j (by omega)
  omega

#print axioms total
#print axioms High
#print axioms high_previous
#print axioms high_peak
end
end SigmaFern
