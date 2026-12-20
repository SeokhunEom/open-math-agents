import SigmaFernPaper

/-! Coprimality at three for every interior quotient of slopes in a quartic trajectory. -/

/-! Divide the two slopes by the same power of three before using the doubled contact equation. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def norm (C D x y : ℤ) := (D*x-C*y)^2+(D*x-C*y)*D+D^2
def tail (C D a x y : ℤ) := (a+1)*(norm C D x y)^2-D^2*norm C D x y+
    D^2*C*(2*(D*x-C*y)+D)*y

lemma scale (w : Contact c d h s x y a z u v) (j : ℕ) (k : c=3^j*C) (l : d=3^j*D) :
    h*(y^2*(norm C D x y)^2)=d^2*tail C D a x y := by
  have e : u^2*(h*y^2)=((a+1)*d^2)*u^2-d^4*u+d^4*c*(2*z+d)*y := by
    linear_combination u^2*w.cofactor - u*y*w.slope - (u-c*(2*z+d)*y)*w.product
  have q : u=(3^j)^2*norm C D x y := by
    rw [w.norm,w.diff,k,l,norm]
    ring
  rw [q,w.diff,k,l] at e
  apply mul_left_cancel₀ (show ((3:ℤ)^j)^4≠0 by positivity)
  rw [tail,l]
  linear_combination e

lemma split (x : ℤ) (n : x≠0) (l : j≤ ord x) :
    ∃ C : ℤ,x=3^j*C ∧ (3∣C ↔ j< ord x) := by
  obtain ⟨C,r⟩ := (show (3:ℤ)^j∣x from Deep.of_le l)
  refine ⟨C,r,⟨fun b => ?_,fun b => ?_⟩⟩
  · have h : Deep 3 (j+1) x := by
      rw [Deep,r,pow_succ]
      exact mul_dvd_mul_left _ b
    exact h.le n
  have h : (3:ℤ)^(j+1)∣x := Deep.of_le b
  rw [pow_succ,r] at h
  exact (mul_dvd_mul_iff_left (by positivity : (3:ℤ)^j≠0)).mp h

#print axioms norm
#print axioms tail
#print axioms scale
#print axioms split
end
end SigmaCypress

/-! At an unequal pair of orders the normalized norm is one modulo three, with different residues for a rise and a fall. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma multiple {w : ℤ} : (w : ZMod 3)=0 ↔ 3∣w := by
  simpa using ZMod.intCast_zmod_eq_zero_iff_dvd w 3

lemma unit {w : ℤ} (x : (w : ZMod 3)≠0) : w≠0 ∧ ord w=0 := by
  have n : ¬(3:ℤ)∣w := mt multiple.mpr x
  exact ⟨fun h => n (by rw [h];exact dvd_zero _),
    padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr n))⟩

lemma residue (e : (x:ZMod 3)=2) (f : (y:ZMod 3)=2) (g : (a:ZMod 3)=1)
    (k : ((C:ZMod 3)=0 ∧ (D:ZMod 3)≠0 ∧ B=1) ∨
      ((D:ZMod 3)=0 ∧ (C:ZMod 3)≠0 ∧ B=2)) :
    ((y^2*(norm C D x y)^2:ℤ):ZMod 3)=1 ∧
    ((tail C D a x y:ℤ):ZMod 3)=(B:ZMod 3) := by
  unfold tail norm
  push_cast
  rw [e,f,g]
  rcases k with ⟨c,d,rfl⟩|⟨d,c,rfl⟩
  · rw [c]
    generalize (D:ZMod 3)=b at d ⊢
    fin_cases b <;> first | contradiction | decide
  · rw [d]
    generalize (C:ZMod 3)=b at c ⊢
    fin_cases b <;> first | contradiction | decide

def Above (j : ℕ) (s : ℤ) := Deep 3 (j+1) s

lemma reduce (k : h*W=d^2*E) (w : (W:ZMod 3)=1) (g : (E:ZMod 3)=(B:ZMod 3))
    (j : d≠0) : Above (2*ord d) (h-B*d^2) := by
  have a₀ : Deep 3 1 (E-B*W) := by
    change (3:ℤ)^1 ∣ (E-B*W)
    rw [pow_one,←multiple]
    push_cast
    rw [g,w,mul_one,sub_self]
  have b₀ := (Deep.of_le (p:=3) (order_pow j 2).ge).mul a₀
  rw [show d^2*(E-B*W)=(h-B*d^2)*W by rw [sub_mul,k];ring] at b₀
  obtain ⟨o,u⟩ := unit (show (W:ZMod 3)≠0 by rw [w];decide)
  exact b₀.cancel (by rw [u]) o

#print axioms multiple
#print axioms unit
#print axioms residue
#print axioms Above
#print axioms reduce
end
end SigmaCypress

/-! The two unequal cases give opposite unit parts of the common quartic coefficient at three. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

structure PrimeRow (x y a : ℤ) : Prop where
  left : (x:ZMod 3)=2
  right : (y:ZMod 3)=2
  factor : (a:ZMod 3)=1

lemma compare_residue (w : Contact c d h s x y a z u v) (p : PrimeRow x y a)
    (j : ℕ) (k : c=3^j*C) (l : d=3^j*D) (t : (3∣C ∧ ¬3∣D ∧ B=1) ∨ (3∣D ∧ ¬3∣C ∧ B=2)) :
    Above (2*ord d) (h-B*d^2) := by
  have r := residue (C:=C) (D:=D) (B:=B) p.left p.right p.factor (by simpa [multiple] using t)
  exact reduce (scale w j k l) r.1 r.2 w.right

lemma rise (w : Contact c d h s x y a z u v) (p : PrimeRow x y a) (r : ord c< ord d) :
    Above (2*ord d) (h-2*d^2) := by
  obtain ⟨C,o,i⟩ := split c w.left le_rfl
  obtain ⟨D,u,k⟩ := split d w.right r.le
  exact compare_residue w p _ o u (.inr ⟨k.mpr r,mt i.mp (lt_irrefl _),rfl⟩)

lemma fall (w : Contact c d h s x y a z u v) (p : PrimeRow x y a) (r : ord d< ord c) :
    Above (2*ord d) (h-d^2) := by
  obtain ⟨C,o,i⟩ := split c w.left r.le
  obtain ⟨D,u,k⟩ := split d w.right le_rfl
  simpa only [one_mul] using compare_residue (B:=1) w p _ o u (.inl ⟨i.mpr r,mt k.mp (lt_irrefl _),rfl⟩)

#print axioms PrimeRow
#print axioms compare_residue
#print axioms rise
#print axioms fall
end
end SigmaCypress

/-! The quadratic norm at three can vanish to order one, in which case the remaining tail vanishes as well. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma derivative (w : 3 ∣ norm C D x y) : 3 ∣ 2*(D*x-C*y)+D := by
  let m := 2*(D*x-C*y)+D
  have k : (3:ℤ)∣m^2 := by
    rw [show m^2=4*norm C D x y-3*D^2 by unfold norm m;ring]
    exact dvd_sub (dvd_mul_of_dvd_right w _) (dvd_mul_right _ _)
  exact (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow k

lemma ramification (n : ¬3 ∣ D) (w : 3 ∣ norm C D x y) :
    3 ∣ tail C D a x y ∧ norm C D x y≠0 ∧ ord (norm C D x y)=1 := by
  have i := derivative w
  have j : ¬Deep 3 2 (norm C D x y) := by
    intro l
    have t : (3:ℤ)^2∣3*D^2 := by
      rw [show 3*D^2=4*norm C D x y-(2*(D*x-C*y)+D)^2 by unfold norm;ring]
      exact dvd_sub (dvd_mul_of_dvd_right (show (3:ℤ)^2∣norm C D x y from l) _)
        (pow_dvd_pow_of_dvd i 2)
    rw [sq (3:ℤ)] at t
    exact n ((show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow
      ((mul_dvd_mul_iff_left (by decide : (3:ℤ)≠0)).mp t))
  have o : norm C D x y≠0 := fun k => j (show (3:ℤ)^2∣norm C D x y by rw [k];exact dvd_zero _)
  refine ⟨?_,o,le_antisymm (le_of_not_gt fun e => j (.of_le e)) ?_⟩
  · unfold tail
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right (show 3∣(norm C D x y)^2 by rw [sq];exact dvd_mul_of_dvd_right w _) _)
      (dvd_mul_of_dvd_right w _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right i _) _)
  exact (show Deep 3 1 (norm C D x y) by simpa [Deep] using w).le o

#print axioms derivative
#print axioms ramification
end
end SigmaCypress

/-! Equal slope orders at three have a loss of at most one in the order of the quadratic coefficient. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma lower (w : Contact c d h s x y a z u v) (p : PrimeRow x y a) (r : ord c=ord d) :
    2*ord d ≤ ord h+1 := by
  obtain ⟨C,o,_⟩ := split c w.left r.ge
  obtain ⟨D,u,k⟩ := split d w.right le_rfl
  have e := scale w _ o u
  have g : ord y=0 := (unit (show (y:ZMod 3)≠0 by rw [p.right];decide)).2
  have j := Deep.of_le (p:=3) (order_pow w.right 2).ge
  by_cases m : 3 ∣ norm C D x y
  · obtain ⟨a₀,n,b⟩ := ramification (a:=a) (mt k.mp (lt_irrefl _)) m
    have q := j.mul (show Deep 3 1 (tail C D a x y) by simpa [Deep] using a₀)
    rw [←e] at q
    have f := mul_ne_zero (pow_ne_zero 2 w.value) (pow_ne_zero 2 n)
    have t := q.le (mul_ne_zero w.quad f)
    rw [padicValInt.mul w.quad f,padicValInt.mul (pow_ne_zero 2 w.value) (pow_ne_zero 2 n),
      order_pow w.value,order_pow n,g,b] at t
    omega
  obtain ⟨n,b⟩ := unit (mt multiple.mp m)
  have q := j.right (tail C D a x y)
  rw [←e] at q
  have f := mul_ne_zero (pow_ne_zero 2 w.value) (pow_ne_zero 2 n)
  have t := q.le (mul_ne_zero w.quad f)
  rw [padicValInt.mul w.quad f,padicValInt.mul (pow_ne_zero 2 w.value) (pow_ne_zero 2 n),
    order_pow w.value,order_pow n,g,b] at t
  omega

#print axioms lower
end
end SigmaCypress

/-! Two unit parts at equal order cannot differ by a factor of two times a square at three. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma times_two (d₀ : d≠0) : ord (2*d^2)=2*ord d := by
  rw [padicValInt.mul (by decide : (2:ℤ)≠0) (pow_ne_zero 2 d₀),
    (unit (show ((2:ℤ):ZMod 3)≠0 by decide)).2,order_pow d₀,zero_add]

lemma transfer (j : h*c^2=b*d^2) (d₀ : d≠0) (c₀ : c≠0) (l : Above (2*ord d) (h-B*d^2)) :
    Above (2*ord c) (b-B*c^2) := by
  have w := (show Deep 3 (2*ord d+1) (h-B*d^2) from l).mul
    (Deep.of_le (p:=3) (order_pow c₀ 2).ge)
  rw [show (h-B*d^2)*c^2=(b-B*c^2)*d^2 by linear_combination j] at w
  exact w.cancel (by rw [order_pow d₀];omega) (pow_ne_zero 2 d₀)

lemma opposite (c₀ : c≠0) (r₀ : r≠0) (e : Above (2*ord c) (b-2*c^2))
    (t : Above (2*ord r) (b-r^2)) : False := by
  have a₁ := (show Deep 3 (2*ord c+1) (b-2*c^2) from e).order (times_two c₀)
    (mul_ne_zero (by decide : (2:ℤ)≠0) (pow_ne_zero 2 c₀))
  have a₂ := (show Deep 3 (2*ord r+1) (b-r^2) from t).order (order_pow r₀ 2) (pow_ne_zero 2 r₀)
  have eq : ord r=ord c := by omega
  unfold Above at e t
  rw [eq] at t
  obtain ⟨C,o,i⟩ := split c c₀ le_rfl
  obtain ⟨R,y,_⟩ := split r r₀ eq.ge
  have m := t.sub e
  rw [show b-r^2-(b-2*c^2)=(2*C^2-R^2)*3^(2*ord c) by
    rw [mul_comm 2 (ord c),pow_mul];conv_lhs => rw [o,y]
    ring] at m
  have k : Deep 3 1 (2*C^2-R^2) := by
    change (3:ℤ)^(2*ord c+1) ∣ (2*C^2-R^2)*3^(2*ord c) at m
    rw [pow_succ,mul_comm ((3:ℤ)^(2*ord c))] at m
    exact (mul_dvd_mul_iff_right (by positivity : (3:ℤ)^(2*ord c)≠0)).mp m
  have d : ((2*C^2-R^2:ℤ):ZMod 3)=0 := multiple.mpr (by simpa [Deep] using k)
  have n : (C:ZMod 3)≠0 := mt multiple.mp (mt i.mp (lt_irrefl _))
  push_cast at d
  have z : ∀ i j : ZMod 3,i≠0 → 2*i^2-j^2≠0 := by decide
  exact z _ _ n d

#print axioms times_two
#print axioms transfer
#print axioms opposite
end
end SigmaCypress

/-! At the middle chart a rise before it and a fall after it are both impossible at three. -/

namespace SigmaCypress
noncomputable section
open SigmaHazel (Deep Contact order_pow)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B C D E W : ℤ}
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

lemma rising (w : Contact c d h s x y a z u v) (p : PrimeRow x y a) (r : ord c< ord d) :
    ord h=2*ord d :=
  ((show Deep 3 (2*ord d+1) (h-2*d^2) from rise w p r).order
    (times_two w.right) (mul_ne_zero (by decide : (2:ℤ)≠0) (pow_ne_zero 2 w.right))).2

lemma falling (w : Contact c d h s x y a z u v) (p : PrimeRow x y a) (r : ord d< ord c) :
    ord h=2*ord d :=
  ((show Deep 3 (2*ord d+1) (h-d^2) from fall w p r).order
    (order_pow w.right 2) (pow_ne_zero 2 w.right)).2

theorem bend (w : Contact c d h s x y a z u v) (g : Contact d r b t y n A Z U V)
    (p : PrimeRow x y a) (q : PrimeRow y n A) (j : h*c^2=b*d^2) :
    2*ord d≤ ord b+1 ∧ ord d≤ ord c ∧ ord d≤ ord r := by
  have e : ord h+2*ord c=ord b+2*ord d := by
    rw [←order_pow w.left,←order_pow w.right,
      ←padicValInt.mul w.quad (pow_ne_zero 2 w.left),j,
      padicValInt.mul g.quad (pow_ne_zero 2 w.right)]
  have a₀ : 2*ord d≤ ord b+1 := by
    by_contra! f
    have l : ord c< ord d := by
      rcases lt_trichotomy (ord c) (ord d) with l|l|l
      · exact l
      · have := lower w p l
        omega
      · have := falling w p l
        omega
    have m : ord r< ord d := by
      rcases lt_trichotomy (ord d) (ord r) with m|m|m
      · have := rising g q m
        omega
      · have := lower g q m
        omega
      · exact m
    exact opposite w.left g.right (transfer j w.right w.left (rise w p l)) (fall g q m)
  refine ⟨a₀,?_,?_⟩
  · by_contra! f
    have := rising w p f
    omega
  by_contra! f
  have := falling g q f
  omega

#print axioms rising
#print axioms falling
#print axioms bend
end
end SigmaCypress

/-! At a prime sample every interior base slope on an integral quartic walk has the same order at three. -/

namespace SigmaCypress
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
open SigmaFern (h height record)
local notation "ord" => padicValInt 3
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def Good (x : Site L t f) := x.q % 3 = 2 ∧ x.a % 3 = 1

lemma make (x : Site L t f) (y : Site L t g) (u : Good x) (v : Good y) :
    PrimeRow x.q y.q x.a := by
  have i {n m : ℕ} (h : n%3=m) (k : m<3) : (n:ZMod 3)=m :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h.trans (Nat.mod_eq_of_lt k).symm)
  constructor
  · simpa using i u.1 (by decide)
  · simpa using i v.1 (by decide)
  simpa using i u.2 (by decide)

lemma middle (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁)
    (k : Good x) (l : Good y) (m : Good z) :
    4*ord y.c≤ ord L+1 ∧ ord y.c≤ ord x.c ∧ ord y.c≤ ord z.c := by
  obtain ⟨⟨_,_,_,p⟩,_⟩ := record x y e
  obtain ⟨⟨_,_,_,q⟩,_⟩ := record y z b
  obtain ⟨d,r⟩ := bend p q (make x y k l) (make y z l m) ((height x).trans (height y).symm)
  have := SigmaFern.total (p:=3) y
  exact ⟨by omega,r⟩

theorem equal (x : Site L t f₀) (y : Site L t f₁) (z : Site L t f₂) (w : Site L t f₃)
    (e : start f₁=finish f₀) (b : start f₂=finish f₁) (d : start f₃=finish f₂)
    (k : Good x) (l : Good y) (m : Good z) (n : Good w) :
    ord y.c=ord z.c :=
  le_antisymm (middle x y z e b k l m).2.2 (middle y z w b d l m n).2.1

#print axioms Good
#print axioms make
#print axioms middle
#print axioms equal
end
end SigmaCypress
