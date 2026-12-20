import SigmaQuarticAll

/-! A cubic divisibility for adjacent slopes and a uniform count on rational quartic paths. -/

/-! Elementary integral orders with an explicit convention for a zero factor. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
local notation "ord" => padicValInt p

def Deep (p i : ℕ) (x : ℤ) := (p:ℤ)^i ∣ x

lemma Deep.of_le (h : i≤ ord x) : Deep p i x :=
  dvd_trans (pow_dvd_pow _ h) (padicValInt_dvd x)

lemma Deep.le [Fact p.Prime] (h : Deep p i x) (a : x≠0) : i≤ ord x := by
  rw [Deep,←Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast] at h
  exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr a)).mp h

lemma Deep.down (h : Deep p i x) (l : j≤ i) : Deep p j x :=
  dvd_trans (pow_dvd_pow _ l) h

lemma Deep.mul (h : Deep p i x) (t : Deep p j y) : Deep p (i+j) (x*y) := by
  rw [Deep,pow_add]
  exact mul_dvd_mul h t

lemma Deep.left (h : Deep p i x) (y : ℤ) : Deep p i (y*x) :=
  Dvd.dvd.mul_left h _

lemma Deep.right (h : Deep p i x) (y : ℤ) : Deep p i (x*y) :=
  Dvd.dvd.mul_right h _

lemma Deep.add (h : Deep p i x) (t : Deep p i y) : Deep p i (x+y) := dvd_add h t
lemma Deep.sub (h : Deep p i x) (t : Deep p i y) : Deep p i (x-y) := dvd_sub h t

variable [Fact p.Prime]

lemma Deep.cancel (h : Deep p i (x*y)) (t : i≥ j+ord y) (a : y≠0) :
    Deep p j x := by
  by_cases z : x=0
  · rw [z,Deep];exact dvd_zero _
  have g := h.le (mul_ne_zero z a)
  rw [padicValInt.mul z a] at g
  exact .of_le (by omega)

lemma Deep.order (h : Deep p (i+1) (x-y)) (t : ord y=i) (a : y≠0) :
    x≠0 ∧ ord x=i := by
  have n : ¬Deep p (i+1) x := by
    intro l
    have v := l.sub h
    rw [sub_sub_cancel] at v
    have := v.le a
    omega
  have z : x≠0 := by
    rintro rfl
    exact n (dvd_zero _)
  have v := (h.down (Nat.le_succ i)).add (Deep.of_le t.ge)
  rw [sub_add_cancel] at v
  exact ⟨z,le_antisymm (le_of_not_gt fun r => n (.of_le r)) (v.le z)⟩

lemma order_pow (a : x≠0) (k : ℕ) : ord (x^k)=k*ord x := by
  induction k with
  | zero =>
    rw [pow_zero,zero_mul,padicValInt.eq_zero_iff]
    exact .inr (.inr fun v => (Fact.out : p.Prime).not_dvd_one (Int.natCast_dvd_natCast.mp
      (show (p:ℤ)∣((1:ℕ):ℤ) by simpa using v)))
  | succ k h =>
    rw [pow_succ,padicValInt.mul (pow_ne_zero k a) a,h,Nat.succ_mul]

#print axioms Deep.of_le
#print axioms Deep.le
#print axioms Deep.down
#print axioms Deep.mul
#print axioms Deep.left
#print axioms Deep.right
#print axioms Deep.add
#print axioms Deep.sub
#print axioms Deep.cancel
#print axioms Deep.order
#print axioms order_pow
end
end SigmaHazel

/-! The two contact equations suffice for the local calculation. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

structure Contact (c d h s x y a z u v : ℤ) : Prop where
  left : c≠0
  right : d≠0
  quad : h≠0
  value : y≠0
  sign : Int.gcd d y=1
  diff : z=d*x-c*y
  norm : u=z^2+z*d+d^2
  cofactor : v=h*y^2-s*y*d+(a+1)*d^2
  product : u*v=d^4
  slope : (d*s-2*h*y)*u+v*c*(2*z+d)=0

variable (w : Contact c d h s x y a z u v)
include w

omit [Fact p.Prime] in
lemma Contact.nonzero : u≠0 ∧ v≠0 := by
  have k : u*v≠0 := w.product.symm ▸ pow_ne_zero 4 w.right
  exact ⟨left_ne_zero_of_mul k,right_ne_zero_of_mul k⟩

lemma Contact.total : ord u+ord v=4*ord d := by
  rw [←padicValInt.mul w.nonzero.1 w.nonzero.2,w.product,order_pow w.right]

lemma Contact.unit (l : 0< ord d) : ord y=0 := by
  apply padicValInt.eq_zero_iff.mpr
  right;right
  intro t
  have j : (p:ℤ)∣d := by simpa [Deep] using (Deep.of_le l)
  have b := Int.dvd_gcd j t
  rw [w.sign] at b
  exact (Fact.out : p.Prime).not_dvd_one b

lemma Contact.norm_order (l : ord c< ord d) : ord u=2*ord c := by
  have t : Deep p (ord c+1) (z-(-(c*y))) := by
    rw [w.diff,sub_neg_eq_add,sub_add_cancel]
    exact (Deep.of_le l).right _
  have q := t.order (by
    rw [show ord (-(c*y))=ord (c*y) from congrArg (padicValNat p) (Int.natAbs_neg _),
      padicValInt.mul w.left w.value,w.unit (by omega),add_zero])
    (neg_ne_zero.mpr (mul_ne_zero w.left w.value))
  have g : Deep p (2*ord c+1) (u-z^2) := by
    rw [w.norm,show z^2+z*d+d^2-z^2=z*d+d*d by ring]
    have i := Deep.of_le (le_refl (ord d))
    exact ((Deep.of_le q.2.ge).mul i |>.down (by omega)).add ((i.mul i).down (by omega))
  exact (g.order (by rw [order_pow q.1,q.2]) (pow_ne_zero 2 q.1)).2

#print axioms Contact.nonzero
#print axioms Contact.total
#print axioms Contact.unit
#print axioms Contact.norm_order
end
end SigmaHazel

/-! If the order of the base slope rises then the full square of the new slope divides the cofactor coefficient locally. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable (w : Contact c d h s x y a z u v)
include w

lemma Contact.rise (l : ord c< ord d) : 2*ord d ≤ ord h := by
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
  have r : Deep p (2*ord d) (d*s-2*h*y) := m.cancel (by omega) w.nonzero.1
  have z₀ : Deep p (2*ord d) (h*y^2) := by
    have t : Deep p (2*ord d) v := .of_le (by omega)
    have s₀ := (Deep.of_le (p:=p) (x:=d^2) (order_pow w.right 2).ge).left (a+1)
    rw [show h*y^2=(a+1)*d^2-(v+(d*s-2*h*y)*y) by rw [w.cofactor];ring]
    exact s₀.sub (t.add (r.right y))
  have z₁ := z₀.le (mul_ne_zero w.quad (pow_ne_zero 2 w.value))
  rw [padicValInt.mul w.quad (pow_ne_zero 2 w.value),order_pow w.value,w.unit (by omega)] at z₁
  omega

#print axioms Contact.rise
end
end SigmaHazel

/-! An excessive common divisor would make both the quadratic norm and its derivative too divisible, even above three. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable (w : Contact c d h s x y a z u v)
include w

omit [Fact p.Prime] in
lemma Contact.identity : 3*d^2=4*u-(2*z+d)^2 := by rw [w.norm];ring

lemma Contact.incompatible (r : Deep p (2*ord d+2) u)
    (t : Deep p (ord d+1) (2*z+d)) : False := by
  have b : Deep p (2*ord d+2) (3*d^2) := by
    rw [w.identity,sq (2*z+d)]
    exact (r.left 4).sub ((t.mul t).down (by omega))
  have a₀ : Deep p 2 3 := b.cancel (by rw [order_pow w.right];omega) (pow_ne_zero 2 w.right)
  have i : p^2∣3 := by exact_mod_cast (show (p:ℤ)^2∣(3:ℤ) from a₀)
  have j := Nat.le_of_dvd (by decide : 0<3) i
  have k := (Fact.out : p.Prime).two_le
  nlinarith

lemma Contact.fall (r : ord d ≤ ord c) : 3*ord d ≤ ord c+2*ord h := by
  by_contra! bad
  have l : ord h< ord d := by omega
  have t := Deep.of_le (p:=p) (le_refl (ord d))
  have k : Deep p (ord h+1) (v-h*y^2) := by
    rw [w.cofactor,show h*y^2-s*y*d+(a+1)*d^2-h*y^2=(a+1)*d*d-s*y*d by ring]
    exact ((t.left _).sub (t.left _)).down l
  have v₀ := (k.order (by
    rw [padicValInt.mul w.quad (pow_ne_zero 2 w.value),order_pow w.value,w.unit (by omega)]
    omega) (mul_ne_zero w.quad (pow_ne_zero 2 w.value))).2
  have u₀ := w.total (p:=p)
  have m : Deep p (ord h) (d*s-2*h*y) := by
    exact ((t.down l.le).right s).sub (((Deep.of_le le_rfl).left 2).right y)
  have a₀ : Deep p (ord h+ord u) ((2*z+d)*(v*c)) := by
    rw [mul_comm,eq_neg_of_add_eq_zero_right w.slope]
    exact dvd_neg.mpr (m.mul (Deep.of_le le_rfl))
  exact w.incompatible (.of_le (by omega)) (a₀.cancel
    (by rw [padicValInt.mul w.nonzero.2 w.left];omega) (mul_ne_zero w.nonzero.2 w.left))

#print axioms Contact.identity
#print axioms Contact.incompatible
#print axioms Contact.fall
end
end SigmaHazel

/-! Combine the local slope inequalities at all primes. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}

theorem Contact.cube (w : Contact c d h s x y a z u v) :
    d^3 ∣ c*h^2 := by
  have m := pow_ne_zero 3 w.right
  have n := mul_ne_zero w.left (pow_ne_zero 2 w.quad)
  rw [←Int.natAbs_dvd_natAbs,←Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr m) (Int.natAbs_ne_zero.mpr n)]
  intro p
  by_cases hp : p.Prime
  · let : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    change padicValInt p (d^3) ≤ padicValInt p (c*h^2)
    rw [order_pow w.right,padicValInt.mul w.left (pow_ne_zero 2 w.quad),order_pow w.quad]
    rcases le_or_gt (padicValInt p d) (padicValInt p c) with r|r
    · exact w.fall r
    have := w.rise r
    omega
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

theorem Contact.pair (w : Contact c d h s x y a z u v) :
    (c*d)^3 ∣ (h*c^2)^2 := by
  rw [mul_pow,show (h*c^2)^2=c^3*(c*h^2) by ring]
  exact mul_dvd_mul_left _ w.cube

#print axioms Contact.cube
#print axioms Contact.pair
end
end SigmaHazel

/-! The constant and linear terms vanish after moving the output base to zero. -/

namespace SigmaHazel
noncomputable section
variable {A B C D E F G H I J U V W Y : ℚ}

lemma extract (e : ∀ t : ℚ,(A*t^2+B*t+C)*(D*t^2+E*t+F)-G=(H*t^2+I*t+J)*t^2) :
    F*C=G ∧ B*F+C*E=0 := by
  have c := e 0
  norm_num at c
  have b := e 1
  have d := e (-1)
  have y := e 2
  have z := e (-2)
  constructor
  · linarith only [c]
  linear_combination b*2/3 - d*2/3 - y/12 + z/12

lemma extract_shift (p : D≠0)
    (e : ∀ t : ℚ,(H*t^2+B*t+A+1)*((C*t+U)^2+(C*t+U)+1)-1=
      (I*t^2+J*t+W)*(D*t+Y)^2)
    (x : V=D*U-C*Y) :
    let n := V^2+V*D+D^2
    let m := H*Y^2-B*Y*D+(A+1)*D^2
    n*m=D^4 ∧ (D*B-2*H*Y)*n+m*C*(2*V+D)=0 := by
  intro n m
  have a (t : ℚ) :
      (H*t^2+(D*B-2*H*Y)*t+m)*(C^2*t^2+(C*(2*V+D))*t+n)-D^4=
       (D^2*I*t^2+D^2*(D*J-2*I*Y)*t+D^2*(I*Y^2-J*Y*D+W*D^2))*t^2 := by
    have k := e ((t-Y)/D)
    rw [show D*((t-Y)/D)+Y=t by field_simp;ring,
      show C*((t-Y)/D)+U=(C*t+V)/D by rw [x];field_simp;ring] at k
    field_simp at k
    unfold n m
    linear_combination k
  exact ⟨(extract a).1,by rw [mul_assoc m];exact (extract a).2⟩

#print axioms extract
#print axioms extract_shift
end
end SigmaHazel

/-! In each integral row both coordinates admit Taylor formulas at an integer sample with integral coefficients. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma line (m : Models F P) (p : P.natDegree=1) (a : P.eval (t:ℚ)=q) (w : ℚ) :
    P.eval (t+w)=(F.leadingCoeff:ℚ)*w+q := by
  rw [SigmaSmallSteps.affine_value m p] at a ⊢
  linarith

lemma quad (m : Models G Q) (p : Q.natDegree=2) (a : Q.eval (t:ℚ)=A) :
    ∃ s : ℤ,∀ w : ℚ,Q.eval (t+w)=(G.leadingCoeff:ℚ)*w^2+s*w+A := by
  have g : Q.coeff 2=(G.leadingCoeff:ℚ) := by rw [←p,coeff_natDegree,m.lc]
  have b : Q.coeff 1=(G.coeff 1:ℚ) := by rw [←m,coeff_map];rfl
  refine ⟨2*G.leadingCoeff*t+G.coeff 1,?_⟩
  intro w
  rw [SigmaTurning.translate p,a,g,b,SigmaTurning.quadEval]
  push_cast
  rfl

lemma leading (m : Models F P) (p : 0< P.natDegree) : F.leadingCoeff≠0 := by
  refine leadingCoeff_ne_zero.mpr ?_
  intro z
  rw [←m.degree,z,natDegree_zero] at p
  omega

#print axioms line
#print axioms quad
#print axioms leading
end
end SigmaHazel

/-! Every quartic step gives the integral contact equations when the next sample is coprime to its slope. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma contact (p : Quartic f) (q' : Quartic g)
    (m : IntegralRow f L F G) (n : IntegralRow g L H J)
    (e : start g=finish f) (a : Record f t q A) (b : Record g t r B)
    (z : r≠0) (j : Int.gcd H.leadingCoeff (r:ℤ)=1) :
    ∃ s z u v : ℤ,Contact F.leadingCoeff H.leadingCoeff G.leadingCoeff s
      (q:ℤ) (r:ℤ) (A:ℤ) z u v := by
  obtain ⟨s,k⟩ := quad m.cofactor p.two a.2
  obtain ⟨s',k'⟩ := quad n.cofactor q'.two b.2
  have f₀ := leading m.base (by rw [p.linear];decide)
  have g₀ := leading n.base (by rw [q'.linear];decide)
  have h₀ := leading m.cofactor (by rw [p.two];decide)
  have x (w : ℚ) := congrArg (Polynomial.eval (t+w:ℚ)) e.symm
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
    line m.base p.linear a.1,line n.base q'.linear b.1,k,k'] at x
  have u := extract_shift (by exact_mod_cast g₀ : (H.leadingCoeff:ℚ)≠0) x rfl
  refine ⟨s,_,_,_,f₀,g₀,h₀,by exact_mod_cast z,j,rfl,rfl,rfl,?_,?_⟩
  · exact_mod_cast u.1
  exact_mod_cast u.2

theorem slopes (p : Quartic f) (q' : Quartic g)
    (m : IntegralRow f L F G) (n : IntegralRow g L H J)
    (e : start g=finish f) (a : Record f t q A) (b : Record g t r B)
    (z : r≠0) (j : Int.gcd H.leadingCoeff (r:ℤ)=1) :
    (F.leadingCoeff*H.leadingCoeff)^3 ∣ L^2 := by
  obtain ⟨_,_,_,_,w⟩ := contact p q' m n e a b z j
  rw [←m.product]
  exact w.pair

#print axioms contact
#print axioms slopes
end
end SigmaHazel

/-! Uniform archimedean bounds on the value and derivative at contact, in the original integral scale. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
variable (w : Contact c d h s x y a z u v)
include w

lemma Contact.pos : 0< u := by
  nlinarith [w.identity,sq_pos_of_ne_zero w.right,sq_nonneg (2*z+d)]

lemma Contact.bounds : 0< v ∧ v≤2*d^2 ∧ |z|≤2*d^2 := by
  have p := w.pos
  have r := w.right
  have k := pow_pos (sq_pos_of_ne_zero r) 2
  rw [←pow_mul,←w.product] at k
  have l := pos_of_mul_pos_right k p.le
  refine ⟨l,?_,?_⟩
  · apply le_of_mul_le_mul_left _ p
    have g : d^2≤2*u := by nlinarith only [w.identity,sq_nonneg (2*z+d),sq_nonneg d]
    nlinarith only [w.product,mul_le_mul_of_nonneg_right g (sq_nonneg d)]
  have g : u ≤ d^4 := by nlinarith only [p,w.product,show 1≤ v from l]
  have j : z^2≤2*u := by nlinarith only [w.norm,sq_nonneg (z+d),sq_nonneg d]
  nlinarith only [j,g,sq_abs z,sq_nonneg d,sq_nonneg (d^2),abs_nonneg z]

lemma Contact.derivative : |d*s-2*h*y| ≤ 4*|c| *|d| := by
  have t : |d| *|2*z+d|≤2*u := by
    rw [←abs_mul,abs_le]
    constructor <;> nlinarith only [w.identity,sq_nonneg (2*z+d+d),
      sq_nonneg (2*z+d-d),sq_nonneg d]
  have j : |v| *|2*z+d|≤4*|d| *u := by
    rw [abs_of_pos w.bounds.1]
    calc
      _ ≤ (2*d^2)*|2*z+d| := mul_le_mul_of_nonneg_right w.bounds.2.1 (abs_nonneg _)
      _ = 2*|d| *(|d| *|2*z+d|) := by rw [←sq_abs d];ring
      _ ≤ 2*|d| *(2*u) := mul_le_mul_of_nonneg_left t (by positivity)
      _ = _ := by ring
  apply le_of_mul_le_mul_right _ w.pos
  conv_lhs => rhs;rw [←abs_of_pos w.pos]
  rw [←abs_mul,eq_neg_of_add_eq_zero_left w.slope,abs_neg,abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left j (abs_nonneg c)]

#print axioms Contact.pos
#print axioms Contact.bounds
#print axioms Contact.derivative
end
end SigmaHazel

/-! If the first base slope does not exceed the cofactor leading coefficient then the next sample lies in a short range in units of its slope. -/

namespace SigmaHazel
noncomputable section
variable {p i j k e f g : ℕ} {a b c d h s x y z u v : ℤ}
variable (w : Contact c d h s x y a z u v)
include w

lemma Contact.modified (m : 4*|d|≤ x) (n : 0≤ y) : |d| *x≤2*|c| *y := by
  have t : |d| *x≤2*d^2+|c| *y := by
    rw [←abs_of_nonneg (show 0≤ x by linarith [abs_nonneg d]),
      ←abs_mul,show d*x=z+c*y by rw [w.diff];ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg n]
    exact add_le_add_left w.bounds.2.2 _
  have e := mul_le_mul_of_nonneg_left m (abs_nonneg d)
  nlinarith only [t,e,sq_abs d]

lemma Contact.coarse (m : 0≤ a) (n : 0≤ y) :
    |h| *y^2≤(a+3)*|d|^2+4*|c| *|d| *y := by
  have k : |h*y^2|≤ |(a+1)*d^2|+(|v|+|(d*s-2*h*y)*y|) := by
    rw [show h*y^2=(a+1)*d^2-(v+(d*s-2*h*y)*y) by rw [w.cofactor];ring]
    exact (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg y),abs_mul,abs_of_nonneg (by linarith : 0≤ a+1),
    abs_of_nonneg (sq_nonneg d),abs_of_pos w.bounds.1,abs_mul,abs_of_nonneg n] at k
  rw [sq_abs]
  linarith only [k,w.bounds.2.1,mul_le_mul_of_nonneg_right w.derivative n]

lemma Contact.low {b : ℤ} (p : |c|≤|h|) (m : 4*|d|≤ x) (n : 0< y)
    (o : 0≤ a) (j : 0≤ b) (u₀ : a≤ b*x) :
    y≤(2*b+10)*|d| := by
  have r := w.modified m n.le
  have k := w.coarse o n.le
  have t : (a+3)*|d| ≤ (b+3)*(2*|c| *y) := by
    have z : 1≤ x := by have := abs_pos.mpr w.right;omega
    apply le_trans _ (mul_le_mul_of_nonneg_left r (by linarith : 0≤ b+3))
    rw [mul_left_comm,mul_comm (a+3)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg d)
  apply le_of_mul_le_mul_left _ (mul_pos (abs_pos.mpr w.left) n)
  linarith only [k,mul_le_mul_of_nonneg_right t (abs_nonneg d),
    mul_le_mul_of_nonneg_right p (sq_nonneg y)]

#print axioms Contact.modified
#print axioms Contact.coarse
#print axioms Contact.low
end
end SigmaHazel

/-! At least one of two neighboring base slopes is at most the corresponding quadratic leading coefficient. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma choice (m : (c*d)^3∣L^2) (l : L≠0) (r : h*c^2=L) (j : s*d^2=L) :
    c.natAbs≤ h.natAbs ∨ d.natAbs≤ s.natAbs := by
  have g := Int.natAbs_le_of_dvd_ne_zero m (pow_ne_zero 2 l)
  rw [Int.natAbs_pow,Int.natAbs_mul,mul_pow,Int.natAbs_pow,sq L.natAbs] at g
  have p := congrArg Int.natAbs r
  have q := congrArg Int.natAbs j
  rw [Int.natAbs_mul,Int.natAbs_pow] at p q
  by_contra! b
  have t : L.natAbs< c.natAbs^3 := by
    rw [←p,pow_succ' c.natAbs 2]
    exact Nat.mul_lt_mul_of_pos_right b.1 (pow_pos (lt_of_le_of_lt (Nat.zero_le _) b.1) 2)
  have u : L.natAbs< d.natAbs^3 := by
    rw [←q,pow_succ' d.natAbs 2]
    exact Nat.mul_lt_mul_of_pos_right b.2 (pow_pos (lt_of_le_of_lt (Nat.zero_le _) b.2) 2)
  exact (Nat.mul_lt_mul_of_lt_of_lt t u).not_ge g

lemma tiny (s : 16*L.natAbs≤ N^2) (l : L≠0) (r : h*d^2=L) :
    4*d.natAbs≤ N := by
  have m := Int.natAbs_le_of_dvd_ne_zero (show d^2∣L from r ▸ dvd_mul_left _ _) l
  rw [Int.natAbs_pow] at m
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  rw [mul_pow]
  exact (Nat.mul_le_mul_left (4^2) m).trans s

lemma prime_unit (j : 4*d.natAbs≤ N) (r₀ : r.Prime) (p : N< r) (m : d≠0) :
    Int.gcd d (r:ℤ)=1 := by
  change Nat.gcd d.natAbs (r:ℤ).natAbs=1
  rw [Int.natAbs_natCast,Nat.gcd_comm]
  apply (r₀.coprime_iff_not_dvd.mpr _).gcd_eq_one
  exact fun u => (show d.natAbs< r by omega).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr m) u)

#print axioms choice
#print axioms tiny
#print axioms prime_unit
end
end SigmaHazel

/-! An integral affine base taking positive values in a bounded number of slope units limits the number of integer inputs. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma spread (m : Models F P) (p : P.natDegree=1)
    (e : ∀ t∈T,∃ q : ℕ,P.eval (t:ℚ)=q ∧ q≤ B*F.leadingCoeff.natAbs) :
    T.card ≤ B+1 := by
  rcases T.eq_empty_or_nonempty with k|k
  · simp [k]
  let x := T.min' k
  have h : x∈T := min'_mem T k
  obtain ⟨q,u,n⟩ := e x h
  have t : T⊆Icc x (x+B) := by
    intro i j
    have a : x≤ i := min'_le T i j
    refine mem_Icc.mpr ⟨a,?_⟩
    obtain ⟨r,v,g⟩ := e i j
    have z := line m p u ((i:ℚ)-x)
    rw [add_sub_cancel,v] at z
    have r₀ : (r:ℤ)-q=F.leadingCoeff*((i:ℤ)-x) := by
      apply Int.cast_injective (α:=ℚ)
      push_cast
      linarith
    have s : |(r:ℤ)-q|≤ (B:ℤ)*|F.leadingCoeff| := by
      rw [←Int.natCast_natAbs F.leadingCoeff,abs_le]
      have l : (q:ℤ)≤(B:ℤ)*((F.leadingCoeff.natAbs:ℕ):ℤ) := by exact_mod_cast n
      have o : (r:ℤ)≤(B:ℤ)*((F.leadingCoeff.natAbs:ℕ):ℤ) := by exact_mod_cast g
      omega
    rw [r₀,abs_mul,mul_comm (B:ℤ)] at s
    have := le_of_mul_le_mul_left s (abs_pos.mpr (leading m (by rw [p];decide)))
    have top := (abs_le.mp this).2
    omega
  exact (card_le_card t).trans (by rw [Nat.card_Icc];omega)

def Fit (N B : ℕ) (f : Frame) (T : Finset ℕ) :=
  ∀ t∈T,∃ q a : ℕ,Row N q a ∧ Record f t q a ∧ a≤ B*q

#print axioms spread
#print axioms Fit
end
end SigmaHazel

/-! Quantitative consequence at any edge where the first base slope is small. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma Contact.short (w : Contact c d h s (q:ℤ) (r:ℤ) (A:ℤ) z u v)
    (t : c.natAbs≤ h.natAbs) (l : 4*d.natAbs≤ q) (m : r≠0) (k : A≤ B*q) :
    r≤(2*B+10)*d.natAbs := by
  have a : |c|≤|h| := by
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs]
    exact_mod_cast t
  have j : 4*|d|≤ (q:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast l
  have o := w.low (b:=(B:ℤ)) a j (by exact_mod_cast Nat.pos_of_ne_zero m)
    (by positivity) (by positivity) (by exact_mod_cast k)
  rw [←Int.natCast_natAbs] at o
  exact_mod_cast o

theorem one (l : L≠0) (s : 16*L.natAbs≤ N^2)
    (p : Quartic f) (q' : Quartic g)
    (m : IntegralRow f L F G) (n : IntegralRow g L H J) (e : start g=finish f)
    (u : Fit N B f T) (v : Fit N B g T) (t : F.leadingCoeff.natAbs≤ G.leadingCoeff.natAbs) :
    T.card≤2*B+11 := by
  have d := tiny s l n.product
  have nz := leading n.base (by rw [q'.linear];decide)
  apply spread (B:=2*B+10) n.base q'.linear
  intro r j
  obtain ⟨_,_,a,k,x⟩ := u r j
  obtain ⟨_,_,b,w,_⟩ := v r j
  obtain ⟨_,_,_,_,g⟩ := contact p q' m n e k w b.primeQ.ne_zero
    (prime_unit d b.primeQ b.lowQ nz)
  exact ⟨_,w.1,g.short t (d.trans a.lowQ.le) b.primeQ.ne_zero x⟩

#print axioms Contact.short
#print axioms one
end
end SigmaHazel

/-! Three adjacent integral quartic rows admit at most twice the ratio bound plus eleven samples. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma quartic (m : Family 4 K Z) (r : i≤ K) : Quartic (Z i) := by
  have a := m.active i r
  have b := m.degree_eq i r
  unfold total at b
  constructor <;> omega

theorem three (l : L≠0) (s : 16*L.natAbs≤ N^2)
    (w : Family 4 K Z) (p : IntegralPath K Z L) (e : 2≤ K)
    (r : ∀ i≤2,Fit N B (Z i) T) : T.card≤2*B+11 := by
  rcases T.eq_empty_or_nonempty with v|⟨t,v⟩
  · rw [v,card_empty];omega
  obtain ⟨F,G,m⟩ := p 0 (by omega)
  obtain ⟨H,J,n⟩ := p 1 (by omega)
  have x := quartic w (show 0≤ K by omega)
  have y := quartic w (show 1≤ K by omega)
  obtain ⟨_,_,_,a,_⟩ := r 0 (by decide) _ v
  obtain ⟨_,_,b,c,_⟩ := r 1 (by decide) _ v
  have u := slopes x y m n (w.step 0 (by omega)) a c b.primeQ.ne_zero
    (prime_unit (tiny s l n.product) b.primeQ b.lowQ (leading n.base (by rw [y.linear];decide)))
  rcases choice u l m.product n.product with j|j
  · exact one l s x y m n (w.step 0 (by omega)) (r 0 (by decide)) (r 1 (by decide)) j
  obtain ⟨_,_,o⟩ := p 2 e
  exact one l s y (quartic w e) n o (w.step 1 e) (r 1 (by decide)) (r 2 (by decide)) j

#print axioms quartic
#print axioms three
end
end SigmaHazel

/-! Retaining a progression with a small loss still leaves more samples than the integral bound permits. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma retained (k₀ : 6≤ k) (n : 1≤ N)
    (w : N^(2*k-1)< m^(2*k)) (e : m^(4*k)≤ N*t^(4*k)) :
    N^(4*k-3)< t^(4*k) ∧ N^7< t^8 := by
  have o : N^(4*k-3)< t^(4*k) := by
    have j := (Nat.pow_lt_pow_left w (by decide : (2:ℕ)≠0))
    rw [←pow_mul,←pow_mul,show (2*k-1)*2=4*k-3+1 by omega,
      show 2*k*2=4*k by omega,pow_succ'] at j
    exact lt_of_mul_lt_mul_left (j.trans_le e) (Nat.zero_le N)
  refine ⟨o,?_⟩
  by_contra! b
  have l := Nat.pow_le_pow_left b k
  have r := Nat.pow_lt_pow_left o (by decide : (2:ℕ)≠0)
  rw [←pow_mul,←pow_mul] at l r
  have p : 7*k≤ (4*k-3)*2 := by omega
  rw [show 4*k*2=8*k by omega] at r
  exact r.not_ge (l.trans (Nat.pow_le_pow_right n p))

lemma surplus (k₀ : 6≤ k) (n : 13^(4*k)≤ N) (j : 0< B) (s : B^k≤ N^(k-1))
    (w : N^(4*k-3)< t^(4*k)) : 2*B+11< t := by
  by_contra! b
  apply w.not_ge
  calc
    _ ≤ (13*B)^(4*k) := Nat.pow_le_pow_left (by omega) _
    _ = 13^(4*k)*(B^k)^4 := by rw [mul_pow,←pow_mul,mul_comm k 4]
    _ ≤ N*(N^(k-1))^4 := Nat.mul_le_mul n (Nat.pow_le_pow_left s _)
    _ = _ := by rw [←pow_mul,←pow_succ',show (k-1)*4+1=4*k-3 by omega]

lemma room (n : 0< N) (e : 256*k^2≤ N) (w : N^7< t^8)
    (b : m*t^4≤ k*N^5) : 16*m≤ N^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (pow_pos n 7)
  calc
    _ ≤ (16*m)^2*t^8 := Nat.mul_le_mul_left _ w.le
    _ = 256*(m*t^4)^2 := by ring
    _ ≤ 256*(k*N^5)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = 256*k^2*N^10 := by ring
    _ ≤ N*N^10 := Nat.mul_le_mul_right _ e
    _ = _ := by ring

#print axioms retained
#print axioms surplus
#print axioms room
end
end SigmaHazel

/-! Keep the parameter set as well as the changed polynomial rows throughout simultaneous integralization. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

lemma Fit.adjusted {b c : ℕ} (w : Fit N B f S) (u : ∀ t∈T,b+c*t∈S) :
    Fit N B (adjust b c f) T := by
  intro t e
  obtain ⟨q,a,r,⟨g,h⟩,l⟩ := w _ (u t e)
  refine ⟨q,a,r,?_,l⟩
  simp only [Record,adjust,SigmaIntegralPaths.within_eval,g,h,and_self]

lemma shifted {b c : ℕ} (w : Family 4 K Z) (p : 0< c) :
    Family 4 K (fun i => adjust b c (Z i)) :=
  ⟨w.toPath.change b p,fun i t => (SigmaSmallSteps.total_adjust _ b p).trans (w.degree_eq i t)⟩

lemma transfer {b c : ℕ} (w : Family 4 K Z) (e : 2≤ K)
    (a : Realized N K Z S) (r : ∀ i≤2,Fit N B (Z i) S)
    (h : SigmaIntegralPaths.Kept (start (Z 0)) S T b c)
    (p : 16≤ T.card) (n : 0< N) (l : 256*SigmaLattice.cost 4^2≤ N)
    (u : N^7< T.card^8) : T.card≤2*B+11 := by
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
  exact three z (room n l u o) (shifted w h.pos)
    (SigmaIntegralPaths.integral_path w a (by omega) h m.lc) e
    (fun i v => (r i v).adjusted h.from_set)

#print axioms Fit.adjusted
#print axioms shifted
#print axioms transfer
end
end SigmaHazel

/-! A power saving for all rational quartic paths with a ratio bound on the first three samples. -/

namespace SigmaHazel
noncomputable section
open Polynomial Finset Filter
open scoped Classical
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)
open SigmaQuartic (Quartic)
variable {f g : Frame} {P Q : ℚ[X]} {F G H J : ℤ[X]}
variable {L c d s h x y a b z u v : ℤ}
variable {N t r q A B K D k i j m n : ℕ} {Z : ℕ → Frame} {S T : Finset ℕ}

open SigmaIntegralPaths (initial keep)
open SigmaLattice (IntegralAt)

theorem sparse (k : ℕ) (h : 6≤ k) :
    ∀ᶠ N : ℕ in atTop,∀ B : ℕ,0< B → B^k≤ N^(k-1) →
    ∀ K : ℕ,2≤ K → ∀ Z,Family 4 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      (∀ i≤2,Fit N B (Z i) S) → S.card^(2*k)≤ N^(2*k-1) := by
  filter_upwards [keep 4 (4*k) (by decide) (by omega),eventually_ge_atTop (13^(4*k)),
    eventually_ge_atTop (256*SigmaLattice.cost 4^2),eventually_ge_atTop (16^8),
    eventually_ge_atTop (4^(2*k)),eventually_ge_atTop 1] with N d p l f j n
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
  obtain ⟨t₀,t₁⟩ := retained h n high o
  have j₀ : 16≤ T.card := (Nat.pow_le_pow_iff_left (by decide : (8:ℕ)≠0)).mp
    (f.trans ((Nat.le_self_pow (by decide) _).trans t₁.le))
  exact (surplus h p b u t₀).not_ge (transfer w e a r g j₀ n l t₁)

#print axioms sparse
end
end SigmaHazel
