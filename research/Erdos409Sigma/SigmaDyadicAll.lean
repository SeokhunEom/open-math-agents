import SigmaTurningAll

/-! An exact quadratic transfer fixes the value and first derivative at the zero of the next affine base. Eliminate both in favor of the observed cofactor. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

def Transfer (P Q : ℚ[X]) (q r a : ℤ) (m : ℚ) :=
  P.natDegree=2 ∧ Q.natDegree=2 ∧ P.eval (q:ℚ)=(a:ℚ) ∧ m≠0 ∧
  ∀ t : ℚ,nextVal P t=state Q (m*(t-q)+r)

lemma contact (e : Transfer P Q q r a m) (g : m*((q:ℚ)-w)=(r:ℚ)) :
    P.coeff 2=Q.coeff 2*m^4 ∧
    P.coeff 2*((q:ℚ)-w)^2*(w^2+w+1)^2 =
      ((a:ℚ)+1)*(w^2+w+1)^2-(w^2+w+1)+(2*w+1)*((q:ℚ)-w) := by
  obtain ⟨p,j,o,_,h⟩ := e
  have y (x : ℚ) : nextVal P (w+x)=state Q (m*x) := by
    rw [h,show m*(w+x-q)+r=m*x by linarith]
  have k (x : ℚ) : (w+x)^2+(w+x)+1=x^2+2*(w+1/2)*x+(w^2+w+1) := by ring
  unfold nextVal state at y
  simp only [SigmaTurning.translate p,SigmaTurning.expansion j,k] at y
  obtain ⟨c,b,_⟩ := SigmaTurning.compare (by ring) y
  refine ⟨b,?_⟩
  have d := SigmaTurning.translate p w ((q:ℚ)-w)
  rw [add_sub_cancel,o] at d
  unfold quadEval at d
  linear_combination -((w^2+w+1)^2)*d - ((q:ℚ)-w)*c.derive - (w^2+w+1)*c.value

#print axioms contact
end
end SigmaDyadic

/-! Write the slope as u/v and clear denominators. The two leading coefficients have the same integral numerator up to squares of u and v. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

def shift (q r u v : ℤ) := u*q-v*r
def norm (z u : ℤ) := z^2+z*u+u^2
def num (z r a u v : ℤ) :=
  (a+1)*(norm z u)^2-u^2*(norm z u-(2*z+u)*v*r)

def Ratio (m : ℚ) (u v : ℤ) :=
  u≠0 ∧ v≠0 ∧ (Odd u ∨ Odd v) ∧ m*v=u

structure Cleared (L M : ℚ) (z r a u v : ℤ) : Prop where
  before : L*(v*(r:ℚ)*norm z u)^2=num z r a u v*(u:ℚ)^2
  after : M*(u*(r:ℚ)*norm z u)^2=num z r a u v*(v:ℚ)^2

lemma Transfer.clear (e : Transfer P Q q r a m) (h : Ratio m u v)
    (x : shift q r u v=z) : Cleared (P.coeff 2) (Q.coeff 2) z r a u v := by
  obtain ⟨p,j,_,l⟩ := h
  have o : (u:ℚ)≠0 := by exact_mod_cast p
  have g : (v:ℚ)≠0 := by exact_mod_cast j
  have d : (q:ℚ)-z/u=v*r/u := by
    unfold shift at x
    field_simp
    rw [←x]
    push_cast
    ring
  obtain ⟨i,c⟩ := contact (w:=(z:ℚ)/u) e (by rw [d];field_simp;linear_combination (r:ℚ)*l)
  have b : ((z:ℚ)/u)^2+z/u+1=(norm z u:ℚ)/u^2 := by
    unfold norm
    push_cast
    field_simp
  rw [d,b,show 2*((z:ℚ)/u)+1=(2*z+u)/u by field_simp] at c
  have t : P.coeff 2*(v*(r:ℚ)*norm z u)^2=num z r a u v*(u:ℚ)^2 := by
    unfold num
    push_cast
    field_simp at c
    linear_combination c
  refine ⟨t,?_⟩
  rw [i,show m=(u:ℚ)/v from (eq_div_iff g).mpr l] at t
  field_simp at t
  linear_combination t

#print axioms Transfer.clear
end
end SigmaDyadic

/-! The reduced numerator and denominator are never both even. All base samples and the homogeneous norm at the next zero are odd. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

lemma ratio (h : m≠0) : Ratio m m.num (m.den:ℤ) := by
  have a := m.num_div_den
  have b : (m.den:ℚ)≠0 := by exact_mod_cast m.den_ne_zero
  refine ⟨?_,by exact_mod_cast m.den_ne_zero,?_,?_⟩
  · intro k
    rw [k,Int.cast_zero,zero_div] at a
    exact h a.symm
  · rw [Int.odd_iff,Int.odd_iff]
    by_contra! k
    have d : 2∣m.num.natAbs := (Int.natCast_dvd).mp (by omega)
    have f : 2∣m.den := by omega
    have := Nat.dvd_gcd d f
    rw [m.reduced] at this
    omega
  push_cast
  exact ((div_eq_iff b).mp a).symm

lemma norm_odd (h : Odd u ∨ Odd v) (e : Odd q) (t : Odd r) :
    Odd (norm (shift q r u v) u) := by
  rw [Int.odd_iff] at e t ⊢
  simp only [Int.odd_iff] at h
  have a : u%2=0 ∨ u%2=1 := by omega
  have b : v%2=0 ∨ v%2=1 := by omega
  unfold norm shift
  rcases a with a|a <;> rcases b with b|b
  · omega
  all_goals simp [sq,Int.add_emod,Int.sub_emod,Int.mul_emod,a,b,e,t]

lemma odd_four (w : Odd x) : x^2%4=1 := by
  obtain ⟨j,k⟩ := w
  rw [k,show (2*j+1)^2=4*(j^2+j)+1 by ring]
  omega

lemma even_four (w : ¬Odd x) : x^2%4=0 := by
  rw [Int.odd_iff] at w
  obtain ⟨j,k⟩ := (show 2∣x by omega)
  rw [k,show (2*j)^2=4*j^2 by ring]
  omega

#print axioms ratio
#print axioms norm_odd
#print axioms odd_four
#print axioms even_four
end
end SigmaDyadic

/-! Modulo four, an even slope numerator contributes exactly one power of two. An even denominator forces the contact numerator to be odd. For an odd unit slope the residue only depends on the input base. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

lemma first (b : a%4=1) (k : Odd (norm z u)) : ((a+1)*(norm z u)^2)%4=2 := by
  rw [Int.mul_emod,odd_four k,mul_one]
  omega

lemma num_up (b : a%4=1) (k : Odd (norm z u)) (t : ¬Odd u) : num z r a u v%4=2 := by
  unfold num
  rw [Int.sub_emod,first b k,Int.mul_emod (u^2),even_four t]
  norm_num

lemma num_down (b : a%4=1) (k : Odd (norm z u)) (e : Odd u) (t : ¬Odd v) :
    Odd (num z r a u v) := by
  have h := first b k
  have w := odd_four e
  rw [Int.odd_iff] at t k ⊢
  unfold num
  have j : v%2=0 := by omega
  have d : u^2%2=1 := by omega
  have x : (a+1)*(norm z u)^2%2=0 := by omega
  rw [Int.sub_emod,x,Int.mul_emod (u^2),d,Int.sub_emod (norm z u),k,
    Int.mul_emod ((2*z+u)*v),Int.mul_emod (2*z+u),j]
  norm_num

lemma num_unit (b : a%4=1) (e : Odd q) (t : Odd r) (h : Odd u) (j : Odd v) :
    num (shift q r u v) r a u v%4=(3-q)%4 := by
  let z := shift q r u v
  have d : z%2=0 := by
    simp only [Int.odd_iff] at e t h j
    simp [z,shift,Int.sub_emod,Int.mul_emod,e,t,h,j]
  have i : z^2%4=0 := even_four (by rw [Int.odd_iff,d];decide)
  have k : Odd (norm z u) := norm_odd (.inl h) e t
  have x := odd_four h
  have g : (norm z u-(2*z+u)*v*r)%4=(q-1)%4 := by
    have w : (2*z+u)%4=u%4 := by omega
    have m : (2*z+u)*v*r%4=u*(v*r)%4 := by
      rw [mul_assoc,Int.mul_emod,w,←Int.mul_emod]
    have y : z*u%4=(q-u*(v*r))%4 := by
      rw [show z*u=u^2*q-u*(v*r) by unfold z shift;ring,Int.sub_emod,
        Int.mul_emod (u^2),x,one_mul]
      omega
    have v' : Odd (u*(v*r)) := h.mul (j.mul t)
    rw [Int.odd_iff] at v'
    unfold norm
    omega
  change num z r a u v%4=_
  unfold num
  rw [Int.sub_emod,first b k,Int.mul_emod (u^2),x,g,one_mul]
  omega

#print axioms first
#print axioms num_up
#print axioms num_down
#print axioms num_unit
end
end SigmaDyadic

/-! The valuation of twice an odd integer times a square is odd. This excludes simultaneous numerator and denominator jumps at the common chart. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

lemma zero_order (h : Odd x) : padicValInt 2 x=0 := by
  rw [Int.odd_iff] at h
  exact padicValInt.eq_zero_of_not_dvd (by omega)

lemma odd_ne (w : Odd x) : x≠0 := by rw [Int.odd_iff] at w;omega

lemma no_balance (h : x%4=2) (k : Odd z) (e : u≠0) (j : v≠0)
    (w : x*u^2=z*v^2) : False := by
  obtain ⟨b,y⟩ := (show 2∣x by omega)
  have d : Odd b := by rw [Int.odd_iff];omega
  have p : b≠0 := odd_ne d
  have a : (2:ℤ)≠0 := by decide
  rw [y] at w
  have l := congrArg (padicValInt 2) w
  rw [padicValInt.mul (mul_ne_zero a p) (pow_ne_zero 2 e),
    padicValInt.mul (odd_ne k) (pow_ne_zero 2 j),padicValInt.mul a p,sq,sq,
    padicValInt.mul e e,padicValInt.mul j j,zero_order d,zero_order k] at l
  have f : padicValInt 2 (2:ℤ)=1 := padicValInt.self (by decide : 1<2)
  omega

lemma sq_odd (h : x%4=2) (e : Odd u) : (x*u^2)%4=2 := by
  rw [Int.mul_emod,odd_four e,h];decide

lemma sq_even (x : ℤ) (e : ¬Odd u) : (x*u^2)%4=0 := by
  rw [Int.mul_emod,even_four e,mul_zero];decide

lemma mod_unit (e : Odd u) (j : Odd v) (w : x*u^2=z*v^2) : x%4=z%4 := by
  have h := congrArg (fun k : ℤ => k%4) w
  simpa only [Int.mul_emod x,Int.mul_emod z,odd_four e,odd_four j,mul_one,Int.emod_emod] using h

#print axioms zero_order
#print axioms odd_ne
#print axioms no_balance
#print axioms sq_odd
#print axioms sq_even
#print axioms mod_unit
end
end SigmaDyadic

/-! For neighboring transfers, eliminating their common leading coefficient excludes an even numerator on the left and an even denominator on the right. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

variable {x' z' u' v' : ℤ}

structure Profile (q x z u v : ℤ) : Prop where
  num_ne : u≠0
  den_ne : v≠0
  some_odd : Odd u ∨ Odd v
  unit : Odd z
  up : ¬Odd u → x%4=2
  down : ¬Odd v → Odd x
  flat : Odd u → Odd v → x%4=(3-q)%4

lemma not_odd_prod (h : ¬Odd u) (v z : ℤ) : ¬Odd (u*v*z) := by
  rw [←Int.not_even_iff_odd] at h ⊢
  exact not_not.mpr ((not_not.mp h).mul_right v |>.mul_right z)

lemma joint (h : Profile q x z u v) (k : Profile r x' z' u' v')
    (w : x*(v*v'*z')^2=x'*(u*u'*z)^2) :
    Odd u ∧ Odd v' ∧ (Odd v → Odd u' → q%4=r%4) := by
  have g : Odd u := by
    by_contra c
    have j := h.some_odd.resolve_left c
    by_cases y : Odd v'
    · have m := sq_odd (h.up c) ((j.mul y).mul k.unit)
      rw [w,sq_even x' (not_odd_prod c _ _)] at m
      omega
    exact no_balance (h.up c) (k.down y)
      (mul_ne_zero (mul_ne_zero h.den_ne k.den_ne) (odd_ne k.unit))
      (mul_ne_zero (mul_ne_zero h.num_ne k.num_ne) (odd_ne h.unit)) w
  have a : Odd v' := by
    by_contra c
    have j := k.some_odd.resolve_right c
    have m : Odd (x'*(u*u'*z)^2) := (k.down c).mul ((g.mul j).mul h.unit).pow
    rw [←w,Int.odd_iff] at m
    have y : ¬Odd (v*v'*z') := by rw [mul_comm v];exact not_odd_prod c _ _
    have t := sq_even x y
    omega
  refine ⟨g,a,?_⟩
  intro i j
  have m := mod_unit ((i.mul a).mul k.unit) ((g.mul j).mul h.unit) w
  rw [h.flat g i,k.flat j a] at m
  omega

#print axioms not_odd_prod
#print axioms joint
end
end SigmaDyadic

/-! Use the actual rational slope in lowest terms. No heights, lower bounds on the primes, or assumptions on residue classes modulo three enter this step. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

structure Edge (P Q : ℚ[X]) (q r a : ℤ) (m : ℚ) : Prop where
  map : Transfer P Q q r a m
  left : Odd q
  right : Odd r
  residue : a%4=1

lemma Edge.profile (h : Edge P Q q r a m) (g : Ratio m u v) :
    ∃ x z : ℤ,Profile q x z u v ∧
      P.coeff 2*((v:ℚ)*z)^2=(x:ℚ)*u^2 ∧ Q.coeff 2*((u:ℚ)*z)^2=(x:ℚ)*v^2 := by
  have o := norm_odd g.2.2.1 h.left h.right
  have w := h.map.clear g rfl
  refine ⟨num (shift q r u v) r a u v,r*norm (shift q r u v) u,
    ⟨g.1,g.2.1,g.2.2.1,h.right.mul o,num_up h.residue o,?_,
      num_unit h.residue h.left h.right⟩,?_,?_⟩
  · exact fun k => num_down h.residue o (g.2.2.1.resolve_right k) k
  · simpa only [Int.cast_mul,mul_assoc] using w.before
  simpa only [Int.cast_mul,mul_assoc] using w.after

variable {P' : ℚ[X]} {m' : ℚ} {u' v' : ℤ}

lemma compatible (h : Edge P Q q r a m) (k : Edge Q P' r l b m')
    (g : Ratio m u v) (e : Ratio m' u' v') :
    Odd u ∧ Odd v' ∧ (Odd v → Odd u' → q%4=r%4) := by
  obtain ⟨x,z,o,_,w⟩ := h.profile g
  obtain ⟨x',z',p,j,_⟩ := k.profile e
  apply joint o p
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination ((u:ℚ)*z)^2*j-((v':ℚ)*z')^2*w

theorem adjacent (h : Edge P Q q r a m) (k : Edge Q P' r l b m') :
    Odd m.num ∧ Odd (m'.den:ℤ) ∧ (Odd (m.den:ℤ) → Odd m'.num → q%4=r%4) :=
  compatible h k (ratio h.map.2.2.2.1) (ratio k.map.2.2.2.1)

#print axioms Edge.profile
#print axioms compatible
#print axioms adjacent
end
end SigmaDyadic

/-! Along a chain every interior slope is a dyadic unit. Consecutive interior slopes force equality modulo four for the two input bases. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

variable {F : ℕ → ℚ[X]} {X₀ Y₀ : ℕ → ℤ} {G : ℕ → ℚ}

def Chain (K : ℕ) (F : ℕ → ℚ[X]) (X₀ Y₀ : ℕ → ℤ) (G : ℕ → ℚ) :=
  ∀ i< K,Edge (F i) (F (i+1)) (X₀ i) (X₀ (i+1)) (Y₀ i) (G i)

lemma Chain.unit (h : Chain K F X₀ Y₀ G) (a : 0< i) (b : i+1< K) :
    Odd (G i).num ∧ Odd ((G i).den:ℤ) := by
  cases i with
  | zero => omega
  | succ i =>
    exact ⟨(adjacent (h (i+1) (by omega)) (h (i+2) b)).1,
      (adjacent (h i (by omega)) (h (i+1) (by omega))).2.1⟩

lemma Chain.step (h : Chain K F X₀ Y₀ G) (a : 0< i) (b : i+2< K) :
    X₀ i%4=X₀ (i+1)%4 :=
  (adjacent (h i (by omega)) (h (i+1) (by omega))).2.2
    (h.unit a (by omega)).2 (h.unit (Nat.succ_pos i) b).1

theorem Chain.constant (h : Chain K F X₀ Y₀ G) (a : 0< i) (u : i≤ j) (b : j+1< K) :
    X₀ i%4=X₀ j%4 := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le u with l|l
    · exact (ih (by omega) (by omega)).trans (h.step (by omega) b)
    rw [l]

#print axioms Chain.unit
#print axioms Chain.step
#print axioms Chain.constant
end
end SigmaDyadic

/-! Transfer the dyadic obstruction to the normalized walks of prime rows. In degree four the parameter of every chart is the actual base. -/

namespace SigmaDyadic
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaTurning (Frame total start finish Run Record Row Scale Contact nextVal state quadEval)

variable {M N B n d k h i j p t K : ℕ}
variable {L U W w s m y A H R D : ℚ} {P Q : ℚ[X]}
variable {q r a b x z u v l c i₀ i₁ : ℤ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {Q₀ A₀ : ℕ → ℕ}

open SigmaTurning (Walk Model Link)
variable {T : ℕ → ℕ}

lemma one_edge (n : 2≤ N) (d : Model f) (u : Model g) (y : total f=4)
    (w : Link f g i j) (r : Record f i k p) (s : Record g j h t)
    (a : Row N k p) (l : h.Prime) (low : N< h) (c : p%4=1) :
    ∃ m : ℚ,Edge f.2 g.2 (k:ℤ) (h:ℤ) (p:ℤ) m := by
  obtain ⟨v,m,z,e,o,x⟩ := w.line d u
  obtain ⟨i',l'⟩ := d.four y
  obtain ⟨j',g'⟩ := u.four (v.symm.trans y)
  have p₀ := r.1
  have p₁ := s.1
  rw [i',eval_X] at p₀
  rw [j',eval_X] at p₁
  have a' := a.lowQ
  refine ⟨m,⟨l',g',by push_cast;rw [←p₀];exact r.2,e,?_⟩,
    (Int.odd_coe_nat _).mpr (a.primeQ.odd_of_ne_two (by omega)),
    (Int.odd_coe_nat _).mpr (l.odd_of_ne_two (by omega)),by omega⟩
  intro t
  push_cast
  rw [←p₀,←p₁,←o,show m*(t-i)+(m*i+z)=m*t+z by ring]
  simpa only [finish,start,i',j',eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,
    nextVal,state] using x t

lemma prime_chain (n : 2≤ N) (w : Walk Z T K) (d : total (Z 0)=4)
    (r : Run N K Q₀ A₀) (y : ∀ i≤ K,Record (Z i) (T i) (Q₀ i) (A₀ i))
    (c : ∀ i< K,A₀ i%4=1) :
    ∃ G : ℕ → ℚ,Chain K (fun i => (Z i).2) (fun i => (Q₀ i:ℤ))
      (fun i => (A₀ i:ℤ)) G := by
  have u (i) (j : i< K) : ∃ m : ℚ,Edge (Z i).2 (Z (i+1)).2 (Q₀ i:ℤ) (Q₀ (i+1):ℤ)
      (A₀ i:ℤ) m := by
    have b := r.row _ j
    exact one_edge n (w.model _ j.le) (w.model _ j) ((w.degree j.le).symm.trans d)
      (w.step i j) (y _ j.le) (y _ j) (r.row i j.le) b.primeQ b.lowQ (c _ j)
  choose! G a using u
  exact ⟨G,a⟩

theorem prime_constant (n : 2≤ N) (w : Walk Z T K) (d : total (Z 0)=4)
    (r : Run N K Q₀ A₀) (y : ∀ i≤ K,Record (Z i) (T i) (Q₀ i) (A₀ i))
    (c : ∀ i< K,A₀ i%4=1) (a : 0< i) (u : i≤ j) (b : j+1< K) :
    Q₀ i%4=Q₀ j%4 := by
  obtain ⟨G,g⟩ := prime_chain n w d r y c
  have := g.constant a u b
  omega

#print axioms one_edge
#print axioms prime_chain
#print axioms prime_constant
end
end SigmaDyadic
