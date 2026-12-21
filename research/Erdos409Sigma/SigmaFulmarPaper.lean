import SigmaGannetPaper

/-! An auxiliary quartic equation with controlled coefficients and a single degeneracy. -/

/-! Transform two successive contacts by the norm form and its inverse. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}

lemma inverse (X : ℕ → Point L t) (i : ℕ) :
    (2*left X i-right X i)*C (X (i+2)) + right X i*axis X (i+1) =
      2*radius X (i+1)*axis X i := by
  unfold left right first second axis radius spin
  ring

lemma transform (X : ℕ → Point L t) (i : ℕ) :
    left X i^2-left X i*right X i+right X i^2 =
      radius X (i+1)*(axis X i^2-axis X i*C (X i)+C (X i)^2) := by
  unfold left right first second axis radius spin
  ring

lemma quadr (rc : R^2 ≤ 4*B) (cc : c^2 ≤ 4*B) :
    R^2-R*c+c^2 ≤ 12*B := by nlinarith only [rc,cc,sq_nonneg (R+c)]

lemma control (f : x^2-x*y+y^2=U*(R^2-R*c+c^2)) (u : U≤ B) (p : 0 < U)
    (rc : R^2 ≤ 4*B) (cc : c^2 ≤ 4*B) :
    |x| ≤ 5*B ∧ |y| ≤ 5*B := by
  have a := (mul_le_mul_of_nonneg_left (quadr rc cc) p.le).trans
    (mul_le_mul_of_nonneg_right u (by linarith : 0 ≤ 12*B))
  have k : x^2+y^2 ≤ 24*B^2 := by nlinarith only [f,a,sq_nonneg (x-y)]
  constructor
  · nlinarith only [k,sq_abs x,sq_nonneg y,p,u,abs_nonneg x]
  · nlinarith only [k,sq_abs y,sq_nonneg x,p,u,abs_nonneg y]

#print axioms inverse
#print axioms transform
#print axioms quadr
#print axioms control
end
end SigmaFulmar

/-! The integral numerators supplied by the divisibility calculation are polynomially bounded by the common multiplier. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}

lemma sizes (g : Path X (n+1)) (l : 1 ≤ i) (a : i ≤ n) (b : 1 ≤ j) (d : j ≤ n) :
    radius X i ≤ multiplier X n*radius X j :=
  Int.le_of_dvd (mul_pos (mult_pos X n) (positive X j)) (norm_dvd g b d l a)

lemma form_bounds (g : Path X (n+1)) (l : 2 ≤ i) (a : i < n) (b : 1 ≤ j) (d : j ≤ n) :
    |left X i| ≤ 5*(multiplier X n*radius X j) ∧
    |right X i| ≤ 5*(multiplier X n*radius X j) := by
  refine control (transform X i) (sizes g (by omega) (by omega) b d) (positive _ _) ?_ ?_
  · have h := sizes g (i:=i) (by omega) (by omega) b d
    nlinarith only [h,form X i,sq_nonneg (C (X (i+1)))]
  · obtain _|i := i
    · omega
    have h := sizes g (i:=i) (by omega) (by omega) b d
    nlinarith only [h,form X i,sq_nonneg (axis X i),sq_nonneg (C (X (i+1)))]

lemma reduce (u : 0 < U) (k : 0 < M) (b : |x|≤ B*(M*U)) (a : U ∣ M*x) :
    ∃ r : ℤ,M*x=r*U ∧ |r|≤ B*M^2 := by
  obtain ⟨r,q⟩ := a
  refine ⟨r,q.trans (mul_comm _ _),?_⟩
  apply le_of_mul_le_mul_left _ u
  calc
    U*|r| = |M*x| := by rw [q,abs_mul,abs_of_pos u]
    _ ≤ M*(B*(M*U)) := by rw [abs_mul,abs_of_pos k];exact mul_le_mul_of_nonneg_left b k.le
    _ = U*(B*M^2) := by ring

lemma ratios (g : Path X (n+1)) (l : 2 ≤ i) (a : i < n) (b : 1 ≤ j) (d : j ≤ n) :
    ∃ x y : ℤ,multiplier X n*left X i=x*radius X j ∧
      multiplier X n*right X i=y*radius X j ∧
      |x| ≤ 5*multiplier X n^2 ∧ |y| ≤ 5*multiplier X n^2 := by
  obtain ⟨v,w⟩ := form_bounds g l a b d
  obtain ⟨q,r⟩ := forms_dvd g a b d
  obtain ⟨x,m,e⟩ := reduce (positive X j) (mult_pos X n) v q
  obtain ⟨y,o,s⟩ := reduce (positive X j) (mult_pos X n) w r
  exact ⟨x,y,m,o,e,s⟩

#print axioms sizes
#print axioms form_bounds
#print axioms reduce
#print axioms ratios
end
end SigmaFulmar

/-! Taking the norm of the second linear transformation gives a third small rational ratio. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}

def cross (X : ℕ → Point L t) (i : ℕ) :=
  axis X i^2-axis X i*C (X i)+C (X i)^2

lemma cross_pos (X : ℕ → Point L t) (i : ℕ) : 0 < cross X i := by
  have h : C (X i) ≠ 0 := (X i).site.nz
  unfold cross
  nlinarith only [sq_pos_of_ne_zero h,sq_nonneg (2*axis X i-C (X i))]

lemma cross_dvd (g : Path X (n+1)) (l : 1 ≤ i) (a : i < n) :
    radius X i ∣ multiplier X n^2*cross X i := by
  have p := forms_dvd (i:=i) (j:=i) g a l a.le
  have q := forms_dvd (i:=i) (j:=i+1) g a (by omega) a
  apply (mul_dvd_mul_iff_right (positive X (i+1)).ne').mp
  rw [mul_assoc,mul_comm (cross X i) _,show radius X (i+1)*cross X i=
    left X i^2-left X i*right X i+right X i^2 from (transform X i).symm]
  rw [show multiplier X n^2*(left X i^2-left X i*right X i+right X i^2) =
      (multiplier X n*left X i)*(multiplier X n*left X i)-
      (multiplier X n*left X i)*(multiplier X n*right X i)+
      (multiplier X n*right X i)*(multiplier X n*right X i) by ring]
  exact dvd_add (dvd_sub (mul_dvd_mul p.1 q.1) (mul_dvd_mul p.1 q.2)) (mul_dvd_mul p.2 q.2)

lemma cross_ratio (g : Path X (n+1)) (l : 2 ≤ i) (a : i < n) :
    ∃ h : ℤ,0 < h ∧ h ≤ 48*multiplier X n^3 ∧
      (2*multiplier X n)^2*cross X i=h*radius X i := by
  obtain ⟨h,k⟩ := cross_dvd g (by omega : 1 ≤ i) a
  have v := mult_pos X n
  have u := positive X i
  have p : 0 < h := pos_of_mul_pos_right (by rw [← k];exact mul_pos (pow_pos v 2) (cross_pos X i)) u.le
  refine ⟨4*h,by omega,?_,by rw [mul_pow,mul_assoc, k];ring⟩
  have d : cross X i ≤ 12*(multiplier X n*radius X i) := by
    have r := sizes g (i:=i) (by omega) a.le (by omega : 1 ≤ i) a.le
    apply quadr
    · nlinarith only [r,form X i,sq_nonneg (C (X (i+1)))]
    obtain _|i := i
    · omega
    have s := sizes g (i:=i) (by omega) (by omega) (by omega : 1 ≤ i+1) a.le
    nlinarith only [s,form X i,sq_nonneg (axis X i),sq_nonneg (C (X (i+1)))]
  apply le_of_mul_le_mul_left _ u
  nlinarith only [k,mul_le_mul_of_nonneg_left d (sq_nonneg (multiplier X n))]

#print axioms cross
#print axioms cross_pos
#print axioms cross_dvd
#print axioms cross_ratio
end
end SigmaFulmar

/-! Bound the coefficients of the linear and two quadratic relations simultaneously. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}

structure System (M m a b h R S d r : ℤ) : Prop where
  scale : 0 < M
  ratio : 0 < m
  weight : 0 < h
  next : r ≠ 0
  relation : M*R=a*S+b*r
  norms : M*(R^2+3*d^2)=m*(S^2+3*r^2)
  norm : 4*M^2*(S^2-S*d+d^2)=h*(S^2+3*r^2)

structure Small (B M m a b h : ℤ) : Prop where
  scale : M ≤ B
  ratio : m ≤ B
  first : |a| ≤ B
  second : |b| ≤ B
  weight : h ≤ B

lemma system (g : Path X (n+1)) (l : 2 ≤ i) (v : i+1 < n) :
    ∃ m a b h : ℤ, let M := multiplier X n
      System (2*M) m a b h (axis X i) (axis X (i+1)) (C (X (i+1))) (C (X (i+2))) ∧
      Small (48*M^3) (2*M) m a b h ∧ 2*M*radius X i=m*radius X (i+1) := by
  let M := multiplier X n
  have w : 0 < M := mult_pos X n
  have u := positive X i
  have u' := positive X (i+1)
  obtain ⟨m,eq⟩ := norm_dvd g (i:=i) (by omega) (by omega) (by omega : 1 ≤ i+1) v.le
  have z : 0 < m := pos_of_mul_pos_right (by rw [← eq];exact mul_pos w u) u'.le
  obtain ⟨x,y,c,e,d,f⟩ := ratios g l (by omega) (by omega : 1 ≤ i+1) v.le
  obtain ⟨h,p,q,r⟩ := cross_ratio g (i:=i+1) (by omega) v
  have b : 2*M*radius X i=2*m*radius X (i+1) := by
    unfold M
    rw [mul_assoc,eq];ring
  have s : m ≤ M^2 := by
    apply le_of_mul_le_mul_left _ u'
    calc
      radius X (i+1)*m = M*radius X i := eq.symm
      _ ≤ M*(M*radius X (i+1)) := mul_le_mul_of_nonneg_left
        (sizes g (by omega) (by omega) (by omega) (by omega)) w.le
      _ = radius X (i+1)*M^2 := by ring
  refine ⟨2*m,y,2*x-y,h,⟨by omega,by omega,p,(X (i+2)).site.nz,?_,?_,?_⟩,?_,b⟩
  · apply mul_right_cancel₀ u'.ne'
    linear_combination -multiplier X n*inverse X i +
      axis X (i+1)*e+C (X (i+2))*(2*c-e)
  · rw [←form X i,←form X (i+1)]
    linear_combination 4*b
  · rw [←form X (i+1)]
    unfold cross at r
    linear_combination 4*r
  have a₀ : M ≤ M^2 := by nlinarith
  have a₁ : M^2 ≤ M^3 := by nlinarith [mul_le_mul_of_nonneg_left (by omega : 1 ≤ M) (sq_nonneg M)]
  change |x|≤5*M^2 at d
  change |y|≤5*M^2 at f
  change h≤48*M^3 at q
  have d₀ := abs_le.mp d
  have f₀ := abs_le.mp f
  change Small (48*M^3) (2*M) (2*m) y (2*x-y) h
  constructor <;> first | omega | apply abs_le.mpr;constructor <;> omega

#print axioms System
#print axioms Small
#print axioms system
end
end SigmaFulmar

/-! Eliminate the first axis and the middle slope, retaining a homogeneous quartic in the last two coordinates. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

structure Coeff (M m a b h p q s w l : ℤ) : Prop where
  quad : p=M*m-a^2
  mixed : q=-(2*a*b)
  const : s=3*M*m-b^2
  lead : w=12*M^2+4*p-3*h
  trail : l=4*s-9*h

def Quart (a₄ a₃ a₂ a₁ a₀ x y : ℤ) :=
  a₄*x^4+a₃*x^3*y+a₂*x^2*y^2+a₁*x*y^3+a₀*y^4=0

lemma part (e : System M m a b h R S d r) (k : Coeff M m a b h p q s w l) :
    p*S^2+q*S*r+s*r^2=3*M^2*d^2 := by
  rw [k.quad,k.mixed,k.const]
  linear_combination -M*e.norms+(M*R+(a*S+b*r))*e.relation

lemma middle (e : System M m a b h R S d r) (k : Coeff M m a b h p q s w l) :
    w*S^2+4*q*S*r+l*r^2=12*M^2*S*d := by
  rw [k.lead,k.trail]
  linear_combination 4*part e k+3*e.norm

theorem quart (e : System M m a b h R S d r) (k : Coeff M m a b h p q s w l) :
    Quart (w^2-48*M^2*p) (8*w*q-48*M^2*q)
      (2*w*l+16*q^2-48*M^2*s) (8*q*l) (l^2) S r := by
  unfold Quart
  linear_combination (w*S^2+4*q*S*r+l*r^2+12*M^2*S*d)*middle e k -
    48*M^2*S^2*part e k

#print axioms Coeff
#print axioms Quart
#print axioms part
#print axioms middle
#print axioms quart
end
end SigmaFulmar

/-! A vanishing quartic would force the first norm to be exactly three times the second. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

def Nontriv (a₄ a₃ a₂ a₁ a₀ : ℤ) :=
  a₄≠0 ∨ a₃≠0 ∨ a₂≠0 ∨ a₁≠0 ∨ a₀≠0

lemma degenerate (e : System M m a b h R S d r) (k : Coeff M m a b h p q s w l)
    (f : w^2-48*M^2*p=0) (g : 8*w*q-48*M^2*q=0)
    (z : 2*w*l+16*q^2-48*M^2*s=0) (l₀ : l^2=0) : m=3*M := by
  have j : l=0 := by nlinarith only [l₀]
  have s₀ : 0 < s := by linarith only [k.trail,j,e.weight]
  have c : q^2=3*M^2*s := by rw [j] at z;linarith only [z]
  have a₀ := e.scale
  have b₀ := e.ratio
  have q₀ : q≠0 := by
    intro u
    have v : 0 < 3*M^2*s := by positivity
    rw [u] at c
    norm_num at c
    omega
  have t : w=6*M^2 := by
    apply mul_right_cancel₀ (show 8*q≠0 by positivity)
    linear_combination g
  have h₁ : 4*p=3*M^2 := by
    apply mul_left_cancel₀ (show 12*M^2≠0 by positivity)
    rw [t] at f
    linear_combination -f
  have h₂ : h=3*M^2 := by linarith only [k.lead,t,h₁]
  have h₃ : 4*s=27*M^2 := by linarith only [k.trail,j,h₂]
  have s₁ : 4*q^2=81*M^4 := by linear_combination 4*c+3*M^2*h₃
  have x : 4*M*m-3*M^2=4*a^2 := by linarith only [h₁,k.quad]
  have y : 12*M*m-27*M^2=4*b^2 := by linarith only [h₃,k.const]
  have r : (4*M*m-3*M^2)*(12*M*m-27*M^2)=81*M^4 := by
    rw [x,y]
    rw [k.mixed] at s₁
    linear_combination s₁
  apply mul_left_cancel₀ (show 48*M^2*m≠0 by positivity)
  linear_combination r

theorem valid (e : System M m a b h R S d r) (k : Coeff M m a b h p q s w l)
    (u : m≠3*M) :
    Nontriv (w^2-48*M^2*p) (8*w*q-48*M^2*q)
      (2*w*l+16*q^2-48*M^2*s) (8*q*l) (l^2) := by
  unfold Nontriv
  by_contra! x
  exact u (degenerate e k x.1 x.2.1 x.2.2.1 x.2.2.2.2)

#print axioms Nontriv
#print axioms degenerate
#print axioms valid
end
end SigmaFulmar

/-! An elementary rational root bound that also allows either end coefficient to vanish. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

lemma peel {a t : ℤ} (e : x*t+a*y^n=0) (p : IsCoprime x y)
    (k : |a| < |x|) :
    a=0 ∧ t=0 := by
  have d : x ∣ a*y^n := ⟨-t,by linear_combination e⟩
  have q := p.pow_right.dvd_of_dvd_mul_right d
  have z : a=0 := by
    by_contra! u
    exact k.not_ge (Int.le_of_dvd (abs_pos.mpr u) ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr q)))
  rw [z,zero_mul,add_zero] at e
  exact ⟨z,(mul_eq_zero.mp e).resolve_left (abs_pos.mp ((abs_nonneg a).trans_lt k))⟩

def Limited (B a₄ a₃ a₂ a₁ a₀ : ℤ) :=
  |a₄| ≤ B ∧ |a₃| ≤ B ∧ |a₂| ≤ B ∧ |a₁| ≤ B ∧ |a₀| ≤ B

lemma bound (v : Nontriv a₄ a₃ a₂ a₁ a₀) (e : Quart a₄ a₃ a₂ a₁ a₀ x y)
    (p : IsCoprime x y) (h : Limited B a₄ a₃ a₂ a₁ a₀) : |x| ≤ B := by
  by_contra! k
  obtain ⟨b₄,b₃,b₂,b₁,b₀⟩ := h
  unfold Quart at e
  have t : x*(x*(x*(x*a₄+a₃*y^1)+a₂*y^2)+a₁*y^3)+a₀*y^4=0 := by
    linear_combination e
  obtain ⟨c₀,t⟩ := peel t p (b₀.trans_lt k)
  obtain ⟨c₁,t⟩ := peel t p (b₁.trans_lt k)
  obtain ⟨c₂,t⟩ := peel t p (b₂.trans_lt k)
  obtain ⟨c₃,c₄⟩ := peel t p (b₃.trans_lt k)
  simp [Nontriv,c₀,c₁,c₂,c₃,c₄] at v

lemma both (v : Nontriv a₄ a₃ a₂ a₁ a₀) (e : Quart a₄ a₃ a₂ a₁ a₀ x y)
    (p : IsCoprime x y) (h : Limited B a₄ a₃ a₂ a₁ a₀) : |x| ≤ B ∧ |y| ≤ B := by
  refine ⟨bound v e p h,?_⟩
  have z : Quart a₀ a₁ a₂ a₃ a₄ y x := by
    unfold Quart at *
    linear_combination e
  apply bound _ z p.symm
  · unfold Limited at *
    tauto
  · unfold Nontriv at *
    tauto

#print axioms peel
#print axioms Limited
#print axioms bound
#print axioms both
end
end SigmaFulmar

/-! A nontrivial relation gives a bounded fraction for the normalized quadratic norm. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

lemma remove (v : Nontriv a₄ a₃ a₂ a₁ a₀) (e : Quart a₄ a₃ a₂ a₁ a₀ x y)
    (u : y≠0) (h : Limited B a₄ a₃ a₂ a₁ a₀) :
    ∃ d a b : ℤ,d≠0 ∧ x=d*a ∧ y=d*b ∧ |a| ≤ B ∧ |b| ≤ B := by
  obtain ⟨a,p⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,q⟩ := Int.gcd_dvd_right x y
  have r := Int.gcd_pos_of_ne_zero_right x u
  have j : (x.gcd y:ℤ)≠0 := by exact_mod_cast r.ne'
  have m : (↑(x.gcd y)*a:ℤ).gcd (↑(x.gcd y)*b)=x.gcd y := congrArg₂ Int.gcd p.symm q.symm
  rw [Int.gcd_mul_left,Int.natAbs_natCast] at m
  have cop : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr
    (Nat.eq_of_mul_eq_mul_left r (m.trans (Nat.mul_one _).symm))
  have z : Quart a₄ a₃ a₂ a₁ a₀ a b := by
    unfold Quart at *
    generalize (↑(x.gcd y):ℤ)=D at p q j
    rw [p,q] at e
    apply mul_left_cancel₀ (pow_ne_zero 4 j)
    linear_combination e
  exact ⟨_,a,b,j,p,q,both v z cop h⟩

lemma fraction (v : Nontriv a₄ a₃ a₂ a₁ a₀) (e : Quart a₄ a₃ a₂ a₁ a₀ S r)
    (u : r≠0) (h : Limited B a₄ a₃ a₂ a₁ a₀) (l : 4*U=S^2+3*r^2) :
    ∃ A D : ℤ,0 < A ∧ 0 < D ∧ A ≤ 4*B^2 ∧ D ≤ 4*B^2 ∧ U*D=A*r^2 := by
  obtain ⟨d,a,b,_,p,q,f,g⟩ := remove v e u h
  have t : b≠0 := right_ne_zero_of_mul (q ▸ u : d*b ≠ 0)
  have x : a^2 ≤ B^2 := by nlinarith only [f,abs_nonneg a,sq_abs a]
  have y : b^2 ≤ B^2 := by nlinarith only [g,abs_nonneg b,sq_abs b]
  refine ⟨a^2+3*b^2,4*b^2,by positivity,by positivity,by linarith,by linarith,?_⟩
  rw [q]
  rw [p,q] at l
  linear_combination b^2*l

#print axioms remove
#print axioms fraction
end
end SigmaFulmar

/-! Explicit bounds on the two intermediate quadratic forms. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

lemma times (d : |x| ≤ A) (e : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]
  exact mul_le_mul d e (abs_nonneg _) ((abs_nonneg _).trans d)

lemma square (d : |x| ≤ B) : x^2 ≤ B^2 := by
  rw [←sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg _) d _

lemma quadratic (e : System M m a b h R S d r) (g : Coeff M m a b h p q s w l)
    (c : Small B M m a b h) :
    |p| ≤ 2*B^2 ∧ |q| ≤ 2*B^2 ∧ |s| ≤ 4*B^2 ∧ |w| ≤ 25*B^2 ∧
      |l| ≤ 25*B^2 ∧ |M^2| ≤ B^2 := by
  have x : |M| ≤ B := by rw [abs_of_pos e.scale];exact c.scale
  have y : |m| ≤ B := by rw [abs_of_pos e.ratio];exact c.ratio
  have v := abs_le.mp (times x y)
  have t := abs_le.mp (times c.first c.second)
  have a₀ := square c.first
  have b₀ := square c.second
  have j := square x
  have z : B ≤ B^2 := by nlinarith [e.scale,c.scale]
  have p₀ : |p| ≤ 2*B^2 := by
    rw [g.quad];exact abs_le.mpr (by constructor <;> linarith [sq_nonneg a])
  have q₀ : |q| ≤ 2*B^2 := by
    rw [g.mixed];exact abs_le.mpr (by constructor <;> linarith)
  have s₀ : |s| ≤ 4*B^2 := by
    rw [g.const];exact abs_le.mpr (by constructor <;> linarith [sq_nonneg b])
  have v₀ := abs_le.mp p₀
  have u₀ := abs_le.mp s₀
  refine ⟨p₀,q₀,s₀,?_,?_,by rw [abs_of_nonneg (sq_nonneg M)];exact j⟩
  · rw [g.lead];exact abs_le.mpr (by constructor <;> linarith [e.weight,c.weight,sq_nonneg M])
  · rw [g.trail];exact abs_le.mpr (by constructor <;> linarith [e.weight,c.weight])

#print axioms times
#print axioms square
#print axioms quadratic
end
end SigmaFulmar

/-! All five coefficients have a common bound, so the norm divided by the square of the slope has small height. -/

namespace SigmaFulmar
noncomputable section
open SigmaPetrel (Point C Path)
open SigmaGannet
variable {M R S D E A B H J U V a b c d r u v x y z m h k l p q s w : ℤ}
variable {L : ℤ} {n t i j : ℕ} {X : ℕ → Point L t}
variable {a₀ a₁ a₂ a₃ a₄ : ℤ}

lemma fourth (e : System M m a b h R S d r) (g : Coeff M m a b h p q s w l)
    (c : Small B M m a b h) :
    Limited (2000*B^4) (w^2-48*M^2*p) (8*w*q-48*M^2*q)
      (2*w*l+16*q^2-48*M^2*s) (8*q*l) (l^2) := by
  obtain ⟨p₀,q₀,s₀,w₀,l₀,b₀⟩ := quadratic e g c
  have z := pow_nonneg (sq_nonneg B) 2
  have v₀ := abs_le.mp (times b₀ p₀)
  have v₁ := abs_le.mp (times b₀ q₀)
  have v₂ := abs_le.mp (times b₀ s₀)
  have u₀ := abs_le.mp (times w₀ q₀)
  have u₁ := abs_le.mp (times w₀ l₀)
  have u₂ := abs_le.mp (times q₀ l₀)
  unfold Limited
  refine ⟨?_,?_,?_,?_,?_⟩
  · apply abs_le.mpr;constructor <;> linarith only [z,v₀,square w₀,sq_nonneg w]
  · apply abs_le.mpr;constructor <;> linarith only [z,v₁,u₀]
  · apply abs_le.mpr;constructor <;> linarith only [z,v₂,u₁,square q₀,sq_nonneg q]
  · apply abs_le.mpr;constructor <;> linarith only [z,u₂]
  · apply abs_le.mpr;constructor <;> linarith only [z,square l₀,sq_nonneg l]

def cap (B : ℤ) := 4*(2000*B^4)^2

theorem normalized (e : System M m a b h R S d r)
    (c : Small B M m a b h) (u : m≠3*M) (l : 4*U=S^2+3*r^2) :
    ∃ A D : ℤ,0 < A ∧ 0 < D ∧ A ≤ cap B ∧ D ≤ cap B ∧ U*D=A*r^2 := by
  let p := M*m-a^2
  let q := -(2*a*b)
  let s := 3*M*m-b^2
  let g : Coeff M m a b h p q s (12*M^2+4*p-3*h) (4*s-9*h) := ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact fraction (valid e g u) (quart e g) e.next (fourth e g c) l

#print axioms fourth
#print axioms cap
#print axioms normalized
end
end SigmaFulmar
