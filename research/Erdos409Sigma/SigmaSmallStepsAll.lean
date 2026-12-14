import SigmaIntegralPathsAll

/-! Evaluate an integral coordinate at any rational point. The given denominator to the power of its degree clears the value. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

lemma scaled (m : Models F P) (k : (s:ℚ)*w=z) :
    ∃ x : ℤ,(s:ℚ)^P.natDegree*P.eval w=(x:ℚ) := by
  refine ⟨∑ i∈range (P.natDegree+1),s^(P.natDegree-i)*F.coeff i*z^i,?_⟩
  rw [eval_eq_sum_range,Finset.mul_sum,Int.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro i j
  have h : i≤ P.natDegree := Nat.le_of_lt_succ (mem_range.mp j)
  have a : P.coeff i=(F.coeff i:ℚ) := by rw [←m,coeff_map];rfl
  push_cast
  rw [a,←k,mul_pow]
  conv_lhs => lhs;rw [←Nat.sub_add_cancel h,pow_add]
  ring

lemma affine_value (m : Models F P) (e : P.natDegree=1) (w : ℚ) :
    P.eval w=(F.leadingCoeff:ℚ)*w+F.coeff 0 := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one e.le,eval_add,eval_mul,eval_C,eval_X,eval_C]
  have b : F.natDegree=1 := m.degree.trans e
  have p : P.coeff 1=(F.leadingCoeff:ℚ) := by rw [←m,coeff_map,←b,coeff_natDegree];rfl
  have y : P.coeff 0=(F.coeff 0:ℚ) := by rw [←m,coeff_map];rfl
  rw [p,y]

lemma affine_zero (m : Models F P) (e : P.natDegree=1) :
    ∃ w : ℚ,(F.leadingCoeff:ℚ)*w=((-F.coeff 0:ℤ):ℚ) ∧ P.eval w=0 := by
  have h : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
    (by have j := m.degree.trans e;intro l;rw [l,natDegree_zero] at j;omega)
  let w := ((-F.coeff 0:ℤ):ℚ)/F.leadingCoeff
  have j : (F.leadingCoeff:ℚ)*w=((-F.coeff 0:ℤ):ℚ) :=
    mul_div_cancel₀ _ (by exact_mod_cast h)
  exact ⟨w,j,by rw [affine_value m e,j,Int.cast_neg,neg_add_cancel]⟩

#print axioms scaled
#print axioms affine_value
#print axioms affine_zero
end
end SigmaSmallSteps

/-! The cofactor at a rational zero of the output has absolute value at most one. The quadratic norm of the scaled base divides a prescribed power of the denominator. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

lemma contact (e : (finish f).eval w=0) :
    (f.2.eval w+1)*(f.1.eval w^2+f.1.eval w+1)=1 := by
  simp only [finish,eval_sub,eval_mul,eval_add,eval_pow,eval_one,sub_eq_zero] at e
  exact e

lemma small_cofactor (e : (finish f).eval w=0) : |f.2.eval w|≤1 := by
  have k := contact e
  have h : (3:ℚ)/4≤ f.1.eval w^2+f.1.eval w+1 := by
    nlinarith [sq_nonneg (f.1.eval w+1/2)]
  rw [abs_le]
  constructor
  · by_contra! v
    have := mul_neg_of_neg_of_pos (show f.2.eval w+1<0 by linarith) (by linarith :
      0< f.1.eval w^2+f.1.eval w+1)
    linarith
  by_contra! v
  nlinarith [mul_le_mul_of_nonneg_left h (show 0≤ f.2.eval w+1 by linarith)]

lemma norm_dvd (u : Models G f.2) (k : (s:ℚ)*w=z)
    (e : (finish f).eval w=0) (b : (s:ℚ)^f.1.natDegree*f.1.eval w=x) :
    x^2+x*s^f.1.natDegree+(s^f.1.natDegree)^2 ∣ s^(total f) := by
  obtain ⟨y,h⟩ := scaled u k
  refine ⟨y+s^f.2.natDegree,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [←h,←b,total,pow_add,mul_comm 2,pow_mul]
  linear_combination -(s:ℚ)^f.2.natDegree*((s:ℚ)^f.1.natDegree)^2*(contact e)

lemma size_norm (p : s≠0) (r : x^2+x*y+y^2∣s^d) : x.natAbs^2≤2*s.natAbs^d := by
  have a := Int.natAbs_le_of_dvd_ne_zero r (pow_ne_zero _ p)
  rw [Int.natAbs_pow] at a
  apply le_trans _ (Nat.mul_le_mul_left 2 a)
  have t : x^2≤2*(((x^2+x*y+y^2).natAbs):ℤ) := by
    nlinarith [sq_nonneg (x+y),sq_nonneg y,(show x^2+x*y+y^2≤(((x^2+x*y+y^2).natAbs):ℤ) from Int.le_natAbs)]
  rw [←Int.ofNat_le, Nat.cast_pow,Int.natCast_natAbs, sq_abs]
  simpa using t

#print axioms contact
#print axioms small_cofactor
#print axioms norm_dvd
#print axioms size_norm
end
end SigmaSmallSteps

/-! Choose either coordinate of degree one. On an integral model the slope divides the invariant. Its value at any rational zero of the next state has a bounded numerator. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}

def Pick (f : Frame) (P : ℚ[X]) :=
  P.natDegree=1 ∧ (P=f.1 ∨ P=f.2)

lemma choose_axis (w : IntegralRow f L F G) (j : Pick f P) :
    ∃ J,Models J P ∧ J.leadingCoeff∣L := by
  rcases j.2 with rfl|rfl
  · exact ⟨F,w.base,w.product ▸ dvd_mul_of_dvd_right
      (dvd_pow_self _ (by decide : 2≠0)) _⟩
  exact ⟨G,w.cofactor,w.product ▸ dvd_mul_right _ _⟩

lemma cofactor_num (e : (finish f).eval w=0) (v : (s:ℚ)*f.2.eval w=x) : x.natAbs≤ s.natAbs := by
  have a : |(x:ℚ)|≤|(s:ℚ)| := by
    rw [←v,abs_mul]
    exact (mul_le_mul_of_nonneg_left (small_cofactor e) (abs_nonneg _)).trans_eq (mul_one _)
  rw [←Int.ofNat_le,Int.natCast_natAbs,Int.natCast_natAbs]
  exact_mod_cast a

lemma bound (g : IntegralRow f L F G) (j : Pick f P) (k : (s:ℚ)*w=z)
    (p : s≠0) (v : (s:ℚ)*P.eval w=x) (e : (finish f).eval w=0)
    (d : 2≤ total f) :
    x.natAbs^2≤2*s.natAbs^(total f) := by
  obtain ⟨b,a|a⟩ := j
  · subst P
    exact size_norm p (norm_dvd g.cofactor k e (x:=x) (by rw [b,pow_one,v]))
  subst P
  apply (Nat.pow_le_pow_left (cofactor_num e v) 2).trans
  exact (Nat.pow_le_pow_right (Int.natAbs_pos.mpr p) d).trans
    (Nat.le_mul_of_pos_left _ (by decide))

#print axioms choose_axis
#print axioms cofactor_num
#print axioms bound
end
end SigmaSmallSteps

/-! The equation linking successive linear coordinates is exact for all rational parameters. Both multipliers divide the same integer and the constant term has a uniform square bound. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {H I : ℤ[X]}

structure Link (d : ℕ) (L : ℤ) (P R : ℚ[X]) (s c z : ℤ) : Prop where
  left : s∣L
  right : c∣L
  small : z.natAbs^2≤2*s.natAbs^d
  identity : ∀ t : ℚ,(s:ℚ)*P.eval t-(c:ℚ)*R.eval t=z

def Linked (d : ℕ) (L : ℤ) (P R : ℚ[X]) := ∃ s c z : ℤ,Link d L P R s c z

lemma next_zero (h : start g=finish f) (b : Pick g R) (j : R.eval w=0) :
    (finish f).eval w=0 := by
  rw [←h,start,eval_mul,eval_pow]
  rcases b.2 with rfl|rfl <;> simp [j]

theorem step (l : L≠0) (o : 2≤ total f) (h : start g=finish f)
    (y : IntegralRow f L F G) (v : IntegralRow g L H I)
    (p : Pick f P) (r : Pick g R) : Linked (total f) L P R := by
  obtain ⟨A,t,m⟩ := choose_axis y p
  obtain ⟨D,k,n⟩ := choose_axis v r
  obtain ⟨w,j,e⟩ := affine_zero k r.1
  let z := D.leadingCoeff*A.coeff 0-A.leadingCoeff*D.coeff 0
  have a (α : ℚ) : (D.leadingCoeff:ℚ)*P.eval α-(A.leadingCoeff:ℚ)*R.eval α=z := by
    rw [affine_value t p.1,affine_value k r.1]
    unfold z
    push_cast
    ring
  have b := a w
  rw [e,mul_zero,sub_zero] at b
  exact ⟨_,_,_,n,m,bound y p j (ne_zero_of_dvd_ne_zero l n) b (next_zero h r e) o,a⟩

#print axioms next_zero
#print axioms step
end
end SigmaSmallSteps

/-! Return to the original variable. The equations hold even at samples outside the extracted progression, with the same invariant over every step. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {H I : ℤ[X]}

lemma pick_adjust (a : Pick f P) (u : ℕ) (l : 0< v) :
    Pick (adjust u v f) (within P u v) := by
  refine ⟨(SigmaIntegralPaths.within_deg P u l).trans a.1,?_⟩
  rcases a.2 with rfl|rfl
  · exact .inl rfl
  exact .inr rfl

lemma total_adjust (f : Frame) (u : ℕ) (l : 0< v) : total (adjust u v f)=total f := by
  simp only [total,adjust,SigmaIntegralPaths.within_deg _ _ l]

lemma affine_inverse (u : ℕ) (v : ℕ) (l : 0< v) (t : ℚ) :
    (affine u v).eval ((t-u)/v)=t := by
  have a : (v:ℚ)≠0 := by exact_mod_cast l.ne'
  simp [affine,SigmaLattice.line,mul_div_cancel₀ _ a]

lemma pull (u : ℕ) (l : 0< v) (w : Linked d L (within P u v) (within R u v)) :
    Linked d L P R := by
  obtain ⟨s,c,z,e,b,y,i⟩ := w
  refine ⟨s,c,z,e,b,y,?_⟩
  intro t
  simpa only [within,eval_comp,affine_inverse u v l] using i ((t-u)/v)

def Tied (K d : ℕ) (Z : ℕ → Frame) (L : ℤ) :=
  ∀ i< K,∀ P R,Pick (Z i) P → Pick (Z (i+1)) R → Linked d L P R

theorem tied (o : 2≤ d) (h : Family d K Z) (l : L≠0) (w : Admits K Z L) :
    Tied K d Z L := by
  obtain ⟨u,v,r,i⟩ := w
  intro t a P R p q
  obtain ⟨F,G,y⟩ := i _ a.le
  obtain ⟨H,I,b⟩ := i _ a
  have e := (total_adjust (Z t) u r).trans (h.degree_eq t a.le)
  have j := step l (e.symm ▸ o) (SigmaIntegralPaths.adjust_step u v (h.step t a)) y b
    (pick_adjust p u r) (pick_adjust q u r)
  rw [e] at j
  exact pull u r j

#print axioms pick_adjust
#print axioms total_adjust
#print axioms affine_inverse
#print axioms pull
#print axioms tied
end
end SigmaSmallSteps

/-! At the integer inputs take absolute values of the two multipliers. The error cannot increase, so the positive multipliers are valid in both orientations. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {H I : ℤ[X]}

def Near (B q r : ℕ) :=
  ∃ m n : ℤ,0< m ∧ m≤ B ∧ 0< n ∧ n≤ B ∧ |m*q-n*r|≤ B

lemma positive (e : s*q-c*r=z) :
    abs (abs s * (q:ℤ) - abs c * (r:ℤ))≤|z| := by
  have a := abs_abs_sub_abs_le (s*q) (c*r)
  rw [e,abs_mul,abs_mul c,abs_of_nonneg (Int.natCast_nonneg q),
    abs_of_nonneg (Int.natCast_nonneg r)] at a
  exact a

theorem close (h : Linked d L P R) (l : L≠0) (p : L.natAbs≤ B)
    (b : 2*L.natAbs^d≤ B^2) (a : P.eval w=q) (j : R.eval w=r) :
    Near B q r := by
  obtain ⟨s,c,z,x,y,k,e⟩ := h
  have t := e w
  rw [a,j] at t
  have o : s*(q:ℤ)-c*(r:ℤ)=z := by exact_mod_cast t
  have u := Int.natAbs_le_of_dvd_ne_zero x l
  have v := Int.natAbs_le_of_dvd_ne_zero y l
  have f : z.natAbs≤ B := (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    (k.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u d)).trans b))
  refine ⟨|s|,|c|,abs_pos.mpr (ne_zero_of_dvd_ne_zero l x),?_,
    abs_pos.mpr (ne_zero_of_dvd_ne_zero l y),?_,(positive o).trans ?_⟩
  · rw [←Int.natCast_natAbs];exact_mod_cast u.trans p
  · rw [←Int.natCast_natAbs];exact_mod_cast v.trans p
  rw [←Int.natCast_natAbs];exact_mod_cast f

#print axioms positive
#print axioms close
end
end SigmaSmallSteps

/-! For each requested power k the same bound on both multipliers and on the error can be chosen below the k-th root of N. The conclusion includes every rational parameter giving natural values, even beyond the initial sample. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {H I : ℤ[X]}

def Covers (B K : ℕ) (Z : ℕ → Frame) :=
  ∀ i< K,∀ P R,Pick (Z i) P → Pick (Z (i+1)) R →
    ∀ w : ℚ,∀ q r : ℕ,P.eval w=q → R.eval w=r → Near B q r

lemma cover (h : Tied K 5 Z L) (l : L≠0) :
    Covers (2*L.natAbs^3) K Z := by
  have p := Int.natAbs_pos.mpr l
  have j : L.natAbs≤2*L.natAbs^3 :=
    (Nat.le_self_pow (by decide : (3:ℕ)≠0) _).trans (by omega)
  have a : 2*L.natAbs^5≤(2*L.natAbs^3)^2 := by
    rw [mul_pow,←pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right p (by decide))
  intro i z P R b c w q r x y
  exact close (h i z P R b c) l j a x y

lemma budget (p : (2^k)^19≤ N) (a : L.natAbs^(19*k)< N^6) :
    (2*L.natAbs^3)^k≤ N := by
  apply (Nat.pow_le_pow_iff_left (by decide : (19:ℕ)≠0)).mp
  rw [mul_pow,mul_pow,←pow_mul L.natAbs,←pow_mul L.natAbs,
    show 3*k*19=19*k*3 by ring,pow_mul L.natAbs]
  apply (Nat.mul_le_mul p (Nat.pow_le_pow_left a.le 3)).trans
  rw [←pow_mul,←pow_succ']

#print axioms cover
#print axioms budget
end
end SigmaSmallSteps

/-! A dense quintic path satisfies the same affine restrictions over its whole length, including switches from a linear base to a linear cofactor or back. -/

namespace SigmaSmallSteps
noncomputable section
open Filter Finset Polynomial
open scoped Classical
open SigmaLattice (Represents IntegralAt)
open SigmaTurning (Frame total start finish Row Record)
open SigmaIntegralPaths (Family Models Whole Realized Admits IntegralRow IntegralPath affine adjust within)

variable {M N B m n d k h i j q r p a b t u v K D E : ℕ}
variable {P Q R : ℚ[X]} {F G J : ℤ[X]}
variable {S T U V : Finset ℕ}
variable {f g : Frame} {Z : ℕ → Frame}
variable {L : ℤ}
variable {s z x y c b₀ r₀ a₀ : ℤ} {w α β γ : ℚ}
variable {H I : ℤ[X]}

theorem uniform (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family 5 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      N^(19*k-1)< S.card^(19*k) →
      ∃ B : ℕ,2≤ B ∧ B^k≤ N ∧ Covers B K Z := by
  filter_upwards [SigmaIntegralPaths.dense 5 (19*k) (by decide) le_rfl (by omega),
    eventually_ge_atTop ((2^k)^19)] with N g s
  intro K Z a S e z
  obtain ⟨L,l,x,w⟩ := g K Z a S e z
  rw [Nat.sub_self,zero_mul,zero_add] at x
  have n := Nat.one_le_pow 3 L.natAbs (Int.natAbs_pos.mpr l)
  exact ⟨_,by omega,budget s x,cover (tied (by decide) a l w) l⟩

theorem sparse (k : ℕ) (p : 0< k) :
    ∀ᶠ N : ℕ in atTop,∀ K Z,Family 5 K Z → ∀ S : Finset ℕ,Realized N K Z S →
      (∀ B,2≤ B → B^k≤ N → ¬Covers B K Z) →
      S.card^(19*k)≤ N^(19*k-1) := by
  filter_upwards [uniform k p] with N g
  intro K Z a S e z
  by_contra! t
  obtain ⟨B,r,x,b⟩ := g K Z a S e t
  exact z B r x b

#print axioms uniform
#print axioms sparse
end
end SigmaSmallSteps
