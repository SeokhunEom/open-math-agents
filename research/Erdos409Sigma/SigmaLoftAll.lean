import SigmaKittiwakePaper

/-! Uniform double-logarithmic bound on the length of integral quartic polynomial paths in Erdős 409. -/

/- Expansion at the zero of the next base, including the case when that zero persists. -/

namespace SigmaLoft
noncomputable section
variable {w c d b e f u z : ℚ} {Q : ℚ → ℚ}

def phi (q : ℚ) := q^2+q+1

lemma lower (q : ℚ) : 1 ≤ 2*phi q ∧ |q| ≤ 2*phi q := by
  unfold phi
  rw [abs_le]
  exact ⟨by nlinarith [sq_nonneg (2*q+1)],by nlinarith [sq_nonneg (4*q+3)],
    by nlinarith [sq_nonneg (4*q+1)]⟩

lemma expand (a : ∀ t : ℚ,
    (b*t^2+e*t+f)*phi (w+c*t)-1=(u*t^2+z*t+Q 0)*(d*t)^2) :
    f*phi w = 1 ∧ e*phi w + f*c*(2*w+1) = 0 ∧
    ∀ t : ℚ, (u*t^2+z*t+Q 0)*d^2 =
      b*phi (w+c*t)+e*c*(w+c*t+w+1)+f*c^2 := by
  have h₀ : f*phi w=1 := by simpa [sub_eq_zero] using a 0
  have h₁ : e*phi w+f*c*(2*w+1)=0 := by
    unfold phi at *
    linear_combination (2/3)*a 1 - (2/3)*a (-1) - (1/12)*a 2 + (1/12)*a (-2)
  refine ⟨h₀,h₁,?_⟩
  have aux (t : ℚ) (ht : t≠0) : (u*t^2+z*t+Q 0)*d^2 =
      b*phi (w+c*t)+e*c*(w+c*t+w+1)+f*c^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    unfold phi at *
    linear_combination -a t + t*h₁ + h₀
  intro t
  by_cases ht : t=0
  · subst t
    unfold phi at *
    linear_combination 3*aux 1 (by norm_num) - 3*aux 2 (by norm_num) + aux 3 (by norm_num)
  exact aux _ ht

#print axioms phi
#print axioms lower
#print axioms expand
end
end SigmaLoft

/- A real estimate for the normalized error at any point of the next chart. -/

namespace SigmaLoft
noncomputable section
variable {w c d b e f u z : ℚ} {Q : ℚ → ℚ}

lemma unit (s : f*phi w=1) : 0< f ∧ f≤2 := by
  have hv := (lower w).1
  have hp : 0< f := pos_of_mul_pos_left (by linarith) (by linarith : 0≤ phi w)
  exact ⟨hp,by nlinarith⟩

lemma axis (w : ℚ) : |2*w+1|≤4*phi w := by
  rw [abs_le]
  unfold phi
  constructor <;> nlinarith [sq_nonneg (4*w+3),sq_nonneg (4*w+1)]

lemma error (s : f*phi w=1) (j : e*phi w + f*c*(2*w+1) = 0) (x : ℚ) :
    |e*c*(x+w+1)+f*c^2|≤64*c^2*phi x := by
  obtain ⟨hp,hu⟩ := unit s
  have hw : 0< phi w := by linarith [(lower w).1]
  have h₀ : |e| * phi w=f* |c| * |2*w+1| := by
    rw [←abs_of_pos hw,←abs_mul,eq_neg_of_add_eq_zero_left j,abs_neg,abs_mul,abs_mul,
      abs_of_pos hp]
  have h₁ : |e|≤8* |c| := by
    apply le_of_mul_le_mul_right _ hw
    rw [h₀]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg c)) (axis w)
      (abs_nonneg _) (by positivity)]
  have h₂ : |e| * |2*w+1|≤8* |c| := by
    apply le_of_mul_le_mul_right _ hw
    rw [mul_right_comm,h₀,mul_assoc,←sq]
    have h : (2*w+1)^2≤4*phi w := by unfold phi; linarith
    rw [sq_abs]
    nlinarith only [mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg c)) h
      (sq_nonneg _) (by positivity)]
  have h₃ : |e| * |x+w+1|≤24* |c| * phi x := by
    have ht : 2* |x+w+1|≤|2*x+1|+|2*w+1| := by
      rw [←abs_of_pos (show (0:ℚ)<2 by decide),←abs_mul,
        show 2*(x+w+1)=2*x+1+(2*w+1) by ring]
      exact abs_add_le _ _
    nlinarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg e), h₂,
      mul_le_mul h₁ (axis x) (abs_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_left (lower x).1 (abs_nonneg c)]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_pow,sq_abs]
  have hv := mul_le_mul_of_nonneg_right h₃ (abs_nonneg c)
  rw [mul_right_comm (24* |c|),mul_assoc 24,←sq,sq_abs] at hv
  nlinarith only [hv,mul_le_mul_of_nonneg_right hu (sq_nonneg c),
    mul_le_mul_of_nonneg_left (lower x).1 (sq_nonneg c),sq_nonneg c]

#print axioms unit
#print axioms axis
#print axioms error
end
end SigmaLoft

/- Two consecutive identities bound the leading coefficient of the first cofactor. -/

namespace SigmaLoft
noncomputable section
variable {w c d b e f u z : ℚ} {Q : ℚ → ℚ}

lemma coefficient {a t r : ℚ}
    (h : ∀ y : ℚ, (b*y^2+e*y+f)*phi (w+c*y)-1=(u*y^2+z*y+a)*(d*y)^2)
    (q : (u*t^2+z*t+a+1)*phi r=1) : |b|≤64*c^2+2*d^2 := by
  obtain ⟨s,j,l⟩ := expand (Q:=fun _ => a) h
  obtain ⟨l₁,l₂⟩ := unit q
  have h₁ : |u*t^2+z*t+a| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h₂ := (lower (w+c*t)).1
  have h₃ : 0< phi (w+c*t) := by linarith
  apply le_of_mul_le_mul_right _ h₃
  conv_lhs => rhs;rw [←abs_of_pos h₃]
  rw [←abs_mul,show b*phi (w+c*t)=(u*t^2+z*t+a)*d^2-
    (e*c*(w+c*t+w+1)+f*c^2) by linear_combination -l t]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_pow,sq_abs]
  linarith only [error s j (w+c*t),mul_le_mul_of_nonneg_right h₁ (sq_nonneg d),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg d)]

lemma translated {x y k a m n t r : ℚ} (hd : d≠0)
    (h : ∀ j : ℚ,(b*j^2+e*j+f+1)*phi (x+c*j)-1=(u*j^2+z*j+a)*(y+d*j)^2)
    (q : ∀ j : ℚ,(u*j^2+z*j+a+1)*phi (y+d*j)-1=(m*j^2+n*j+t)*(k+r*j)^2)
    (hr : r≠0) : |b|≤64*c^2+2*d^2 := by
  let w := -y/d
  have p : y+d*w=0 := by unfold w;field_simp;ring
  refine coefficient (w:=x+c*w) (e:=2*b*w+e) (f:=b*w^2+e*w+f+1)
    (u:=u) (z:=2*u*w+z) (a:=u*w^2+z*w+a) (t:=-k/r-w) (r:=y+d*(-k/r)) ?_ ?_
  · intro j
    have s := h (w+j)
    rw [mul_add d,←add_assoc,p,zero_add] at s
    rw [show x+c*w+c*j=x+c*(w+j) by ring]
    linear_combination s
  have v := q (-k/r)
  rw [show k+r*(-k/r)=0 by field_simp;ring,zero_pow (by decide : (2:ℕ)≠0),mul_zero] at v
  linear_combination v

#print axioms coefficient
#print axioms translated
end
end SigmaLoft

/- Transport the coefficient estimate to integral sites and the common leading coefficient. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}

open SigmaHazel (line quad)
open Polynomial

lemma identity (x : Site L t f) (y : Site L t g) (e : start g=finish f) (w : ℚ) :
    ((h x:ℚ)*w^2+linear x*w+x.a+1)*phi (x.q+(x.c:ℚ)*w)-1=
      ((h y:ℚ)*w^2+linear y*w+y.a)*(y.q+(y.c:ℚ)*w)^2 := by
  have m (w : ℚ) : f.2.eval (t+w:ℚ)=(h x:ℚ)*w^2+linear x*w+x.a :=
    (quad x.model.cofactor x.degree.two x.record.2).choose_spec w
  have n (w : ℚ) : g.2.eval (t+w:ℚ)=(h y:ℚ)*w^2+linear y*w+y.a :=
    (quad y.model.cofactor y.degree.two y.record.2).choose_spec w
  have j := congrArg (Polynomial.eval (t+w:ℚ)) e.symm
  simp only [finish,start,eval_sub,eval_add,eval_mul,eval_pow,eval_one,
    line x.model.base x.degree.linear x.record.1,
    line y.model.base y.degree.linear y.record.1,m,n] at j
  unfold phi
  rw [add_comm (x.q:ℚ) ((x.c:ℚ)*w),add_comm (y.q:ℚ) ((y.c:ℚ)*w)]
  exact j

lemma leading (x : Site L t f) (y : Site L t g) (z : Site L t l)
    (e : start g=finish f) (m : start l=finish g) :
    |h x|≤64*x.c^2+2*y.c^2 := by
  exact_mod_cast translated (by exact_mod_cast y.nz) (identity x y e)
    (identity y z m) (by exact_mod_cast z.nz)

theorem size (w : Path X K) (l : i+2 ≤ K) :
    |L| ≤ (64*(C (X i))^2+2*(C (X (i+1)))^2)*(C (X i))^2 := by
  have z := leading (X i).site (X (i+1)).site (X (i+2)).site
    (w i (by omega)) (w (i+1) (by omega))
  have g := congrArg abs (height (X i).site)
  rw [abs_mul,abs_pow,sq_abs] at g
  exact g.ge.trans (mul_le_mul_of_nonneg_right z (sq_nonneg _))

#print axioms identity
#print axioms leading
#print axioms size
end
end SigmaLoft

/- A norm relation bounds the earlier slope and the change of its prime orders. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}

open SigmaFulmar (System Small)

omit [Fact p.Prime] in
lemma scale (q : System M m a b H R S c d)
    (e : E*(S^2+3*d^2)=4*A*d^2) :
    E*M^2*c*(c-S)=(H*A-M^2*(4*A-3*E))*d^2 := by
  have i : 4*(E*M^2*c*(c-S))=4*((H*A-M^2*(4*A-3*E))*d^2) := by
    linear_combination E*q.norm + (H-4*M^2)*e
  omega

omit [Fact p.Prime] in
lemma real_scale (q : System M m a b H R S c d)
    (e : E*(S^2+3*d^2)=4*A*d^2) (pe : 0< E) :
    c^2 ≤ 2*H*A*d^2 := by
  have i : E*M^2*(S^2-S*c+c^2)=H*A*d^2 := by
    have t : 4*(E*M^2*(S^2-S*c+c^2))=4*(H*A*d^2) := by
      linear_combination E*q.norm + H*e
    omega
  have g : 1≤ E*M^2 := by have t : 0<E*M^2 := mul_pos pe (pow_pos q.scale 2); omega
  have k : 0≤ S^2-S*c+c^2 := by nlinarith [sq_nonneg (S-c)]
  nlinarith only [mul_le_mul_of_nonneg_right g k,i,sq_nonneg (S-c),sq_nonneg S]

lemma slope_order (d₀ : d≠0) (e : E*(S^2+3*d^2)=4*A*d^2) (pe : 0< E) :
    Deep p (ord d-ord E) S := by
  by_cases z : S=0
  · rw [z,Deep];exact dvd_zero _
  have h : E*S^2=(4*A-3*E)*d^2 := by linear_combination e
  have m : Deep p (2*ord d) (E*S^2) := by
    rw [h]
    exact (Deep.of_le (order_pow d₀ 2).ge).left _
  have l := m.le (mul_ne_zero pe.ne' (pow_ne_zero 2 z))
  rw [padicValInt.mul pe.ne' (pow_ne_zero 2 z),order_pow z] at l
  exact .of_le (by omega)

#print axioms scale
#print axioms real_scale
#print axioms slope_order
end
end SigmaLoft

/- The exceptional zero of the scale difference gives the same inequality with a different multiplier. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}

open SigmaFulmar (System Small)
omit [Fact p.Prime] in
lemma difference (q : System M m a b H R S c d) (c₀ : c≠0)
    (e : E*(S^2+3*d^2)=4*A*d^2) (pe : 0< E) (pa : 0< A) :
    ∃ D : ℤ, 0< D ∧ D≤ H*A+4*M^2*A ∧
      ∀ p : ℕ, [Fact p.Prime] → padicValInt p c ≤ padicValInt p d +
        padicValInt p E + padicValInt p D := by
  have hf : E*S^2=(4*A-3*E)*d^2 := by linear_combination e
  have hu : 0≤4*A-3*E := nonneg_of_mul_nonneg_left
    (by rw [←hf]; positivity) (sq_pos_of_ne_zero q.next)
  have hw := q.weight
  have hm := q.scale
  have hs := scale q e
  by_cases r : H*A-M^2*(4*A-3*E)=0
  · rw [r,zero_mul] at hs
    have i : c=S := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left
      (mul_ne_zero (mul_ne_zero pe.ne' (pow_ne_zero 2 hm.ne')) c₀))
    rw [←i] at hf
    have hh := pos_of_mul_pos_left
      (hf ▸ mul_pos pe (sq_pos_of_ne_zero c₀) : 0<(4*A-3*E)*d^2) (sq_nonneg _)
    have g : 4*A≤4*M^2*A := mul_le_mul_of_nonneg_right (by nlinarith) pa.le
    refine ⟨_,hh,by linarith [mul_pos hw pa],?_⟩
    intro p hp
    have l := congrArg (padicValInt p) hf
    rw [padicValInt.mul pe.ne' (pow_ne_zero 2 c₀),padicValInt.mul hh.ne' (pow_ne_zero 2 q.next),
      order_pow c₀,order_pow q.next] at l
    omega
  have k := mul_pos hw pa
  refine ⟨_,abs_pos.mpr r,abs_le.mpr ?_,?_⟩
  · constructor <;> nlinarith only [k,mul_nonneg (sq_nonneg M) hu,
      mul_pos (sq_pos_of_ne_zero hm.ne') pe,mul_pos (sq_pos_of_ne_zero hm.ne') pa]
  intro p hp
  by_cases h : padicValInt p c≤ padicValInt p d
  · omega
  have t := ((Deep.of_le (p:=p) (x:=c) (show padicValInt p d-padicValInt p E ≤ padicValInt p c by omega)).sub
    (slope_order q.next e pe)).left (E*M^2)
  have s : Deep p (padicValInt p c+(padicValInt p d-padicValInt p E)) ((H*A-M^2*(4*A-3*E))*d^2) := by
    rw [←hs,show E*M^2*c*(c-S)=c*(E*M^2*(c-S)) by ring]
    exact (Deep.of_le le_rfl).mul t
  have l := s.le (mul_ne_zero r (pow_ne_zero 2 q.next))
  rw [padicValInt.mul r (pow_ne_zero 2 q.next),order_pow q.next] at l
  have o (a : ℤ) : padicValInt p |a|=padicValInt p a := by rw [← Int.natCast_natAbs, padicValInt, Int.natAbs_natCast]; rfl
  rw [o]
  omega

#print axioms difference
end
end SigmaLoft

/- The first chart has integral coefficients after removing a common prime power from its parameter. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}

variable {D : ℤ}

lemma slope (w : Contact c d b s x y a z u v)
    (h₀ : 2*ord d ≤ ord b+5*k) (c₀ : ord d ≤ ord c+k)
    (u₀ : ord u ≤ 2*ord d+k) :
    Deep p (ord d-5*k) s := by
  have h := w.total (p:=p)
  have l := SigmaGannet.shift (p:=p) w
  have z₀ : Deep p (min (ord c) (ord d)) (2*z+d) :=
    (l.left 2).add (.of_le (min_le_right _ _))
  have v₀ : Deep p (4*ord d-3*k) ((d*s-2*b*y)*u) := by
    rw [eq_neg_of_add_eq_zero_left w.slope]
    exact dvd_neg.mpr ((((Deep.of_le le_rfl).mul (Deep.of_le le_rfl)).mul z₀).down (by omega))
  have v₁ : Deep p (2*ord d-5*k) (d*s-2*b*y) := by
    by_cases t : 2*ord d≤5*k
    · exact .of_le (by omega)
    exact v₀.cancel (by omega) w.nonzero.1
  have v₂ := v₁.add (((Deep.of_le (p:=p) (x:=b) (show 2*ord d-5*k≤ ord b by omega)).left 2).right y)
  rw [sub_add_cancel,mul_comm d s] at v₂
  by_cases t : ord d≤5*k
  · exact .of_le (by omega)
  exact v₂.cancel (by omega) w.right

lemma initial (w : Contact c d b s x y a z u v)
    (hL : b*c^2=L) (f₀ : u*E=A*d^2) (a₀ : 0< A) (e₀ : 0< E) (d₀ : 0< D)
    (v₀ : ord c≤ ord d+ord E+ord D) (hk : k=ord (A*E*D)) :
    4*ord d ≤ ord L + 3*k ∧ ord d-5*k ≤ ord c ∧ 2*(ord d-5*k) ≤ ord b ∧
      Deep p (ord d-5*k) s := by
  have t := congrArg (padicValInt p) f₀
  rw [padicValInt.mul w.nonzero.1 e₀.ne',padicValInt.mul a₀.ne' (pow_ne_zero 2 w.right),
    order_pow w.right] at t
  rw [padicValInt.mul (mul_pos a₀ e₀).ne' d₀.ne',padicValInt.mul a₀.ne' e₀.ne'] at hk
  have m : ord d≤ ord c+k := by
    rcases lt_or_ge (ord c) (ord d) with l|l
    · have := w.norm_order l
      omega
    omega
  have t₁ := SigmaKittiwake.payment w hL f₀ a₀ e₀
  have l₀ : L≠0 := hL ▸ mul_ne_zero w.quad (pow_ne_zero 2 w.left)
  have t₂ := (show Deep p (4*ord d) (L*A^2*E) from
    dvd_trans (Deep.of_le (order_pow w.right 4).ge) t₁).le (by positivity)
  rw [padicValInt.mul (mul_ne_zero l₀ (pow_ne_zero 2 a₀.ne')) e₀.ne',
    padicValInt.mul l₀ (pow_ne_zero 2 a₀.ne'),order_pow a₀.ne'] at t₂
  have t₃ := congrArg (padicValInt p) hL
  rw [padicValInt.mul w.quad (pow_ne_zero 2 w.left),order_pow w.left] at t₃
  exact ⟨by omega,by omega,by omega,slope w (by omega) m (by omega)⟩

#print axioms slope
#print axioms initial
end
end SigmaLoft

/- An initial common scale persists whenever the later samples are prime to the earlier slopes. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}

def Ready (p k : ℕ) (x : Point L t) :=
  k ≤ padicValInt p (C x) ∧ 2*k ≤ padicValInt p (h x.site) ∧ Deep p k (linear x.site)

omit [Fact p.Prime] in
lemma first (x : Site L t f) (y : Site L t g) (e : start g=finish f) :
    linear y*(y.q:ℤ)^2=linear x*((x.q:ℤ)^2+x.q+1)+
    ((x.a:ℤ)+1)*x.c*(2*x.q+1)-2*y.c*y.q*y.a := by
  have j := identity x y e
  unfold phi at j
  have ht : (linear y:ℚ)*(y.q:ℚ)^2=(linear x:ℚ)*((x.q:ℚ)^2+x.q+1)+
      ((x.a:ℚ)+1)*x.c*(2*x.q+1)-2*y.c*y.q*y.a := by
    linear_combination -(2/3)*j 1 + (2/3)*j (-1) + (1/12)*j 2 - (1/12)*j (-2)
  exact_mod_cast ht

lemma fall (w : Path X K) (e : i < K) (r : Ready p k (X i))
    (b : ord (C (X (i+1)))≤ ord (C (X i))) : Ready p k (X (i+1)) := by
  obtain ⟨⟨_,_,_,u⟩,o⟩ := record (X i).site (X (i+1)).site (w i e)
  obtain ⟨v,hv,lv⟩ := r
  unfold C at *
  have l : k ≤ ord (X (i+1)).site.c := by
    by_contra! bad
    exact SigmaPetrel.observed u
      (SigmaPetrel.unit _ _ (w i e) (X (i+1)).safe (p:=p) (by omega))
      (by omega) (by omega) (lv.down bad)
  have a := total (p:=p) (X i).site
  have d := total (p:=p) (X (i+1)).site
  refine ⟨l,by omega,?_⟩
  by_cases k₀ : k=0
  · exact .of_le (by omega)
  have m : Deep p k (linear (X (i+1)).site*((X (i+1)).site.q:ℤ)^2) := by
    rw [first _ _ (w i e)]
    exact ((lv.right _).add (((Deep.of_le v).left _).right _)).sub
      ((((Deep.of_le l).left _).right _).right _)
  exact m.cancel (by rw [order_pow u.value 2,u.unit (by omega)];omega) (pow_ne_zero 2 u.value)

theorem persists (w : Path X K) (r : Ready p k (X i)) (v : i≤ j) (b : j≤ K) :
    k≤ ord (C (X j)) := by
  have cases : Ready p k (X j) ∨
      ∃ a, i≤ a ∧ a< j ∧ k≤ ord (C (X a)) ∧ ord (C (X a))< ord (C (X (a+1))) := by
    induction j, v using Nat.le_induction with
    | base => exact Or.inl r
    | succ j v ih =>
      rcases ih (by omega) with h|⟨a,u,l,s,t⟩
      · rcases lt_or_ge (ord (C (X j))) (ord (C (X (j+1)))) with rise|down
        · exact Or.inr ⟨j,v,by omega,h.1,rise⟩
        exact Or.inl (fall w (by omega) h down)
      exact Or.inr ⟨a,u,by omega,s,t⟩
  rcases cases with h|⟨a,_,l,s,t⟩
  · exact h.1
  by_cases h : j=a+1
  · rw [h];exact s.trans t.le
  exact s.trans (w.floor l b t)

lemma upper (w : Path X K) (l : i≤ j) (v : j< K) :
    4*level p X j ≤ max (4*level p X i) (ord L) := by
  induction j, l using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ j l ih =>
    have ht := ih (by omega)
    by_cases h : level p X j < level p X (j+1)
    · have a : ord (X j).site.c < ord (X (j+1)).site.c := by
        unfold level C at h;omega
      apply le_max_of_le_right
      unfold level C
      by_cases b : ord L < 4*ord (X (j+1)).site.c
      · have e := SigmaPetrel.high_next (X j).site (X (j+1)).site (X (j+2)).site
          (w j (by omega)) (w (j+1) v) (X j).good (X (j+1)).good (X (j+2)).good
          (X (j+2)).safe a b
        exact (Nat.mul_le_mul_left 4 (min_le_right _ _)).trans e.2.2.2.1
      omega
    omega

#print axioms Ready
#print axioms first
#print axioms fall
#print axioms persists
#print axioms upper
end
end SigmaLoft

/- Charge only changes above the surviving common scale. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}
open SigmaGannet (cost cost_pos move radius)
open SigmaKittiwake (segment translate combine)
variable {n : ℕ} {D : ℤ}

omit [Fact p.Prime] in
lemma limited (w : ℕ → ℕ)
    (valley : ∀ i j, i< j → j≤ n → w i< w (i+1) → w (i+1)≤ w j)
    (low : ∀ i, i≤ n → k≤ w i) :
    (∑ i ∈ range n, move (w i) (w (i+1))) + 2*k ≤ w 0 + w n := by
  let v := fun i => w i-k
  have h : ∀ i j, i< j → j≤ n → v i< v (i+1) → v (i+1)≤ v j := by
    intro i j hi hj e
    unfold v at *
    exact Nat.sub_le_sub_right (valley i j hi hj (by omega)) _
  obtain ⟨a,b⟩ := SigmaPetrel.variations h
  have t : (∑ i ∈ range n, move (w i) (w (i+1))) =
      (∑ i ∈ range n, (v i-v (i+1))) + (∑ i ∈ range n, (v (i+1)-v i)) := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i m
    rw [mem_range] at m
    have := low _ m.le
    have := low (i+1) m
    unfold v move
    omega
  unfold v at *
  have := low 0 (Nat.zero_le _)
  have := low n le_rfl
  omega

lemma variation (w : Path X (n+1)) (r : Ready p k (X 0)) :
    ord (cost X n:ℤ)+2*k ≤ level p X 0+level p X n := by
  have b (i) (hi : i≤ n) : k≤ level p X i :=
    le_min (persists w r (Nat.zero_le _) (by omega)) (persists w r (Nat.zero_le _) (by omega))
  have a := SigmaGannet.total_change (p:=p) X n
  rw [SigmaGannet.charge,padicValInt.mul (by decide : (3:ℤ)≠0)
    (by exact_mod_cast (cost_pos X n).ne' : (cost X n:ℤ)≠0)] at a
  rw [Nat.add_left_cancel a]
  exact limited _ (fun _ _ l z => w.valley l (by omega)) b

lemma local_bound (w : Path X (n+1)) (r : Ready p (ord (C (X 1))-5*k) (X 0))
    (t₀ : 4*ord (C (X 1)) ≤ ord L+3*k) :
    ord (cost X n:ℤ)+4*ord (C (X 1)) ≤ ord L+23*k := by
  have e := variation w r
  have f := upper (p:=p) w (Nat.zero_le n) (Nat.lt_succ_self _)
  have z : level p X 0 ≤ ord (C (X 1)) := min_le_right _ _
  omega

#print axioms limited
#print axioms variation
#print axioms local_bound
end
end SigmaLoft

/- Multiply local variation bounds over all primes. Only the normalized size of one slope remains. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {a b c d r M m s z u v x y A E B H R S : ℤ}
open SigmaGannet (cost cost_pos move radius)
open SigmaKittiwake (segment translate combine)
variable {n : ℕ} {D : ℤ}

omit [Fact p.Prime] in
lemma suffix_dvd (w : Path X (n+1))
    (f₀ : radius X 0*E=A*C (X 1)^2) (a₀ : 0< A) (e₀ : 0< E) (d₀ : 0< D)
    (pr : ∀ p : ℕ, [Fact p.Prime] → padicValInt p (C (X 0)) ≤
      padicValInt p (C (X 1))+padicValInt p E+padicValInt p D) :
    (cost X n:ℤ)*C (X 1)^4 ∣ L*(A*E*D)^23 := by
  have d : C (X 1)≠0 := (X 1).site.nz
  have l : L≠0 := by
    have x := (X 0).site
    rw [←height x]
    exact mul_ne_zero (SigmaHazel.leading x.model.cofactor (by rw [x.degree.two];decide))
      (pow_ne_zero 2 x.nz)
  have c : (cost X n:ℤ)≠0 := by exact_mod_cast (cost_pos X n).ne'
  apply SigmaGannet.from_primes (mul_ne_zero c (pow_ne_zero 4 d))
  intro p hp
  obtain ⟨⟨_,q⟩,_⟩ := SigmaGannet.edge w (i:=0) (Nat.succ_pos n)
  obtain ⟨m,v,o,k⟩ := initial (p:=p) q (height (X 0).site) f₀ a₀ e₀ d₀ (pr p) rfl
  apply Deep.of_le
  rw [padicValInt.mul c (pow_ne_zero 4 d),order_pow d,
    padicValInt.mul l (pow_ne_zero 23 (mul_pos (mul_pos a₀ e₀) d₀).ne'),
    order_pow (mul_pos (mul_pos a₀ e₀) d₀).ne']
  exact local_bound (p:=p) w ⟨v,o,k⟩ m

omit [Fact p.Prime] in
lemma suffix (w : Path X (n+1)) (hn : 0< n)
    (f₀ : radius X 0*E=A*C (X 1)^2) (a₀ : 0< A) (e₀ : 0< E) (d₀ : 0< D)
    (pr : ∀ p : ℕ, [Fact p.Prime] → padicValInt p (C (X 0)) ≤
      padicValInt p (C (X 1))+padicValInt p E+padicValInt p D)
    (z : C (X 0)^2≤ B*C (X 1)^2) (hb : 0≤ B) :
    (cost X n:ℤ) ≤ (64*B+2)*B*(A*E*D)^23 := by
  have f := suffix_dvd w f₀ a₀ e₀ d₀ pr
  have x : 0<(cost X n:ℤ)*C (X 1)^4 :=
    mul_pos (by exact_mod_cast cost_pos X n)
      (by have := (X 1).site.nz;unfold C;positivity)
  have l : L≠0 := by
    have r := (X 0).site
    rw [←height r]
    exact mul_ne_zero (SigmaHazel.leading r.model.cofactor (by rw [r.degree.two];decide))
      (pow_ne_zero 2 r.nz)
  have j := Int.le_of_dvd (abs_pos.mpr (mul_ne_zero l (pow_ne_zero 23
    (mul_pos (mul_pos a₀ e₀) d₀).ne'))) ((dvd_abs _ _).mpr f)
  rw [abs_mul,abs_of_pos (pow_pos (mul_pos (mul_pos a₀ e₀) d₀) 23)] at j
  have y := size w (i:=0) (by omega)
  have u : |L| ≤ (64*B+2)*B*C (X 1)^4 := by
    apply y.trans
    have v : 64*C (X 0)^2+2*C (X 1)^2 ≤ (64*B+2)*C (X 1)^2 := by linarith
    convert mul_le_mul v z (sq_nonneg _) (by positivity) using 1
    ring
  apply le_of_mul_le_mul_right _ (show 0< C (X 1)^4 by
    have := (X 1).site.nz;unfold C;positivity)
  exact j.trans (by rw [mul_right_comm ((64*B+2)*B)];exact mul_le_mul_of_nonneg_right u (pow_pos (mul_pos (mul_pos a₀ e₀) d₀) 23).le)

#print axioms suffix_dvd
#print axioms suffix
end
end SigmaLoft

/- On an interior edge the cost of seven rows controls the normalized quantities needed for the entire suffix. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (segment translate combine)
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}

def scaleCap (z : ℤ) := cap (48*((3*z)^10)^3)

lemma cap_power (z : ℤ) : scaleCap z=scaleCap 1*z^240 := by
  unfold scaleCap cap
  ring

lemma cap_one : 1≤ scaleCap 1 := by
  unfold scaleCap cap
  norm_num

lemma cap_le (z : ℤ) (hp : 0< z) : z≤ cap z := by
  have i : 1≤ z := hp
  have h : z≤ z^4 := le_self_pow₀ i (by decide)
  unfold cap
  nlinarith [show 0≤ z^4 from by positivity]

structure Ticket (X : ℕ → Point L t) (i : ℕ) (B : ℤ) where
  A : ℤ
  E : ℤ
  D : ℤ
  pa : 0< A
  pe : 0< E
  pd : 0< D
  boundA : A≤ B
  boundE : E≤ B
  boundD : D≤5*B^3
  boundC : C (X i)^2≤2*B^2*C (X (i+1))^2
  eq : radius X i*E=A*C (X (i+1))^2
  pr : ∀ p : ℕ, [Fact p.Prime] → padicValInt p (C (X i)) ≤
    padicValInt p (C (X (i+1)))+padicValInt p E+padicValInt p D

lemma issue (q : System M m a b H R (SigmaGannet.axis X i) (C (X i)) (C (X (i+1))))
    (c₀ : M≤ B) (h : H≤ B) (pa : 0< A) (pe : 0< E) (v : A≤ B) (u : E≤ B)
    (e : radius X i*E=A*C (X (i+1))^2) : Nonempty (Ticket X i B) := by
  have l : E*(SigmaGannet.axis X i^2+3*C (X (i+1))^2)=4*A*C (X (i+1))^2 := by
    rw [←form]
    linear_combination 4*e
  obtain ⟨D,p,b₀,r⟩ := difference q (X i).site.nz l pe pa
  refine ⟨A,E,D,pa,pe,p,v,u,b₀.trans ?_,(real_scale q l pe).trans ?_,e,r⟩
  · have b₁ : 1≤ B := by omega
    have j := q.weight
    have f := q.scale
    calc
      _ ≤ B*B+4*B^2*B := by gcongr
      _ ≤ 5*B^3 := by nlinarith [mul_le_mul_of_nonneg_right b₁ (sq_nonneg B)]
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have j := q.weight
    have b₁ := pa.trans_le v
    rw [sq,←mul_assoc];gcongr

#print axioms scaleCap
#print axioms cap_power
#print axioms cap_one
#print axioms cap_le
#print axioms Ticket
#print axioms issue
end
end SigmaLoft

/- Use the two possible eliminations on seven rows and retain one bounded record. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (segment translate combine)
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}

lemma select (g : Path X 6) (l : 2 ≤ i) (b : i ≤ 3)
    (e : radius X i ≠ 3*radius X (i+1)) :
    Nonempty (Ticket X (i+1) (scaleCap (cost X 5))) := by
  obtain ⟨m,a,b',h',q,k,r⟩ := SigmaFulmar.system (n:=5) g l (by omega)
  have s : m≠3*(2*multiplier X 5) := by
    intro y
    apply e
    apply mul_left_cancel₀ (show 2*multiplier X 5 ≠ 0 by
      have := SigmaGannet.mult_pos X 5
      positivity)
    rw [r,y]
    ring
  obtain ⟨A,E,u,v,w,d,f⟩ := SigmaFulmar.normalized q k s (form X (i+1))
  have z := cap_le (48*multiplier X 5^3) (q.scale.trans_le k.scale)
  exact issue q (k.scale.trans z) (k.weight.trans z) u v w d f

theorem seven (g : Path X 6) :
    ∃ i, 3≤ i ∧ i≤4 ∧ Nonempty (Ticket X i (scaleCap (cost X 5))) := by
  rcases SigmaKittiwake.fork g with v|v
  · exact ⟨3,le_rfl,by decide,select g (i:=2) le_rfl (by decide) v⟩
  · exact ⟨4,by decide,le_rfl,select g (i:=3) (by decide) le_rfl v⟩

def Ticket.slice (q : Ticket X i B) : Ticket (segment X i) 0 B :=
  ⟨q.A,q.E,q.D,q.pa,q.pe,q.pd,q.boundA,q.boundE,q.boundD,
    q.boundC,q.eq,q.pr⟩

def allowance (B : ℤ) := 260*5^23*B^119

lemma Ticket.control (q : Ticket X 0 B) (w : Path X (n+1)) (hn : 0< n) :
    (cost X n:ℤ)≤ allowance B := by
  have a := q.pa
  have d := q.pd
  have f := q.pe
  have l : 1≤ B := le_trans (show 1≤ q.A from a) q.boundA
  have l₀ : 0< B := by omega
  apply (suffix w hn q.eq a f d q.pr q.boundC (by positivity)).trans
  have b : 64*(2*B^2)+2≤130*B^2 := by nlinarith
  have k : q.A*q.E*q.D≤ B*B*(5*B^3) := by gcongr <;> first | exact q.boundA | exact q.boundE | exact q.boundD
  calc
    _ ≤ 130*B^2*(2*B^2)*(B*B*(5*B^3))^23 := by gcongr
    _ = allowance B := by unfold allowance;ring

#print axioms select
#print axioms seven
#print axioms Ticket.slice
#print axioms allowance
#print axioms Ticket.control
end
end SigmaLoft

/- Bound all later changes by a fixed power of those in the first six transitions. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}

lemma dates (X : ℕ → Point L t) (i j : ℕ) :
    tailAt (tailAt X i) j=tailAt X (i+j) := by
  funext k
  simp only [SigmaKittiwake.segment,Nat.add_assoc]

lemma first_part (X : ℕ → Point L t) (l : i≤ n) :
    cost X i≤ cost X n := by
  conv_rhs => rw [←Nat.add_sub_of_le l]
  rw [combine]
  exact Nat.le_mul_of_pos_right _ (cost_pos _ _)

lemma later_part (X : ℕ → Point L t) (l : i+j≤ n) : cost (tailAt X i) j≤ cost X n := by
  apply le_trans _ (first_part X l)
  rw [combine]
  exact Nat.le_mul_of_pos_left _ (cost_pos _ _)

def factor := (allowance (scaleCap 1)).toNat

lemma factor_pos : 0< factor := by
  have h : 0< scaleCap 1 := cap_one
  have v : 0<allowance (scaleCap 1) := by unfold allowance;positivity
  unfold factor
  omega

lemma normalize (c : ℕ) : (factor:ℤ)*(c:ℤ)^28560=allowance (scaleCap c) := by
  have h : 0< scaleCap 1 := cap_one
  unfold factor
  rw [Int.toNat_of_nonneg (show 0≤ allowance (scaleCap 1) by unfold allowance;positivity),
    cap_power (c:ℤ)]
  unfold allowance
  rw [mul_pow,←pow_mul,←mul_assoc]

theorem tail (w : Path X (n+1)) (hn : 5≤ n) :
    cost (tailAt X 5) (n-5)≤ factor * (cost X 5)^28560 := by
  obtain ⟨i,u,v,⟨q⟩⟩ := seven (X:=X) (fun j h => w j (by omega))
  have m := q.slice.control (translate w (i:=i) (k:=n-i+1) (by omega)) (by omega)
  rw [←normalize] at m
  have a : cost (tailAt X i) (n-i)≤ factor * (cost X 5)^28560 := by exact_mod_cast m
  have b := later_part (tailAt X i) (i:=5-i) (j:=n-5) (n:=n-i) (by omega)
  rw [dates,Nat.add_sub_of_le (show i≤5 by omega)] at b
  exact b.trans a

#print axioms dates
#print axioms first_part
#print axioms later_part
#print axioms factor
#print axioms factor_pos
#print axioms normalize
#print axioms tail
end
end SigmaLoft

/- Two divisibility bounds on the ratio of consecutive slopes. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}

lemma ratio (w : Contact c d b s x y a z u v) (e : u*E=A*d^2) (pa : 0< A) (pe : 0< E) :
    d∣c*E := by
  apply SigmaGannet.from_primes w.right
  intro p hp
  apply Deep.of_le
  rw [padicValInt.mul w.left pe.ne']
  rcases lt_or_ge (padicValInt p c) (padicValInt p d) with l|l
  · have q := congrArg (padicValInt p) e
    rw [padicValInt.mul w.nonzero.1 pe.ne',padicValInt.mul pa.ne' (pow_ne_zero 2 w.right),
      order_pow w.right,w.norm_order l] at q
    omega
  omega

lemma Ticket.scaled (q : Ticket X i B) (w : Path X K) (l : i< K) :
    C (X (i+1))∣C (X i)*q.E ∧ C (X i)^4 ∣ L*(q.A*q.E^2*q.D)^4 := by
  obtain ⟨⟨_,k⟩,_⟩ := SigmaGannet.edge w l
  have s := SigmaKittiwake.payment k (height (X i).site) q.eq q.pa q.pe
  have v : C (X i) ∣ C (X (i+1))*q.E*q.D := by
    apply SigmaGannet.from_primes k.left
    intro p hp
    apply Deep.of_le
    rw [padicValInt.mul (mul_ne_zero k.right q.pe.ne') q.pd.ne',padicValInt.mul k.right q.pe.ne']
    exact q.pr p
  refine ⟨ratio k q.eq q.pa q.pe,?_⟩
  apply (pow_dvd_pow_of_dvd v 4).trans
  obtain ⟨j,hj⟩ := s
  refine ⟨j*q.A^2*q.E^3,?_⟩
  linear_combination q.A^2*q.E^7*q.D^4*hj

lemma Ticket.label (q : Ticket X i B) (w : Path X K) (l : i+2≤ K) :
    ∃ J : ℤ, L*(q.A*q.E^2*q.D)^4=C (X i)^4*J ∧
      |J|≤(64+2*q.E^2)*(q.A*q.E^2*q.D)^4 := by
  obtain ⟨d,J,r⟩ := q.scaled w (by omega)
  have m : |C (X (i+1))|≤|C (X i)*q.E| := by
    have h : C (X i)≠0 := (X i).site.nz
    exact Int.le_of_dvd (abs_pos.mpr (mul_ne_zero h q.pe.ne'))
      ((dvd_abs _ _).mpr ((abs_dvd _ _).mpr d))
  have f := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs,sq_abs,mul_pow] at f
  have h : |L| ≤ (64+2*q.E^2)*C (X i)^4 := by
    apply (size w l).trans
    nlinarith only [mul_le_mul_of_nonneg_right f (sq_nonneg (C (X i)))]
  refine ⟨J,r,?_⟩
  apply le_of_mul_le_mul_left _ (show 0< C (X i)^4 by have n : C (X i)≠0 := (X i).site.nz; positivity)
  have t := congrArg abs r
  rw [abs_mul,abs_mul _ J,abs_of_nonneg (show 0≤(q.A*q.E^2*q.D)^4 by positivity),
    abs_of_nonneg (show 0≤C (X i)^4 by positivity)] at t
  rw [←t]
  convert mul_le_mul_of_nonneg_right h (show 0≤(q.A*q.E^2*q.D)^4 by positivity) using 1
  ring

#print axioms ratio
#print axioms Ticket.scaled
#print axioms Ticket.label
end
end SigmaLoft

/- Represent the normalized chart by a bounded integer tuple and a sign. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

lemma evaluation (w : Path X K) (l : i< K) :
    SigmaQuartic.Contact (chart (X i).F) ((gap X i:ℚ)/(C (X (i+1)):ℚ)) := by
  let x := (X i).site
  let y := (X (i+1)).site
  let z := -(y.q:ℚ)/(y.c:ℚ)
  have dy : (y.c:ℚ)≠0 := by exact_mod_cast y.nz
  have h : (X (i+1)).F.1.eval ((t:ℚ)+z)=0 := by
    rw [SigmaHazel.line y.model.base y.degree.linear y.record.1]
    change (y.c:ℚ)*z+y.q=0
    unfold z
    field_simp
    ring
  have a : (X i).F.1.eval ((t:ℚ)+z)=(gap X i:ℚ)/(C (X (i+1)):ℚ) := by
    rw [SigmaHazel.line x.model.base x.degree.linear x.record.1]
    change (x.c:ℚ)*z+x.q=(((y.c*(x.q:ℤ)-x.c*(y.q:ℤ)):ℤ):ℚ)/(y.c:ℚ)
    push_cast
    unfold z
    field_simp
    ring
  exact ⟨_,x.degree.step (w i l),a ▸ x.degree.root h⟩

lemma Ticket.read (q : Ticket X i B) (w : Path X K) (l : i+2≤ K) :
    ∃ J : ℤ, |J|≤(64+2*q.E^2)*(q.A*q.E^2*q.D)^4 ∧
      ∃ b : Bool, chart (X i).F = SigmaQuartic.read J
        (q.A*q.E^2*q.D,q.E,q.A*q.E,b) := by
  obtain ⟨J,e,m⟩ := q.label w l
  let x := (X i).site
  let d := C (X (i+1))
  have hd : (d:ℚ)≠0 := by exact_mod_cast (X (i+1)).site.nz
  have c : (C (X i):ℚ)≠0 := by exact_mod_cast x.nz
  let z := (gap X i:ℚ)/(d:ℚ)
  let t₀ := decide (0≤2*z+1)
  have h : Encodes J (q.A*q.E^2*q.D,q.E,q.A*q.E,t₀) (chart (X i).F) := by
    have u := q.pa
    have v := q.pe
    have y := q.pd
    refine ⟨x.degree.degree, (show q.A*q.E^2*q.D ≠ 0 by positivity),v.ne',?_,
      z,evaluation w (by omega),?_,rfl⟩
    · apply mul_left_cancel₀ (pow_ne_zero 4 c)
      have b : (chart (X i).F).leadingCoeff*(C (X i):ℚ)^4=L := x.degree.lc x.model
      change (C (X i):ℚ)^4*((chart (X i).F).leadingCoeff*((q.A*q.E^2*q.D:ℤ):ℚ)^4)=_
      rw [←mul_assoc,mul_comm _ (chart (X i).F).leadingCoeff,b]
      exact_mod_cast e
    · have h₁ := congrArg (Int.castRingHom ℚ) q.eq
      change (((((gap X i)^2+gap X i*d+d^2)*q.E:ℤ)):ℚ) = ((q.A*d^2:ℤ):ℚ) at h₁
      push_cast at h₁
      change (q.E:ℚ)^2*(z^2+z+1)=((q.A*q.E:ℤ):ℚ)
      unfold z
      push_cast
      field_simp
      linear_combination h₁
  refine ⟨J,m,t₀,?_⟩
  unfold SigmaQuartic.read
  split
  · exact SigmaQuartic.unique h (Exists.choose_spec _)
  · rename_i hm
    exact False.elim (hm ⟨_,h⟩)

#print axioms evaluation
#print axioms Ticket.read
end
end SigmaLoft

/- A common finite set of quadratic charts for each fixed bound on the variation. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

def menu (B : ℤ) : Finset (Polynomial ℚ) :=
  (Icc 1 B).biUnion fun A => (Icc 1 B).biUnion fun E =>
    (Icc 1 (5*B^3)).biUnion fun D =>
      let b := (64+2*E^2)*(A*E^2*D)^4
      (Icc (-b) b).biUnion fun J => univ.image fun s : Bool =>
        SigmaQuartic.read J (A*E^2*D,E,A*E,s)

lemma Ticket.member (q : Ticket X i B) (w : Path X K) (l : i+2≤ K) :
    chart (X i).F ∈ menu B := by
  obtain ⟨J,h,s,e⟩ := q.read w l
  rw [menu]
  refine mem_biUnion.mpr ⟨q.A,mem_Icc.mpr ⟨q.pa,q.boundA⟩,mem_biUnion.mpr
    ⟨q.E,mem_Icc.mpr ⟨q.pe,q.boundE⟩,mem_biUnion.mpr ⟨q.D,mem_Icc.mpr ⟨q.pd,q.boundD⟩,
      mem_biUnion.mpr ⟨J,mem_Icc.mpr (abs_le.mp h),mem_image.mpr ⟨s,mem_univ _,e.symm⟩⟩⟩⟩⟩

def charts (k : ℕ) : Finset (Polynomial ℚ) :=
  (range (k+1)).biUnion fun z => menu (scaleCap z)

lemma listed {P : Polynomial ℚ} {z : ℕ} (h : z≤k)
    (w : P∈menu (scaleCap z)) : P∈charts k := by
  unfold charts
  rw [mem_biUnion]
  exact ⟨z,mem_range.mpr (Nat.lt_succ_of_le h),w⟩

lemma pick {a : ℕ} (w : Path X 6) (e : a≤k)
    (d : ∃ j, 3≤j ∧ j≤4 ∧ Nonempty (Ticket X j (scaleCap a))) :
    ∃ j, 3≤j ∧ j≤4 ∧ chart (X j).F ∈ charts k := by
  obtain ⟨j,l,h,⟨q⟩⟩ := d
  exact ⟨j,l,h,listed e (q.member w (Nat.add_le_add_right h 2))⟩

lemma hit0 (w : Path X 6) (e : cost X 5 ≤ k) :
    ∃ j, 3≤j ∧ j≤4 ∧ chart (X j).F ∈ charts k := pick w e (seven w)

theorem hit (w : Path X (n+1)) (e : cost X n ≤ k) (l : i+5≤ n) :
    ∃ j, i+3≤ j ∧ j≤ i+4 ∧ chart (X j).F ∈ charts k := by
  have u := translate w (i:=i) (k:=6) (by omega)
  obtain ⟨j,a,b,hh⟩ := hit0 u ((later_part X l).trans e)
  exact ⟨i+j,by omega,by omega,hh⟩

lemma distinct (w : Path X K) (l : i< j) (u : j≤ K) :
    chart (X i).F ≠ chart (X j).F := by
  have s (m : ℕ) (v : m< K) := SigmaQuartic.before (X m).site.degree (X (m+1)).site.degree
    (w m v) (X m).site.record (X (m+1)).site.record (X m).site.large
  have p : SigmaTurning.Before (chart (X i).F) (chart (X j).F) := by
    induction j, l using Nat.le_induction with
    | base => exact s i (by omega)
    | succ a ha ih => exact (ih (by omega)).trans (s a u)
  intro r
  rw [r] at p
  exact p.irrefl

#print axioms menu
#print axioms Ticket.member
#print axioms charts
#print axioms listed
#print axioms pick
#print axioms hit0
#print axioms hit
#print axioms distinct
end
end SigmaLoft

/- Bounded total variation allows only finitely many seven-row intervals, uniformly in the leading coefficient. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

theorem bounded (w : Path X (n+1)) (e : cost X n ≤ k) :
    n < 5*((charts k).card+1) := by
  by_contra! h
  let T := Fin ((charts k).card+1)
  have each (s : T) : ∃ j, 5*s.val+3≤ j ∧ j≤5*s.val+4 ∧ chart (X j).F ∈ charts k := by
    have l := s.isLt
    exact hit w e (by omega)
  choose j hj hg he using each
  let f : T → ↥(charts k) := fun s => ⟨_,he s⟩
  have order (x y : T) (l : x.val< y.val) : f x ≠ f y := by
    have b := y.isLt
    have p := hg x
    have q := hg y
    have r := hj y
    intro a
    exact distinct w (i:=j x) (j:=j y) (by omega) (by omega) (congrArg Subtype.val a)
  have inj : Function.Injective f := by
    intro x y hx
    rcases lt_trichotomy x.val y.val with a|a|a
    · exact (order x y a hx).elim
    · exact Fin.ext a
    · exact (order y x a hx.symm).elim
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_fin] at c
  omega

lemma block (X : ℕ → Point L t) (r : ℕ) (hr : 0< r) (l : 5*r≤ n) :
    ∃ i< r, cost (tailAt X (5*i)) 5 ^ r ≤ cost X n := by
  let f := fun i => cost (tailAt X (5*i)) 5
  obtain ⟨i,d,a⟩ := exists_min_image (range r) f ⟨0,mem_range.mpr hr⟩
  have m (k : ℕ) (u : k≤r) : f i^k ≤ ∏ j ∈ range k, f j := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ,pow_succ]; exact Nat.mul_le_mul (ih (by omega)) (a _ (mem_range.mpr u))
  refine ⟨i,mem_range.mp d,(m r le_rfl).trans ?_⟩
  unfold f
  rw [SigmaKittiwake.split]
  exact first_part X l

#print axioms bounded
#print axioms block
end
end SigmaLoft

/- A fixed number of rows suffices to take a square root of the remaining variation. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

def stride : ℕ := 5*114240

lemma root {F : ℕ} (x y : ℕ) (h : F^2≤ y) (b : x^114240 ≤ y^2) :
    F*x^28560 ≤ y := by
  have m : (x^28560)^2 ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
    rw [←pow_mul,←pow_mul,show (28560:ℕ)*(2*2)=114240 by decide]
    exact b
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (Nat.zero_le _)
  rw [mul_pow,pow_two y]
  exact Nat.mul_le_mul h m

theorem halve {y : ℕ} (w : Path X (n+1)) (h : stride≤ n) (e : factor^2≤ y)
    (b : cost X n ≤ y^2) :
    cost (tailAt X stride) (n-stride) ≤ y := by
  obtain ⟨i,u,v⟩ := block X 114240 (by decide) h
  have f : 5*i+5 ≤ stride := by unfold stride;omega
  have l := translate w (i:=5*i) (k:=n-5*i+1) (by omega)
  have s := (tail l (by omega)).trans (root _ _ e (v.trans b))
  rw [dates] at s
  apply le_trans _ s
  have t := later_part (tailAt X (5*i+5)) (i:=stride-(5*i+5)) (j:=n-stride)
    (n:=n-5*i-5) (by omega)
  rw [dates,Nat.add_sub_of_le f] at t
  exact t

#print axioms stride
#print axioms root
#print axioms halve

end
end SigmaLoft

/- Uniform bounds on the scale of two iterated logarithms. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

def overhead (y : ℕ) := 5*((charts y).card+1)

lemma end_step {a b c d : ℕ} (u : b≤a) (z : a-b≤c+b*d) :
    a≤c+b*(d+1) := by rw [Nat.mul_succ];omega

theorem induction_bound {y : ℕ} (hy : 2≤ y) (hf : factor^2≤ y)
    (w : Path X (n+1)) (b : cost X n ≤ y^(2^k)) :
    n ≤ overhead y + stride*k := by
  induction k generalizing X n with
  | zero =>
    rw [pow_zero,pow_one] at b
    rw [Nat.mul_zero,Nat.add_zero]
    exact (bounded w b).le
  | succ k ih =>
    rw [pow_succ (2:ℕ) k,pow_mul] at b
    rcases le_or_gt stride n with d|d
    · have e : factor^2≤ y^(2^k) :=
        hf.trans (le_self_pow₀ (Nat.le_trans (by decide : 1≤2) hy) (by positivity))
      have r : stride+(n-stride+1)≤n+1 := by rw [←Nat.add_assoc,Nat.add_sub_of_le d]
      exact end_step d (ih (translate w r) (halve w d e b))
    rw [Nat.mul_succ]
    exact d.le.trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

#print axioms overhead
#print axioms end_step
#print axioms induction_bound
end
end SigmaLoft

/- An absolute double-logarithmic length bound for integral quartic paths. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

lemma spend (w : Path X (n+1)) : cost X n≤ L.natAbs := by
  have e : L≠0 := by
    have x := (X 0).site
    rw [←height x]
    exact mul_ne_zero (SigmaHazel.leading x.model.cofactor (by rw [x.degree.two];decide))
      (pow_ne_zero 2 x.nz)
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr e) w.budget

lemma raise {a b c : ℕ} (h : a≤b+c) : a+1≤b+1+c := by omega

lemma ceiling {y : ℕ} (d : 2≤ y) (e : factor^2≤ y)
    (w : Path X K) (b : L.natAbs ≤ 2^(2^k)) :
    K ≤ (overhead y+1)+stride*k := by
  cases K with
  | zero => exact Nat.zero_le _
  | succ n =>
    have t := induction_bound d e w (k:=k) ((spend w).trans (b.trans (Nat.pow_le_pow_left d _)))
    exact raise t

#print axioms spend
#print axioms raise
#print axioms ceiling

end
end SigmaLoft

/- An explicit coefficient for a uniform length theorem in the two binary ceiling logarithms. -/

namespace SigmaLoft
noncomputable section
open SigmaPetrel (Point C Path level overlap)
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaFern (h height record total linear)
open SigmaHazel (Contact Deep order_pow)
open Finset
open scoped Classical
variable {L : ℤ} {K i j k t p : ℕ} {X : ℕ → Point L t}
variable {f g l : Frame}
open SigmaGannet (cost cost_pos move radius multiplier form axis)
open SigmaKittiwake (translate combine)
local notation "tailAt" => SigmaKittiwake.segment
open SigmaFulmar (System Small cap)
variable {n : ℕ} {a b c d r M m s z u v x y A E B H R S D : ℤ}
open SigmaQuartic (chart Encodes)
open SigmaGannet (gap)

lemma bigger (z : ℕ) : ∃ y : ℕ, 2≤ y ∧ z^2≤ y :=
  ⟨z^2+2,Nat.le_add_left _ _,Nat.le_add_right _ _⟩

lemma scale_bound {z : ℕ} (e : L.natAbs≤ z) :
    L.natAbs≤2^(2^Nat.clog 2 (Nat.clog 2 z)) :=
  e.trans ((Nat.le_pow_clog (by decide : 1<(2:ℕ)) z).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide : 1<(2:ℕ)) _)))

theorem uniform : ∃ J : ℕ, ∀ {L : ℤ} {t K z : ℕ} {X : ℕ → Point L t},
    Path X K → L.natAbs ≤ z → K ≤ J + stride * Nat.clog 2 (Nat.clog 2 z) := by
  obtain ⟨y,d,e⟩ := bigger factor
  refine ⟨overhead y + 1,?_⟩
  intro L t K z X w l
  exact ceiling d e w (scale_bound l)

#print axioms bigger
#print axioms scale_bound
#print axioms uniform
end
end SigmaLoft
