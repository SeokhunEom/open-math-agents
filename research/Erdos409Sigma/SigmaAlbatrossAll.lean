import SigmaRedpollAll

/-! Subpower real bounds and uniform balance along a long integral quartic path. -/

/- A large or a small contact weight is detected by the constant or linear coefficient of the next quadratic. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

lemma detect (h : 1 ≤ H) (p : 0 < U) (s : 4*D=Z^2+3)
    (k : 0 ≤ K → K^2 ≤ H*U) (l : L^4 ≤ H*U^3*D^2)
    (e : K*D=(U-3)*D+3) (r : L=Z*(U-1)) :
    U ≤ 6*H ∧ 1 ≤ 64*H*U := by
  have d : 0 < D := by nlinarith [sq_nonneg Z]
  constructor
  · by_cases a : U≤6
    · linarith
    have q : U/2≤ K := by
      apply le_of_mul_le_mul_right _ d
      nlinarith
    have n := pow_le_pow_left₀ (by positivity) q 2
    apply le_of_mul_le_mul_right _ p
    nlinarith [k (by linarith),mul_nonneg (show 0≤ H by linarith) p.le]
  by_cases a : 1/2≤ U
  · nlinarith
  rcases le_or_gt (D/2) (Z^2) with y|y
  · have z : D/8 ≤ L^2 := by
      rw [r,mul_pow]
      calc
        _ = D/2*(1/4) := by ring
        _ ≤ _ := mul_le_mul y (by nlinarith) (by norm_num) (sq_nonneg Z)
    have v : 1 ≤ 64*H*U^3 := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos d)
      nlinarith only [l,pow_le_pow_left₀ (by positivity) z 2]
    have b : U^3 ≤ U := by nlinarith [mul_nonneg (sq_nonneg U) (show 0≤1-U by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left b (show 0≤ H by linarith)]
  have q : 1/2 ≤ K := by
    apply le_of_mul_le_mul_right _ d
    nlinarith
  nlinarith [k (by linarith)]

#print axioms detect
end
end SigmaAlbatross

/- Carry a one-sided bound for the constant coefficient and a fourth-power bound for the linear coefficient backwards. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

lemma fourth (x y : ℚ) : (x-y)^4 ≤ 8*(x^4+y^4) := by
  have a : (x-y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x+y)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) a 2,sq_nonneg (x^2-y^2)]

lemma past (h : 1 ≤ H) (p : 0 < U) (s : D=W^2+W+1) (z : Z=2*W+1)
    (up : U ≤ 6*H) (lo : 1 ≤ 64*H*U)
    (k : K*D=W^2*U+W*Z+D-D^2)
    (l : L=R-(4*W+1)*U) (r : R^4 ≤ H*U^3*D^2) :
    (0 ≤ K → K^2 ≤ 50000*H*U) ∧ L^4 ≤ 50000*H*U^3*D^2 := by
  have d : 0 < D := by nlinarith [sq_nonneg (2*W+1)]
  have h₀ : 0 < H := by linarith
  constructor
  · intro t
    have q : K ≤ 2*U+4 := by
      apply le_of_mul_le_mul_right _ d
      have a : W^2≤2*D := by nlinarith [sq_nonneg (W+1)]
      have b : W*Z≤3*D := by rw [z];nlinarith [sq_nonneg (W+1)]
      nlinarith only [k,b,mul_le_mul_of_nonneg_right a p.le,sq_nonneg D]
    nlinarith only [pow_le_pow_left₀ t q 2,mul_le_mul_of_nonneg_right up p.le,
      mul_le_mul_of_nonneg_right h p.le,lo,mul_pos h₀ p]
  have a : (4*W+1)^2≤32*D := by nlinarith [sq_nonneg (4*W+3)]
  have f : (4*W+1)^4 ≤ 1024*D^2 := by
    nlinarith only [pow_le_pow_left₀ (sq_nonneg _) a 2]
  rw [l]
  refine (fourth R _).trans ?_
  rw [mul_pow]
  have b : (4*W+1)^4*U^4 ≤ 6144*H*U^3*D^2 := by
    rw [pow_succ U 3]
    nlinarith only [mul_le_mul f (mul_le_mul_of_nonneg_left up (pow_nonneg p.le 3))
      (by positivity) (by positivity)]
  linarith only [r,b,show 0≤R^4 by positivity]

#print axioms fourth
#print axioms past
end
end SigmaAlbatross

/- The output bounds do not depend on the affine scale of the bases. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

structure Budget (H B L K : ℚ) : Prop where
  height : 1≤ H
  constant : 0≤ K → K^2≤ H*B
  slope : L^4 ≤ H*B^3

lemma stretch (a : Budget H B L K) (p : M≠0) :
    Budget H (B*M^4) (L*M^3) (K*M^2) := by
  refine ⟨a.height,fun t => ?_,?_⟩
  · have y := nonneg_of_mul_nonneg_left t (sq_pos_of_ne_zero p)
    nlinarith only [mul_le_mul_of_nonneg_right (a.constant y) (show 0≤ M^4 by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right a.slope (show 0≤ M^12 by positivity)]

lemma to_weight (a : Budget H B L K) (p : 0< D) (u : U=B*D^2) :
    (0≤ K*D → (K*D)^2≤ H*U) ∧ (L*D^2)^4 ≤ H*U^3*D^2 := by
  rw [u]
  refine ⟨fun t => ?_,?_⟩
  · have y := nonneg_of_mul_nonneg_left t p
    nlinarith only [mul_le_mul_of_nonneg_right (a.constant y) (sq_nonneg D)]
  nlinarith only [mul_le_mul_of_nonneg_right a.slope (show 0≤ D^8 by positivity)]

lemma of_weight (h : 1≤ H) (p : 0< D) (u : U=B*D^2)
    (a : 0≤ K*D → (K*D)^2≤ H*U) (s : (L*D^2)^4 ≤ H*U^3*D^2) :
    Budget H B L K := by
  rw [u] at a s
  refine ⟨h,fun k => ?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    nlinarith only [a (mul_nonneg k p.le)]
  apply le_of_mul_le_mul_right _ (pow_pos p 8)
  nlinarith only [s]

#print axioms stretch
#print axioms to_weight
#print axioms of_weight
end
end SigmaAlbatross

/- The exact norm and derivative equations control the backwards loss by a fixed factor. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

structure Link (B L K V R S M W D U : ℚ) : Prop where
  pos : 0< B
  nz : M≠0
  norm : D=W^2+W+1
  mass : U=B*D^2
  lead : B=V*M^4
  axis : L*D^2=R*M^3*D^2-(4*W+1)*U
  left : K*D*D=W^2*U+W*(2*W+1)+D-D^2
  right : S*M^2*D*D=(U-3)*D+3
  slope : R*M^3*D^2=(2*W+1)*(U-1)

lemma Link.positive (h : Link B L K V R S M W D U) : 0< D ∧ 0< U := by
  have a : 0< D := by nlinarith only [h.norm,sq_nonneg (2*W+1)]
  exact ⟨a,h.mass.symm ▸ mul_pos h.pos (sq_pos_of_pos a)⟩

lemma output_constant (w : Link B L K V R S M W D U) (h : 1≤ H)
    (a : U≤6*H) (b : 1≤64*H*U) : S^2≤ 2000*H*V := by
  obtain ⟨d,p⟩ := w.positive
  have t : 3≤4*D := by nlinarith only [w.norm,sq_nonneg (2*W+1)]
  have i : |S*M^2*D|≤ U+3 := by
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_right _ d <;>
      nlinarith only [w.right,mul_pos p d,t,d]
  have q := pow_le_pow_left₀ (abs_nonneg _) i 2
  rw [sq_abs] at q
  have q' : (S*M^2*D)^2≤2000*H*U := by
    nlinarith only [q,mul_le_mul_of_nonneg_right a p.le,
      mul_le_mul_of_nonneg_right h p.le,b]
  rw [w.mass,w.lead] at q'
  apply le_of_mul_le_mul_right _ (mul_pos (show 0< M^4 from by have := w.nz;positivity)
    (sq_pos_of_pos d))
  nlinarith only [q']

theorem backward (w : Link B L K V R S M W D U) (g : Budget H V R S) :
    Budget (50000*H) B L K ∧ U≤6*H ∧ 1≤64*H*U ∧ S^2≤ 2000*H*V := by
  obtain ⟨d,p⟩ := w.positive
  have j := stretch g w.nz
  rw [←w.lead] at j
  obtain ⟨k,l⟩ := to_weight j d w.mass
  have h := g.height
  obtain ⟨a,b⟩ := detect h p (by nlinarith only [w.norm] : 4*D=(2*W+1)^2+3)
    k l w.right w.slope
  have u := past h p w.norm rfl a b w.left w.axis l
  refine ⟨of_weight (by linarith) d w.mass u.1 u.2,a,b,?_⟩
  exact output_constant w h a b

#print axioms Link.positive
#print axioms output_constant
#print axioms backward
end
end SigmaAlbatross

/- Extract the contact identities from the quartic polynomial equation by finite differences. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

lemma compare (a : ∀ t : ℚ,(B*t^2+L*t+K)*(t^2+Z*t+D)-1=
    (V*(M*t)^2+R*(M*t)+S)*(M*t)^2) :
    K*D=1 ∧ L*D^2= -Z ∧ S*M^2=B*D+L*Z+K ∧ R*M^3=B*Z+L ∧ B=V*M^4 := by
  have p : K*D=1 := by simpa only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,zero_mul,add_zero,zero_add,sub_eq_zero] using a 0
  refine ⟨p,?_,?_,?_,?_⟩
  · have t : L*D+K*Z=0 := by
      linear_combination (2/3)*a 1 - (2/3)*a (-1) - (1/12)*a 2 + (1/12)*a (-2)
    linear_combination D*t-Z*p
  · linear_combination -(2/3)*a 1 - (2/3)*a (-1) + (1/24)*a 2 + (1/24)*a (-2) + (5/4)*p
  · linear_combination (1/6)*a 1 - (1/6)*a (-1) - (1/12)*a 2 + (1/12)*a (-2)
  linear_combination -(1/6)*a 1 - (1/6)*a (-1) + (1/24)*a 2 + (1/24)*a (-2) + (1/4)*p

lemma extract (p : 0< B) (n : M≠0) (s : D=W^2+W+1)
    (a : ∀ t : ℚ,(B*(W+t)^2+L*(W+t)+K+1)*SigmaLoft.phi (W+t)-1=
      (V*(M*t)^2+R*(M*t)+S)*(M*t)^2) : Link B L K V R S M W D (B*D^2) := by
  have h := compare (B:=B) (L:=2*W*B+L) (K:=B*W^2+L*W+K+1) (Z:=2*W+1)
    (D:=D) (V:=V) (M:=M) (R:=R) (S:=S) (fun t => by
      rw [s]
      unfold SigmaLoft.phi at a
      linear_combination a t)
  obtain ⟨u,w,k,l,j⟩ := h
  refine ⟨p,n,s,rfl,j,?_,?_,?_,?_⟩
  · linear_combination -D^2*l
  · linear_combination D*u-W*w
  · linear_combination D^2*k+(2*W+1)*w+D*u+4*s
  linear_combination D^2*l+w

#print axioms compare
#print axioms extract
end
end SigmaAlbatross

/- An estimate in both directions for the leading coefficient follows once the constant term is also bounded from below. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

lemma contact_bound (w : Link B L K V R S M W D U) (g : Budget H V R S)
    (f : K^2 ≤ H*B) : D ≤ 20*H ∧ B≤24*H ∧ 1≤25600*H^3*B := by
  obtain ⟨_,a,b,_⟩ := backward w g
  have h := g.height
  have n := w.norm
  obtain ⟨d,p⟩ := w.positive
  have c : (K*D)^2≤6*H^2 := by
    calc
      _ ≤ H*U := by rw [w.mass];nlinarith only [mul_le_mul_of_nonneg_right f (sq_nonneg D)]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left a (by linarith : 0≤ H)]
  have y : -3*H≤ K*D := by nlinarith [sq_nonneg (K*D+3*H)]
  have u : W^2≤2*D := by nlinarith [sq_nonneg (W+1)]
  have v : W*(2*W+1)≤3*D := by nlinarith [sq_nonneg (W+1)]
  have i : D≤20*H := by
    apply le_of_mul_le_mul_right _ d
    nlinarith only [w.left,v,mul_le_mul_of_nonneg_right u p.le,
      mul_le_mul_of_nonneg_right a d.le,mul_le_mul_of_nonneg_right y d.le,
      mul_le_mul_of_nonneg_right h d.le,d]
  have z : 1≤2*D := by nlinarith [sq_nonneg (2*W+1)]
  refine ⟨i,?_,?_⟩
  · nlinarith only [a,w.mass,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one z 2) w.pos.le]
  rw [w.mass] at b
  nlinarith only [b,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le i 2)
    (mul_nonneg (by linarith : 0≤ H) w.pos.le)]

lemma output_slope (w : Link B L K V R S M W D U) (h : 1≤ H)
    (a : U≤ H) (b : 1≤ H*U) : (R*M^3*D^2)^4 ≤ (16*H^3)*U^3*D^2 := by
  obtain ⟨_,p⟩ := w.positive
  have j := w.norm
  have h₀ : 0< H := by linarith
  have h₁ : H≤ H^3 := by nlinarith [mul_nonneg h₀.le (show 0≤ H^2-1 by nlinarith)]
  have r : (R*M^3*D^2)^4 ≤ (16*H^3)*U^3*D^2 := by
    rw [w.slope,mul_pow]
    have g : (2*W+1)^4 ≤ 16*D^2 := by
      nlinarith only [pow_le_pow_left₀ (sq_nonneg (2*W+1))
        (show (2*W+1)^2≤4*D by nlinarith) 2]
    have u : (U-1)^4≤ H^3*U^3 := by
      rcases le_total U 1 with l|l
      · refine le_trans ?_ (show 1≤ H^3*U^3 by simpa [mul_pow] using pow_le_pow_left₀ zero_le_one b 3)
        have := pow_le_pow_left₀ (sub_nonneg.mpr l) (show 1-U≤1 by linarith) 4
        nlinarith only [this]
      have y := pow_le_pow_left₀ (sub_nonneg.mpr l) (show U-1≤ U by linarith) 4
      nlinarith only [y,mul_le_mul_of_nonneg_right (a.trans h₁) (show 0≤ U^3 by positivity)]
    nlinarith only [mul_le_mul g u (by positivity) (by positivity)]
  exact r

lemma end_budget (w : Link B L K V R S M W D U) (h : 1≤ H) (a : U≤ H) (b : 1≤ H*U) :
    Budget (50000*(16*H^3)) B L K := by
  obtain ⟨d,p⟩ := w.positive
  have j := w.norm
  have h₀ : 0< H := by linarith
  have h₁ : H≤ H^3 := by nlinarith [mul_nonneg h₀.le (show 0≤ H^2-1 by nlinarith)]
  have r := output_slope w h a b
  have q := past (show 1≤16*H^3 by linarith) p j (Z:=2*W+1) rfl (by linarith)
    (by nlinarith only [b,mul_le_mul_of_nonneg_right h₁ p.le]) w.left w.axis r
  have l := of_weight (by linarith) d w.mass q.1 q.2
  exact l

#print axioms contact_bound
#print axioms output_slope
#print axioms end_budget
end
end SigmaAlbatross

/- Use the prime base as the coordinate, so the input and output contact weights are independent of the common scale. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}

def lead (x : Point L t) := (h x.site:ℚ)/(C x:ℚ)^2

def first (x : Point L t) :=
  (linear x.site:ℚ)/(C x:ℚ)-2*lead x*x.site.q

def last (x : Point L t) :=
  (x.site.a:ℚ)-(linear x.site:ℚ)/(C x:ℚ)*x.site.q+lead x*(x.site.q:ℚ)^2

def slope (X : ℕ → Point L t) (i : ℕ) := (C (X (i+1)):ℚ)/(C (X i):ℚ)
def touch (X : ℕ → Point L t) (i : ℕ) := (gap X i:ℚ)/(C (X (i+1)):ℚ)
def norm (X : ℕ → Point L t) (i : ℕ) := (radius X i:ℚ)/(C (X (i+1)):ℚ)^2
def weight (X : ℕ → Point L t) (i : ℕ) := lead (X i)*norm X i^2

lemma nonzero (x : Point L t) : (C x:ℚ)≠0 := by exact_mod_cast x.site.nz

lemma scaled (x : Point L t) : lead x*(C x:ℚ)^4=L := by
  have a : (h x.site:ℚ)*(C x:ℚ)^2=L := by exact_mod_cast height x.site
  unfold lead
  have e := nonzero x
  rw [←a]
  field_simp

lemma coord (x : Point L t) (u : ℚ) :
    lead x*(x.site.q+(C x:ℚ)*u)^2+first x*(x.site.q+(C x:ℚ)*u)+last x=
      (h x.site:ℚ)*u^2+linear x.site*u+x.site.a := by
  unfold first last lead
  have e := nonzero x
  field_simp
  ring

lemma link (p : 0< L) (w : Path X k) (e : i< k) :
    Link (lead (X i)) (first (X i)) (last (X i))
      (lead (X (i+1))) (first (X (i+1))) (last (X (i+1)))
      (slope X i) (touch X i) (norm X i) (weight X i) := by
  have x := nonzero (X i)
  have y := nonzero (X (i+1))
  have a : 0< lead (X i) := pos_of_mul_pos_left ((scaled (X i)).symm ▸ (by exact_mod_cast p :
    (0:ℚ)< L) : 0< lead (X i)*(C (X i):ℚ)^4) (by positivity)
  apply extract a (show slope X i≠0 from div_ne_zero y x)
  · unfold norm touch radius
    push_cast
    field_simp
  intro z
  let u := z/(C (X i):ℚ)-(X (i+1)).site.q/(C (X (i+1)):ℚ)
  have b : touch X i+z=(X i).site.q+(C (X i):ℚ)*u := by
    unfold touch gap u
    push_cast
    field_simp
    ring
  have d : slope X i*z=(X (i+1)).site.q+(C (X (i+1)):ℚ)*u := by
    unfold slope u
    field_simp
    ring
  rw [b,d,coord,coord]
  exact SigmaLoft.identity _ _ (w i e) u

#print axioms nonzero
#print axioms scaled
#print axioms coord
#print axioms link
end
end SigmaAlbatross

/- A bound at one contact controls every preceding row, with an exponential cost depending only on the distance. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}

def amount (j : ℕ) (H : ℚ) := 50000^j*(50000*(16*H^3))

lemma lead_pos (p : 0< L) (x : Point L t) : 0< lead x :=
  pos_of_mul_pos_left ((scaled x).symm ▸ (by exact_mod_cast p : (0:ℚ)< L) :
    0< lead x*(C x:ℚ)^4) (by positivity)

lemma amount_mono (h : 1≤ H) (l : i≤ j) : amount i H ≤ amount j H := by
  have q : 0< H := by linarith
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) l) (by positivity)

lemma iterate (p : 0< L) (w : Path X k) (e : j< k) (h : 1≤ H)
    (a : weight X j ≤ H) (b : 1 ≤ H*weight X j) (l : i≤ j) :
    Budget (amount (j-i) H) (lead (X i)) (first (X i)) (last (X i)) := by
  induction l using Nat.decreasingInduction with
  | self =>
    simpa only [amount,tsub_self,pow_zero,one_mul] using end_budget (link p w e) h a b
  | of_succ i l ih =>
    have t := (backward (link (i:=i) p w (by omega)) ih).1
    rw [show amount (j-i) H=50000*amount (j-(i+1)) H by
      unfold amount
      rw [show j-i=j-(i+1)+1 by omega,pow_succ']
      ring]
    exact t

lemma uniform (p : 0< L) (w : Path X k) (e : j< k) (h : 1≤ H)
    (a : weight X j ≤ H) (b : 1 ≤ H*weight X j) (l : i≤ j) :
    Budget (amount j H) (lead (X i)) (first (X i)) (last (X i)) := by
  have q := iterate p w e h a b l
  have r := lead_pos p (X i)
  have t := amount_mono h (Nat.sub_le j i)
  exact ⟨q.height.trans t,fun v => (q.constant v).trans (mul_le_mul_of_nonneg_right t r.le),
    q.slope.trans (mul_le_mul_of_nonneg_right t (by positivity))⟩

#print axioms lead_pos
#print axioms amount_mono
#print axioms iterate
#print axioms uniform
end
end SigmaAlbatross

/- One contact at position j bounds all earlier contact weights and all interior norms and slopes. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}

lemma both (p : 0< L) (w : Path X k) (e : j< k) (h : 1≤ H)
    (a : weight X j ≤ H) (b : 1 ≤ H*weight X j) (l : i< j) :
    weight X i ≤ 6*amount j H ∧ 1 ≤ 64*amount j H*weight X i ∧
      last (X (i+1))^2 ≤ 2000*amount j H*lead (X (i+1)) :=
  (backward (link (i:=i) p w (by omega)) (uniform p w e h a b l)).2

lemma add_room {Y A Q P : ℚ} (p : 0< A) (g : Budget Y A Q P) :
    Budget (2000*Y) A Q P := by
  have y := g.height
  have q : Y≤2000*Y := by linarith
  exact ⟨y.trans q,fun v => (g.constant v).trans (mul_le_mul_of_nonneg_right q p.le),
    g.slope.trans (mul_le_mul_of_nonneg_right q (by positivity))⟩

def bound (j : ℕ) (H : ℚ) := 2000*amount j H

theorem control (p : 0< L) (w : Path X k) (e : j< k) (h : 1≤ H)
    (a : weight X j ≤ H) (b : 1 ≤ H*weight X j) (u : 0< i) (l : i< j) :
    norm X i≤20*bound j H ∧ lead (X i)≤24*bound j H ∧
      1≤25600*bound j H^3*lead (X i) := by
  cases i with
  | zero => omega
  | succ i =>
    exact contact_bound (link p w (i:=i+1) (by omega))
      (add_room (lead_pos p _) (uniform p w e h a b l))
      (both p w e h a b (i:=i) (by omega)).2.2

#print axioms both
#print axioms add_room
#print axioms control
end
end SigmaAlbatross

/- Retain the actual common factors of the coefficients in the fourth-power extraction. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

def Tail (X : ℕ → Point L t) (i k : ℕ) (G : ℤ) :=
  ∀ j, i≤ j → j≤ k → Splits G (X j)

lemma window (w : Path X (n+1)) (e : margin≤ n) :
    ∃ G M : ℤ, 0< G ∧ L=G^4*M ∧ 1000* |M| ≤ (cost X n:ℤ)^24961 ∧ Tail X 4 (n+1) G := by
  have l := SigmaRedpoll.room e
  have y : Path X 6 := fun j v => w j (by omega)
  obtain ⟨i,_,j,⟨q⟩⟩ := SigmaLoft.seven y
  have g := scale_pos q
  have a (r : ℕ) := divides (j:=r) w q (by omega)
  obtain ⟨M,f⟩ := quotient (a i le_rfl (by omega))
  have z : (0:ℤ)< cost X 5 := by exact_mod_cast cost_pos X 5
  have b : (cost X 5:ℤ) ≤ cost X n := by exact_mod_cast SigmaLoft.first_part X l
  refine ⟨_,M,g,f,?_,fun k r => a k (j.trans r)⟩
  have t := (congrArg abs f).symm.le.trans (SigmaRedpoll.cheap w q (by omega))
  rw [abs_mul,abs_of_pos (pow_pos g _),mul_comm (price _)] at t
  have u := le_of_mul_le_mul_left t (pow_pos g _)
  exact (Int.mul_le_mul_of_nonneg_left u (by decide : 0≤(1000:ℤ))).trans
    (SigmaRedpoll.small w e z b)

theorem tail (w : Path X (n+1)) (e : skip k + margin ≤ n) :
    ∃ G M : ℤ, 0< G ∧ L=G^4*M ∧ (1000* |M|)^(2^k) ≤ (cost X n:ℤ) ∧
      Tail X (skip k+4) (n+1) G := by
  have f := (Nat.le_add_right ..).trans e
  have h := translate w (i:=skip k) (k:=n-skip k+1) (by omega)
  have u : margin ≤ n-skip k := Nat.le_sub_of_add_le' e
  obtain ⟨G,M,a,l,d,c⟩ := window h u
  have p : SigmaLoft.factor^2 ≤ cost (segment X (skip k)) (n-skip k) :=
    le_of_max_le_left (SigmaRedpoll.sufficient h u).le
  have z := SigmaRedpoll.backwards_iter (k:=k+15) w f p
  have r := SigmaRedpoll.through (L:=(cost X n:ℤ)) (cost_pos ..) d (by simpa [skip] using z)
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at r
  refine ⟨G,M,a,l,r,?_⟩
  intro j s t
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show skip k ≤ j by omega)
  exact c b (by omega) (by omega)

#print axioms window
#print axioms tail
end
end SigmaAlbatross

/- The fourth-power factor constrains the real leading coefficient from both sides. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma split_base (x : Point L t) (a : 0< G) (q : L=G^4*M) (s : Splits G x)
    {c : ℤ} (b : C x=G*c) : c^2∣M := by
  obtain ⟨j,k⟩ := s.high
  have e : h x.site*C x^2=G^4*M := (height x.site).trans q
  rw [b,k] at e
  refine ⟨j,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 a.ne')
  linear_combination -e

lemma rescaled (x : Point L t) (a : 0< G) (q : L=G^4*M)
    {c : ℤ} (b : C x=G*c) : lead x*(c:ℚ)^4=M := by
  have e := (scaled x).trans (congrArg (fun i : ℤ => (i:ℚ)) q)
  rw [b] at e
  push_cast at e
  apply mul_left_cancel₀ (pow_ne_zero 4 (show (G:ℚ)≠0 by positivity))
  linear_combination e

lemma unit (x : Point L t) (a : 0< G) (m : 0< M) (q : L=G^4*M)
    (s : Splits G x) : lead x ≤ M ∧ 1≤(M:ℚ)*lead x := by
  obtain ⟨c,b⟩ := s.base
  have v := split_base x a q s b
  have e := rescaled x a q b
  have n : C x≠0 := x.site.nz
  have j : c≠0 := right_ne_zero_of_mul (b ▸ n)
  have u : (1:ℤ) ≤ c^2 := by have := sq_pos_of_ne_zero j;omega
  have h : c^2≤ M := Int.le_of_dvd m v
  have g : (1:ℚ)≤(c:ℚ)^4 := by exact_mod_cast (show (1:ℤ)≤ c^4 by nlinarith)
  have f : (c:ℚ)^4≤(M:ℚ)^2 := by exact_mod_cast (show c^4 ≤ M^2 by nlinarith)
  have p := lead_pos (by rw [q];positivity) x
  constructor
  · nlinarith only [e,mul_le_mul_of_nonneg_left g p.le]
  apply le_of_mul_le_mul_right _ (show (0:ℚ)< M by positivity)
  nlinarith only [e,mul_le_mul_of_nonneg_left f p.le]

#print axioms split_base
#print axioms rescaled
#print axioms unit
end
end SigmaAlbatross

/- The reduced common leading coefficient bounds the contact weights on the entire suffix. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma norm_top (w : Path X k) (e : i< k) (a : 0< G) (m : 0< M) (q : L=G^4*M)
    (o : Splits G (X i)) (r : Splits G (X (i+1))) : norm X i≤ M := by
  obtain ⟨⟨v,y⟩,_⟩ := SigmaGannet.edge w e
  obtain ⟨d,b⟩ := r.base
  have j : d^2≤ M := Int.le_of_dvd m (split_base _ a q r b)
  have z : G^2∣v := by
    rw [y.cofactor]
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_left o.high _)
      (by rw [sq];exact mul_dvd_mul (dvd_mul_of_dvd_left o.middle _) r.base))
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd r.base _) _)
  have t : G^2 ≤ v := Int.le_of_dvd y.bounds.1 z
  have b₀ : C (X (i+1))^2≤ G^2*M := by
    rw [b,mul_pow]
    exact mul_le_mul_of_nonneg_left j (sq_nonneg _)
  have u : radius X i ≤ M*C (X (i+1))^2 := by
    apply le_of_mul_le_mul_right _ y.bounds.1
    rw [y.product,show C (X (i+1))^4=C (X (i+1))^2*C (X (i+1))^2 by ring]
    nlinarith only [mul_le_mul_of_nonneg_right
      (b₀.trans (mul_le_mul_of_nonneg_right t m.le)) (sq_nonneg (C (X (i+1))))]
  apply (div_le_iff₀ (sq_pos_of_ne_zero (nonzero (X (i+1))))).mpr
  exact_mod_cast u

def cap (M : ℤ) := 4*(M:ℚ)^3

lemma init (w : Path X k) (e : i< k) (a : 0< G) (m : 0< M) (q : L=G^4*M)
    (o : Splits G (X i)) (r : Splits G (X (i+1))) :
    1≤ cap M ∧ weight X i≤ cap M ∧ 1≤ cap M*weight X i := by
  have j := norm_top w e a m q o r
  obtain ⟨u,v⟩ := unit _ a m q o
  have p : 0< L := q.symm ▸ mul_pos (pow_pos a _) m
  have h := (link p w e).norm
  have z : 1≤2*norm X i := by nlinarith [sq_nonneg (2*touch X i+1)]
  have t : (1:ℚ) ≤ M := by exact_mod_cast (show (1:ℤ) ≤ M by omega)
  have b : (M:ℚ)≤(M:ℚ)^3 := le_self_pow₀ t (by decide)
  unfold cap weight
  refine ⟨by linarith,?_,?_⟩
  · have y := mul_le_mul u (pow_le_pow_left₀ (by linarith) j 2) (sq_nonneg _) (by linarith)
    nlinarith only [y,b,t]
  have f := mul_le_mul v (pow_le_pow_left₀ zero_le_one z 2) zero_le_one
    (show 0≤(M:ℚ)*lead (X i) by linarith)
  nlinarith only [f,mul_le_mul_of_nonneg_right b
    (mul_nonneg (lead_pos p (X i)).le (sq_nonneg (norm X i)))]

#print axioms norm_top
#print axioms init
end
end SigmaAlbatross

/- Every slope except the initial one, and every inner contact, are controlled by the same bound. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

structure Range (X : ℕ → Point L t) (k : ℕ) (R : ℚ) : Prop where
  pos : 1≤ R
  coef : ∀ i,0< i → i≤ k → lead (X i)≤ R ∧ 1≤ R*lead (X i)
  edge : ∀ i,0< i → i< k → norm X i ≤ R ∧ weight X i ≤ R ∧ 1≤ R*weight X i

def ceiling (j : ℕ) (M : ℤ) := 25600*bound j (cap M)^3

lemma large (j : ℕ) (p : 0< M) :
    1≤ (M:ℚ) ∧ (M:ℚ) ≤ cap M ∧ cap M ≤ amount j (cap M) ∧
    1≤ bound j (cap M) ∧ 2000*bound j (cap M)≤ ceiling j M := by
  have x : (1:ℚ) ≤ M := by exact_mod_cast (show (1:ℤ)≤ M by omega)
  have y : (M:ℚ)≤ cap M := by
    unfold cap
    linarith [le_self_pow₀ x (by decide : (3:ℕ)≠0)]
  have u := x.trans y
  have g : cap M ≤ amount j (cap M) := by
    apply le_trans _ (amount_mono u (Nat.zero_le j))
    simp only [amount,pow_zero,one_mul]
    linarith [le_self_pow₀ u (by decide : (3:ℕ)≠0)]
  have d : 1≤ bound j (cap M) := by unfold bound;linarith
  exact ⟨x,y,g,d,by unfold ceiling;linarith [le_self_pow₀ d (by decide : (3:ℕ)≠0)]⟩

theorem range_of_tail (w : Path X k) (e : j< k) (a : 0< G) (m : 0< M) (q : L=G^4*M)
    (s : Tail X j k G) : Range X k (ceiling j M) := by
  have p : 0< L := q.symm ▸ mul_pos (pow_pos a _) m
  obtain ⟨x,y,g,d,h⟩ := large j m
  have b : (M:ℚ)≤ ceiling j M := by unfold bound at d h;linarith
  have f : cap M≤ ceiling j M := by unfold bound at d h;linarith
  have z := init w e a m q (s j le_rfl e.le) (s (j+1) (by omega) e)
  refine ⟨by linarith,?_,?_⟩
  · intro i u l
    rcases lt_or_ge i j with v|v
    · have r := control p w e z.1 z.2.1 z.2.2 u v
      exact ⟨by linarith [r.2.1],r.2.2⟩
    have r := unit _ a m q (s i v l)
    exact ⟨r.1.trans b,r.2.trans (mul_le_mul_of_nonneg_right b (lead_pos p _).le)⟩
  intro i u l
  have nz := (link p w l).positive.2
  rcases lt_or_ge i j with v|v
  · have r := control p w e z.1 z.2.1 z.2.2 u v
    have t := both p w e z.1 z.2.1 z.2.2 v
    have o : 64*amount j (cap M) ≤ ceiling j M := by unfold bound at d h;linarith
    exact ⟨by linarith [r.1],by linarith [t.1],t.2.1.trans (mul_le_mul_of_nonneg_right o nz.le)⟩
  have r := s i v l.le
  have t := s (i+1) (by omega) l
  have w₀ := init w l a m q r t
  exact ⟨(norm_top w l a m q r t).trans b,w₀.2.1.trans f,
    w₀.2.2.trans (mul_le_mul_of_nonneg_right f nz.le)⟩

#print axioms large
#print axioms range_of_tail
end
end SigmaAlbatross

/- Absorb both the fixed prefix and the cost of the remaining common divisor. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma factor (j : ℕ) (M : ℤ) :
    ceiling j M = ceiling j 1 * (M:ℚ)^27 := by
  unfold ceiling bound amount cap
  push_cast
  ring

lemma cap_power {V : ℕ} {r : ℕ} (m : 0< M)
    (x : (1000* |M|)^(2^(54*r+1)) ≤ (V:ℤ))
    (u : ceiling j 1 ^ (2*r) ≤ (V:ℚ)) :
    ceiling j M ^ r ≤ (V:ℚ) := by
  have e : 54*r ≤ 2^(54*r+1) := (Nat.le_succ _).trans Nat.lt_two_pow_self.le
  have v : M^(54*r) ≤ (V:ℤ) := by
    rw [abs_of_pos m] at x
    exact (pow_le_pow_right₀ (show (1:ℤ)≤ M by omega) e).trans
      ((pow_le_pow_left₀ m.le (by linarith : M ≤ 1000*M) _).trans x)
  have s : (M:ℚ)^(54*r) ≤ V := by exact_mod_cast v
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [factor,←pow_mul,mul_pow,←pow_mul,mul_comm r 2,
    show 27*(2*r) = 54*r by omega, sq (V:ℚ)]
  exact mul_le_mul u s (by positivity) (by positivity)

#print axioms factor
#print axioms cap_power
end
end SigmaAlbatross

/- Uniform subpower control relative to the product of reduced slope heights. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

theorem uniform_bounds (r : ℕ) :
    ∃ N : ℕ, ∀ {L : ℤ} {t n : ℕ} {X : ℕ → Point L t}, Path X (n+1) → N≤ n →
      0< L ∧ ∃ R : ℚ, 2≤ R ∧ Range X (n+1) R ∧ R^r ≤ cost X n := by
  let j := skip (54*r+1)+4
  obtain ⟨V,hV⟩ := exists_nat_gt (ceiling j 1 ^ (2*r))
  refine ⟨max (skip (54*r+1)+margin) (SigmaLoft.overhead V),?_⟩
  intro L t n X w hn
  have b := le_of_max_le_left hn
  have p := SigmaRedpoll.sign w b
  have g : V < cost X n :=
    lt_of_not_ge fun f => (SigmaLoft.bounded w f).not_ge (le_of_max_le_right hn)
  have e : j < n+1 := by
    have a : 5≤ margin := le_max_left ..
    unfold j
    omega
  obtain ⟨G,M,a,q,u,v⟩ := tail w b
  have m : 0< M := pos_of_mul_pos_right (q ▸ p : 0< G^4*M) (pow_pos a _).le
  obtain ⟨_,_,_,y,z⟩ := large j m
  have s : 2≤ceiling j M := by linarith only [y,z]
  exact ⟨p,_,s,range_of_tail w e a m q v,cap_power m u
    (hV.le.trans (by exact_mod_cast g.le))⟩

theorem cost_le (p : 0< L) (w : Path X (n+1)) :
    (cost X n:ℚ) ≤ L := by
  have h : (cost X n:ℤ) ≤ L := by
    have v : (cost X n:ℤ) ≤ (L.natAbs:ℤ) := by exact_mod_cast SigmaLoft.spend w
    rwa [Int.natCast_natAbs,abs_of_pos p] at v
  exact_mod_cast h

#print axioms uniform_bounds
#print axioms cost_le
end
end SigmaAlbatross

/- Unconditional control of both lower coefficients on the output side of a contact. -/

namespace SigmaAlbatross
noncomputable section
variable {B M V W H U K L Z D F G X Y R S T : ℚ}

lemma output (w : Link B L K V R S M W D U) (h : 1≤ H) (a : U≤ H) (b : 1≤ H*U) :
    R^4 ≤ (16*H^3)*V^3 ∧ S^2 ≤ 2000*H*V := by
  have d := w.positive
  refine ⟨?_,output_constant w h (by linarith) (by linarith)⟩
  have i := output_slope w h a b
  rw [w.mass,w.lead] at i
  have n := w.nz
  apply le_of_mul_le_mul_right _ (mul_pos (show 0< M^12 by positivity) (pow_pos d.1 8))
  nlinarith only [i]

lemma coefficients (h : 1≤ H) (p : 0< V) (t : V≤ H)
    (r : R^4 ≤ (800000*H^3)*V^3) (s : S^2 ≤ 2000*(800000*H^3)*V) :
    |R| + |S| ≤ 2000000000*H^6 := by
  have l : H≤ H^3 := le_self_pow₀ h (by decide)
  have a : R^4 ≤ 800000*H^6 := by
    nlinarith only [r,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le t 3)
      (pow_nonneg (by linarith : 0≤ H) 3)]
  have b : S^2 ≤ 1600000000*H^6 := by
    nlinarith only [s,mul_le_mul_of_nonneg_left (t.trans l) (pow_nonneg (by linarith : 0≤ H) 3)]
  have u : |R| ≤ R^4+1 := by
    rcases le_total |R| 1 with g|g
    · exact g.trans (by linarith [sq_nonneg (R^2)])
    have e := le_self_pow₀ g (by decide : (4:ℕ)≠0)
    rw [Even.pow_abs (by decide : Even (4:ℕ))] at e
    linarith
  have v : |S| ≤ S^2+1 := by
    nlinarith only [sq_abs S,sq_nonneg (|S|-1),abs_nonneg S]
  linarith [one_le_pow₀ h (n:=6)]

#print axioms output
#print axioms coefficients
end
end SigmaAlbatross

/- The two lower coefficients at every row after the first, including the last. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

theorem inner (p : 0< L) (w : Path X k) (b : 2≤ k) (g : Range X k H)
    (e : 0< i) (t : i≤ k) :
    |first (X i)| + |last (X i)| ≤ 2000000000*H^6 := by
  obtain _|i := i
  · omega
  have a := g.pos
  have l := lead_pos p (X (i+1))
  have v := (g.coef _ e t).1
  have c := link p w (i:=i) t
  suffices (first (X (i+1)))^4 ≤ (800000*H^3)*lead (X (i+1))^3 ∧
      (last (X (i+1)))^2 ≤ 2000*(800000*H^3)*lead (X (i+1)) from
    coefficients a l v this.1 this.2
  rcases lt_or_eq_of_le t with j|j
  · have h := g.edge _ e j
    have u := end_budget (link p w j) a h.2.1 h.2.2
    constructor
    · linarith only [u.slope]
    linarith only [(backward c u).2.2.2]
  have x := (g.edge i (by omega) t).2
  have z := output c a x.1 x.2
  have y : H ≤ H^3 := le_self_pow₀ a (by decide)
  constructor
  · linarith only [z.1,mul_nonneg (pow_nonneg (by linarith : 0≤ H) 3) (pow_nonneg l.le 3)]
  linarith only [z.2,mul_le_mul_of_nonneg_right y l.le,
    mul_nonneg (by linarith : 0≤ H) l.le]

#print axioms inner
end
end SigmaAlbatross

/- All the normalized cofactor coefficients have subpower real size simultaneously. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

structure Precision (X : ℕ → Point L t) (k : ℕ) (R : ℚ) : Prop extends Range X k R where
  size : 2≤ R
  lower : ∀ i, 0< i → i≤ k → |first (X i)| + |last (X i)| ≤ R

theorem precision (p : 0< L) (w : Path X k) (b : 2≤ k) (h : 2≤ H) (g : Range X k H) :
    Precision X k (H^37) := by
  have u : H ≤ H^37 := le_self_pow₀ g.pos (by decide)
  have m (i : ℕ) (e : 0< i) (d : i≤ k) := g.coef _ e d
  refine ⟨⟨g.pos.trans u,?_,?_⟩,h.trans u,?_⟩
  · intro i e d
    exact ⟨(m i e d).1.trans u,(m i e d).2.trans
      (mul_le_mul_of_nonneg_right u (lead_pos p _).le)⟩
  · intro i e d
    obtain ⟨r,s,t⟩ := g.edge i e d
    exact ⟨r.trans u,s.trans u,t.trans (mul_le_mul_of_nonneg_right u
      (link p w d).positive.2.le)⟩
  intro i e d
  apply le_trans (inner p w b g e d)
  rw [show (37:ℕ)=31+6 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right
    ((by norm_num : (2000000000:ℚ) ≤ 2^31).trans (pow_le_pow_left₀ (by norm_num) h 31))
    (pow_nonneg (by linarith : 0≤ H) 6)

theorem precise (r : ℕ) :
    ∃ N : ℕ, ∀ {L : ℤ} {t n : ℕ} {X : ℕ → Point L t}, Path X (n+1) → N≤ n →
      0< L ∧ ∃ R : ℚ, Precision X (n+1) R ∧ R^r ≤ cost X n := by
  obtain ⟨N,g⟩ := uniform_bounds (37*r)
  refine ⟨max 2 N,?_⟩
  intro L t n X w e
  obtain ⟨p,H,h,q,z⟩ := g w (le_of_max_le_right e)
  rw [pow_mul] at z
  exact ⟨p,_,precision p w (by omega) h q,z⟩

#print axioms precision
#print axioms precise
end
end SigmaAlbatross

/- Evaluating a normalized quadratic at its sampled prime base. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma sample (x : Point L t) :
    lead x*(x.site.q:ℚ)^2+first x*x.site.q+last x=x.site.a := by
  simpa using coord x 0

lemma size (x : Point L t) (p : 0< L) :
    2≤(x.site.q:ℚ) ∧ (L:ℚ)<(x.site.q:ℚ)^2 := by
  have k := x.safe.2.2.2
  rw [abs_of_pos p] at k
  exact ⟨by exact_mod_cast x.safe.2.1.two_le,by exact_mod_cast k⟩

lemma error (x : Point L t) (p : 0< L) (h : |first x|+|last x| ≤ H) :
    |(x.site.a:ℚ)-lead x*(x.site.q:ℚ)^2| ≤ H*x.site.q := by
  have t := (size x p).1
  rw [←sample x,show lead x*(x.site.q:ℚ)^2+first x*x.site.q+last x-
    lead x*(x.site.q:ℚ)^2=first x*x.site.q+last x by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℚ)≤x.site.q by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg x.site.q),
    mul_le_mul_of_nonneg_left (show 1≤(x.site.q:ℚ) by linarith) (abs_nonneg (last x))]

lemma closeness {A Q B H : ℚ} (h : 2≤ H) (q : H^3 < Q) (u : B≤ H) (v : 1≤ H*B)
    (e : |A-B*Q^2| ≤ H*Q) :
    A < H^2*Q^2 ∧ Q^2 < H^2*A := by
  have t : 0< H := by linarith
  have i : H≤ H^3 := le_self_pow₀ (by linarith) (by decide)
  have j : 1< Q := by linarith
  have l := abs_le.mp e
  have d : 0< Q := by linarith
  constructor
  · nlinarith only [l.2,mul_le_mul_of_nonneg_right u (sq_nonneg Q),
      mul_lt_mul_of_pos_left (show Q< Q^2 by nlinarith) t,
      mul_le_mul_of_nonneg_right (show 2*H≤ H^2 by nlinarith) (sq_nonneg Q)]
  nlinarith only [mul_le_mul_of_nonneg_left l.1 (sq_nonneg H),
    mul_le_mul_of_nonneg_right v (show 0≤ H*Q^2 by positivity),
    mul_lt_mul_of_pos_right q d,mul_le_mul_of_nonneg_right h (sq_nonneg Q)]

#print axioms sample
#print axioms size
#print axioms error
#print axioms closeness
end
end SigmaAlbatross

/- A uniform size relation at every sampled prime pair except the initial one. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

def Balanced (r q a : ℕ) := a^r < q^(2*r+1) ∧ q^(2*r) < q*a^r

lemma balanced {A Q : ℕ} {r : ℕ} (a : 0< A) (p : 0< Q)
    (e : (A:ℚ)< H^2*(Q:ℚ)^2 ∧ (Q:ℚ)^2 < H^2*A) (d : H^(2*r)<(Q:ℚ)) :
    Balanced r Q A := by
  rw [pow_mul] at d
  have v := pow_le_pow_left₀ (Nat.cast_nonneg A) e.1.le r
  have u := pow_le_pow_left₀ (sq_nonneg (Q:ℚ)) e.2.le r
  rw [mul_pow,←pow_mul] at v u
  have i : (A:ℚ)^r < (Q:ℚ)^(2*r+1) := by
    rw [pow_succ',pow_mul]
    rw [pow_mul (H:ℚ)] at v
    exact v.trans_lt (mul_lt_mul_of_pos_right d (by positivity))
  have j : (Q:ℚ)^(2*r) < (Q:ℚ)*(A:ℚ)^r := by
    exact u.trans_lt (mul_lt_mul_of_pos_right d (by positivity))
  exact ⟨by exact_mod_cast i,by exact_mod_cast j⟩

lemma below {u : ℕ} (x : Point L t) (p : 0< L) (b : H^(2*u)≤(L:ℚ)) :
    H^u < (x.site.q:ℚ) := by
  rw [mul_comm,pow_mul] at b
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) (b.trans_lt (size x p).2)

theorem uniform_balance (r : ℕ) :
    ∃ N : ℕ, ∀ {L : ℤ} {t n : ℕ} {X : ℕ → Point L t}, Path X (n+1) → N≤ n →
      ∀ i, 0< i → i≤ n+1 → Balanced r (X i).site.q (X i).site.a := by
  obtain ⟨N,g⟩ := precise (2*max 3 (2*r))
  refine ⟨N,?_⟩
  intro L t n X w e i a l
  obtain ⟨p,R,b,u⟩ := g w e
  have v := below (X i) p (u.trans (cost_le p w))
  have z := b.coef _ a l
  have y := closeness b.size ((pow_le_pow_right₀ b.pos (le_max_left ..)).trans_lt v)
    z.1 z.2 (error _ p (b.lower _ a l))
  exact balanced (X i).safe.1.pos (X i).safe.2.1.pos y
    ((pow_le_pow_right₀ b.pos (le_max_right ..)).trans_lt v)

#print axioms balanced
#print axioms below
#print axioms uniform_balance
end
end SigmaAlbatross

/- A contact cannot put the sampled primes on opposite sides of the two zeroes. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma floor_lead (x : Point L t) (p : 0< L) : 1≤ lead x*(L:ℚ) := by
  have a : 0< h x.site := pos_of_mul_pos_left ((height x.site).symm ▸ p :
    0< h x.site*x.site.c^2) (sq_nonneg _)
  have d : (1:ℚ)≤ h x.site := by exact_mod_cast (show (1:ℤ)≤ h x.site by omega)
  have m := nonzero x
  have z : (h x.site:ℚ)*(C x:ℚ)^2=L := by exact_mod_cast height x.site
  calc
    _ ≤ (h x.site:ℚ)^2 := one_le_pow₀ d
    _ = _ := by unfold lead;rw [←z];field_simp

lemma orientation (p : 0< L) (w : Path X k) (l : i< k)
    (a : weight X i ≤ (L:ℚ)) : 0< slope X i := by
  have y := link p w l
  have f := floor_lead (X i) p
  have b : (0:ℚ)< L := by exact_mod_cast p
  have m : norm X i ≤ L := by
    apply le_of_sq_le_sq _ b.le
    unfold weight at a
    nlinarith only [mul_le_mul_of_nonneg_right f (sq_nonneg (norm X i)),
      mul_le_mul_of_nonneg_right a b.le]
  obtain ⟨e,g⟩ := size (X i) p
  have u : touch X i < (X i).site.q := by
    by_contra! r
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) r 2,r,e,g,m,y.norm]
  have q : slope X i*((X i).site.q-touch X i)=(X (i+1)).site.q := by
    have j := nonzero (X i)
    have z := nonzero (X (i+1))
    unfold slope touch gap
    push_cast
    field_simp
    ring
  exact pos_of_mul_pos_left (q.symm ▸ (by exact_mod_cast (X (i+1)).safe.2.1.pos :
    (0:ℚ)<(X (i+1)).site.q) : 0< slope X i*((X i).site.q-touch X i)) (sub_nonneg.mpr u.le)

#print axioms floor_lead
#print axioms orientation
end
end SigmaAlbatross

/- The signs of all integer base slopes agree on a sufficiently long path. -/

namespace SigmaAlbatross
noncomputable section
open SigmaPetrel (Path C Point)
open SigmaHolly (Site)
open SigmaGannet (gap radius cost)
open SigmaLoft (Ticket)
open SigmaTurning (Frame start finish)
open SigmaFern (h linear height)
variable {L : ℤ} {i j k t n : ℕ} {X : ℕ → Point L t} {B : ℤ} {H : ℚ}
open SigmaRedpoll (Splits scale scale_pos price skip margin divides quotient)
open SigmaKittiwake (segment translate)
open SigmaGannet (cost_pos)
variable {G M : ℤ}

lemma top (p : 0< L) (w : Path X k) (b : 2≤ k) (g : Precision X k H) (e : i< k) :
    weight X i ≤ H^26 := by
  by_cases j : 0< i
  · exact (g.edge _ j e).2.1.trans (le_self_pow₀ g.pos (by decide))
  have u : i+1< k := by omega
  have t := (g.edge _ (by omega) u).2
  have l := end_budget (link p w u) g.pos t.1 t.2
  refine (backward (link p w e) l).2.1.trans ?_
  rw [show (26:ℕ)=23+3 by decide,pow_add]
  have q : (4800000:ℚ)≤ H^23 := (by norm_num : (4800000:ℚ)≤2^23).trans
    (pow_le_pow_left₀ (by norm_num) g.size _)
  linarith only [mul_le_mul_of_nonneg_right q (pow_nonneg (zero_le_one.trans g.pos) 3)]

theorem positive_slopes :
    ∃ N : ℕ, ∀ {L : ℤ} {t n : ℕ} {X : ℕ → Point L t}, Path X (n+1) → N≤ n →
      ∀ i, i< n+1 → 0< slope X i := by
  obtain ⟨N,f⟩ := precise 26
  refine ⟨max 2 N,?_⟩
  intro L t n X w u i e
  obtain ⟨p,R,b,z⟩ := f w (le_of_max_le_right u)
  exact orientation p w e ((top p w (by omega) b e).trans (z.trans (cost_le p w)))

#print axioms top
#print axioms positive_slopes
end
end SigmaAlbatross
