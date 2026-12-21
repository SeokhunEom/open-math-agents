import SigmaPetrelPaper

/-! A common denominator for the norms and transformations on a quartic path. -/

/-! The linear derivative of the quadratic norm has exactly the slope order when the norm has extra depth away from ramification. -/

namespace SigmaGannet
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {l a₀ b₀ c₀ d₀ h₀ s₀ x₀ y₀ z₀ u₀ v₀ : ℤ}

omit [Fact p.Prime] in
lemma shift (w : Contact c d h s x y a z u v) :
    Deep p (min (ord c) (ord d)) z := by
  rw [w.diff]
  exact ((Deep.of_le (min_le_right (ord c) (ord d))).right x).sub
    ((Deep.of_le (min_le_left (ord c) (ord d))).right y)

lemma floor (w : Contact c d h s x y a z u v) :
    2 * min (ord c) (ord d) ≤ ord u := by
  have a := shift (p:=p) w
  have b := Deep.of_le (min_le_right (ord c) (ord d))
  have k : Deep p (2 * min (ord c) (ord d)) u := by
    rw [w.norm,sq,sq,two_mul]
    exact ((a.mul a).add (a.mul b)).add (b.mul b)
  exact k.le w.nonzero.1

lemma exact_shift (w : Contact c d h s x y a z u v) (down : ord d ≤ ord c)
    (big : 2*ord d+ord 3 < ord u) :
    (2*z+d)≠0 ∧ ord (2*z+d)=ord d := by
  have j := shift (p:=p) w
  rw [min_eq_right down] at j
  have low := (j.left 2).add (Deep.of_le (p:=p) (x:=d) le_rfl)
  have k : ¬Deep p (ord d+1) (2*z+d) := by
    intro t
    by_cases g : 2*ord d+2≤ ord u
    · exact w.incompatible (.of_le g) t
    have a : Deep p (2*ord d+1) (3*d^2) := by
      rw [w.identity,sq (2*z+d)]
      exact ((Deep.of_le (p:=p) (x:=u) (by omega)).left 4).sub ((t.mul t).down (by omega))
    have j₀ := a.le (mul_ne_zero (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right))
    rw [padicValInt.mul (by decide : (3:ℤ)≠0) (pow_ne_zero 2 w.right),order_pow w.right] at j₀
    omega
  have n : 2*z+d≠0 := fun e => k (show (p:ℤ)^(ord d+1)∣2*z+d by rw [e];exact dvd_zero _)
  exact ⟨n,le_antisymm (le_of_not_gt fun a => k (.of_le a)) (low.le n)⟩

#print axioms shift
#print axioms floor
#print axioms exact_shift
end
end SigmaGannet

/-! When the norm order is high enough, the two contact equations determine its order exactly. -/

namespace SigmaGannet
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {l a₀ b₀ c₀ d₀ h₀ s₀ x₀ y₀ z₀ u₀ v₀ : ℤ}

lemma exact_order (w : Contact c d h s x y a z u v) (down : ord d ≤ ord c)
    (big : ord c + ord d + ord 3 < ord u) :
    ord h + 2*ord u = ord c + 5*ord d := by
  obtain ⟨n,i⟩ := exact_shift w down (by omega)
  have tot := w.total (p:=p)
  have y₀ := w.unit (p:=p) (by omega)
  have t : Deep p (ord v) ((d*s-h*y)*y) := by
    rw [show (d*s-h*y)*y=(a+1)*d^2-v by rw [w.cofactor];ring]
    exact (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down
      (by omega)).sub (.of_le le_rfl)
  have j : Deep p (ord v) (d*s-h*y) := t.cancel (by omega) w.value
  have k : Deep p (ord v+ord c+ord d+1) ((h*y)*u-v*c*(2*z+d)) := by
    rw [show (h*y)*u-v*c*(2*z+d)=(d*s-h*y)*u by linear_combination -w.slope]
    exact (j.mul (Deep.of_le (p:=p) (x:=u) le_rfl)).down (by omega)
  have v₀ := mul_ne_zero w.nonzero.2 w.left
  obtain ⟨_,b⟩ := k.order
    (by rw [padicValInt.mul v₀ n,padicValInt.mul w.nonzero.2 w.left,i]) (mul_ne_zero v₀ n)
  rw [padicValInt.mul (mul_ne_zero w.quad w.value) w.nonzero.1,
    padicValInt.mul w.quad w.value,y₀] at b
  omega

#print axioms exact_order
end
end SigmaGannet

/-! The preceding edge bounds the possible departure from the order predicted by the common slope divisor. -/

namespace SigmaGannet
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {l a₀ b₀ c₀ d₀ h₀ s₀ x₀ y₀ z₀ u₀ v₀ : ℤ}

def move (i j : ℕ) := i-j+(j-i)

def expected (l i : ℕ) := max (4*i) (8*i-l)

lemma recovery (w' : Contact r c b t n x A Z U V) (w : Contact c d h s x y a z u v)
    (o : Turn r c b t s n x) (e : ord b+2*ord r=ord h+2*ord c)
    (a : ord r < ord c) : ord u ≤ 2*ord d + 2*(ord d-ord r) := by
  have m := w'.rise a
  have s₀ := SigmaPetrel.upward w' o a e a.le (by omega)
  have l : Deep p (2*min (ord r) (ord d)) v := by
    rw [w.cofactor]
    exact ((((Deep.of_le (p:=p) (x:=h) le_rfl).right _).down (by omega)).sub
      (((s₀.right _).mul (Deep.of_le (p:=p) (x:=d) le_rfl)).down (by omega))).add
        (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega))
  have j := l.le w.nonzero.2
  have k := w.total (p:=p)
  omega

lemma lower (w : Contact c d h s x y a z u v) (e : ord h+2*ord c=ord L) :
    expected (ord L) (min (ord c) (ord d)) ≤ 2*ord u := by
  have a := floor (p:=p) w
  unfold expected
  rcases le_or_gt (ord d) (ord c) with r|r
  · have := SigmaHolly.cost w r
    omega
  · have := w.rise r
    omega

lemma upper (w' : Contact r c b t n x A Z U V) (w : Contact c d h s x y a z u v)
    (o : Turn r c b t s n x) (e' : ord b+2*ord r=ord L) (e : ord h+2*ord c=ord L) :
    2*ord u ≤ expected (ord L) (min (ord c) (ord d)) + 2*ord 3 +
      4*move (min (ord r) (ord c)) (min (ord c) (ord d)) := by
  unfold expected move
  rcases lt_or_ge (ord c) (ord d) with rise|down
  · have := w.norm_order rise
    omega
  rcases lt_or_ge (ord r) (ord c) with up|prev
  · have := recovery w' w o (e'.trans e.symm) up
    omega
  rcases lt_or_ge (ord c+ord d+ord 3) (ord u) with big|small
  · have := exact_order w down big
    omega
  omega

#print axioms move
#print axioms expected
#print axioms recovery
#print axioms lower
#print axioms upper
end
end SigmaGannet

/-! Two integral coordinates encode the relative position of successive quadratic norms. -/

namespace SigmaGannet
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {l a₀ b₀ c₀ d₀ h₀ s₀ x₀ y₀ z₀ u₀ v₀ : ℤ}

def spin (z d : ℤ) := 2*z+d

def first (c d r z Z : ℤ) := r*spin z d+c*Z
def second (c d r z Z : ℤ) := (Z+r)*spin z d-c*r

def Coupled (p i : ℕ) (c d r z Z : ℤ) :=
  Deep p i (first c d r z Z) ∧ Deep p i (second c d r z Z)

omit [Fact p.Prime] in
lemma cheap (w : Contact c d h s x y a z u v)
    (k : Contact d r b t y n A Z U V)
    (l : i ≤ min (ord c) (ord d)+min (ord d) (ord r)) :
    Coupled p i c d r z Z := by
  have c₀ := Deep.of_le (min_le_left (ord c) (ord d))
  have d₀ := Deep.of_le (min_le_right (ord c) (ord d))
  have r₀ := Deep.of_le (min_le_right (ord d) (ord r))
  have w₀ := ((shift (p:=p) w).left 2).add d₀
  have w₁ := shift (p:=p) k
  have f₀ := (r₀.mul w₀).down (by omega : i ≤ _)
  have f₁ := ((w₁.add r₀).mul w₀).down (by omega : i ≤ _)
  exact ⟨f₀.add ((c₀.mul w₁).down l),f₁.sub ((c₀.mul r₀).down l)⟩

lemma rotate (k : Contact d r b t y n A Z U V)
    (d₀ : ord r ≤ ord d) (c₀ : ord r ≤ ord c) (l : i ≤ ord U)
    (e : Deep p i (first c d r z Z)) : Coupled p i c d r z Z := by
  have h₀ := shift (p:=p) k
  rw [min_eq_right d₀] at h₀
  have e₀ : Deep p (i+ord r) (second c d r z Z*r) := by
    rw [show second c d r z Z*r=first c d r z Z*(Z+r)-U*c by
      rw [second,first,k.norm];ring]
    exact (e.mul (h₀.add (Deep.of_le le_rfl))).sub ((Deep.of_le l).mul (Deep.of_le c₀))
  exact ⟨e,e₀.cancel le_rfl k.right⟩

#print axioms spin
#print axioms first
#print axioms second
#print axioms Coupled
#print axioms cheap
#print axioms rotate
end
end SigmaGannet

/-! Both coordinates are divisible by the next norm up to a cost controlled by just one change of gcd. -/

namespace SigmaGannet
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y o : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {l a₀ b₀ c₀ d₀ h₀ s₀ x₀ y₀ z₀ u₀ v₀ : ℤ}

lemma control (w : Contact c d h s x y a z u v) (q : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (e : ord h+2*ord c=ord L)
    (e' : ord b+2*ord d=ord L) (l : h*c^2=b*d^2) :
    Coupled p (ord U-4*(ord 3+move (min (ord c) (ord d)) (min (ord d) (ord r))))
      c d r z Z := by
  have top := upper w q o e e'
  unfold expected at top
  rcases le_or_gt (4*min (ord d) (ord r)) (ord L+2*ord 3) with small|high
  · apply cheap w q
    unfold move at *
    omega
  have same := SigmaFern.previous w q o (e.trans e'.symm) (p:=p) (by omega) (by omega)
  have down : ord r ≤ ord d := by
    by_contra! m
    have := q.rise m
    omega
  let k := (4*ord r+1-ord L)/2
  have l₀ : ord L+2*k ≤ 4*ord r+1 := by unfold k;omega
  have l₁ := SigmaIvy.ready (k:=k) w same.ge (by omega) (by omega)
  have l₂ := SigmaIvy.ready (k:=k) q down (by omega) (by omega)
  have x₀ := SigmaIvy.matching w q o l same down l₁ l₂
  apply rotate q down (by omega) (by omega)
  apply x₀.down
  unfold k
  omega

#print axioms control
end
end SigmaGannet

/-! Record the norm and the two adjacent linear forms as functions of the sampled path. -/

namespace SigmaGannet
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

def gap (X : ℕ → Point L t) (i : ℕ) : ℤ :=
  C (X (i+1))*(X i).site.q-C (X i)*(X (i+1)).site.q

def radius (X : ℕ → Point L t) (i : ℕ) :=
  gap X i^2 + gap X i*C (X (i+1))+C (X (i+1))^2

def axis (X : ℕ → Point L t) (i : ℕ) := spin (gap X i) (C (X (i+1)))

def left (X : ℕ → Point L t) (i : ℕ) :=
  first (C (X i)) (C (X (i+1))) (C (X (i+2))) (gap X i) (gap X (i+1))

def right (X : ℕ → Point L t) (i : ℕ) :=
  second (C (X i)) (C (X (i+1))) (C (X (i+2))) (gap X i) (gap X (i+1))

omit [Fact p.Prime] in
lemma form (X : ℕ → Point L t) (i : ℕ) :
    4*radius X i=axis X i^2+3*C (X (i+1))^2 := by
  unfold radius axis spin
  ring

omit [Fact p.Prime] in
lemma positive (X : ℕ → Point L t) (i : ℕ) : 0 < radius X i := by
  have c : C (X (i+1)) ≠ 0 := (X (i+1)).site.nz
  nlinarith [form X i,sq_pos_of_ne_zero c,sq_nonneg (axis X i)]

omit [Fact p.Prime] in
lemma edge (w : Path X K) (l : i < K) :
    (∃ v : ℤ,SigmaHazel.Contact (C (X i)) (C (X (i+1))) (h (X i).site)
      (linear (X i).site) (X i).site.q (X (i+1)).site.q (X i).site.a
      (gap X i) (radius X i) v) ∧
    SigmaFern.Turn (C (X i)) (C (X (i+1))) (h (X i).site)
      (linear (X i).site) (linear (X (i+1)).site) (X i).site.q (X (i+1)).site.q := by
  obtain ⟨⟨z,u,v,e⟩,q⟩ := record (X i).site (X (i+1)).site (w i l)
  have d : z=gap X i := e.diff
  subst z
  have m : u=radius X i := e.norm
  subst u
  exact ⟨⟨v,e⟩,q⟩

#print axioms gap
#print axioms radius
#print axioms axis
#print axioms left
#print axioms right
#print axioms form
#print axioms positive
#print axioms edge
end
end SigmaGannet

/-! Read each prime's total change of overlap from one integer. -/

namespace SigmaGannet
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

def cost (X : ℕ → Point L t) (n : ℕ) :=
  changeUp (overlap X) n * changeDown (overlap X) n

def charge (X : ℕ → Point L t) (n : ℕ) : ℤ := 3*(cost X n:ℤ)

omit [Fact p.Prime] in
lemma cost_pos (X : ℕ → Point L t) (n : ℕ) : 0 < cost X n := by
  apply Nat.mul_pos
  · exact prod_pos fun _ _ => SigmaPetrel.gain_pos (SigmaPetrel.positive X _)
  · exact prod_pos fun _ _ => SigmaPetrel.gain_pos (SigmaPetrel.positive X _)

omit [Fact p.Prime] in
lemma charge_pos (X : ℕ → Point L t) (n : ℕ) : 0 < charge X n := by
  have := cost_pos X n
  unfold charge
  positivity

lemma total_change (X : ℕ → Point L t) (n : ℕ) :
    ord (charge X n) = ord 3 + ∑ i ∈ range n,move (level p X i) (level p X (i+1)) := by
  have y := SigmaPetrel.positive X
  have a : 0 < changeUp (overlap X) n := prod_pos fun _ _ => SigmaPetrel.gain_pos (y _)
  have b : 0 < changeDown (overlap X) n := prod_pos fun _ _ => SigmaPetrel.gain_pos (y _)
  rw [charge,padicValInt.mul (by decide : (3:ℤ)≠0)
    (by exact_mod_cast (cost_pos X n).ne' : (cost X n:ℤ)≠0)]
  congr 1
  change padicValNat p (cost X n) = _
  rw [←Nat.factorization_def _ (Fact.out : p.Prime),cost,Nat.factorization_mul a.ne' b.ne']
  change (changeUp (overlap X) n).factorization p + (changeDown (overlap X) n).factorization p = _
  rw [changeUp,changeDown,Nat.factorization_prod_apply
    (fun _ _ => (SigmaPetrel.gain_pos (y _)).ne'),
    Nat.factorization_prod_apply (fun _ _ => (SigmaPetrel.gain_pos (y _)).ne')]
  simp_rw [SigmaPetrel.order_gain (y _) (y _),SigmaPetrel.levels]
  rw [←sum_add_distrib]
  exact sum_congr rfl fun i _ => add_comm _ _

#print axioms cost
#print axioms charge
#print axioms cost_pos
#print axioms charge_pos
#print axioms total_change
end
end SigmaGannet

/-! The same integer bounds displacements between arbitrary edges of the path. -/

namespace SigmaGannet
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

omit [Fact p.Prime] in
lemma distance (w : ℕ → ℕ) (r : i ≤ n) (s : j ≤ n) :
    w i ≤ w j + ∑ k ∈ range n,move (w k) (w (k+1)) := by
  induction n generalizing i j with
  | zero => rw [show i=0 by omega,show j=0 by omega];omega
  | succ n ih =>
    rw [sum_range_succ]
    by_cases a : i=n+1
    · subst i
      by_cases b : j=n+1
      · subst j;omega
      have := ih (i:=n) (j:=j) le_rfl (by omega)
      unfold move at *
      omega
    by_cases b : j=n+1
    · subst j
      have := ih (i:=i) (j:=n) (by omega) le_rfl
      unfold move at *
      omega
    have := ih (i:=i) (j:=j) (by omega) (by omega)
    omega

lemma bound_move (X : ℕ → Point L t) (l : i < n) :
    ord 3 + move (level p X i) (level p X (i+1)) ≤ ord (charge X n) := by
  rw [total_change]
  exact Nat.add_le_add_left (single_le_sum
    (f:=fun j => move (level p X j) (level p X (j+1))) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr l)) _

lemma bound_expected (X : ℕ → Point L t) (l : i ≤ n) (r : j ≤ n) :
    expected (ord L) (level p X i) ≤ expected (ord L) (level p X j)+8*ord (charge X n) := by
  have d := distance (level p X) l r
  rw [total_change]
  unfold expected
  omega

#print axioms distance
#print axioms bound_move
#print axioms bound_expected
end
end SigmaGannet

/-! Single-prime bounds for the denominator of every ratio of norms and for the two linear forms. -/

namespace SigmaGannet
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

lemma band (w : Path X (n+1)) (l : i < n) :
    expected (ord L) (level p X (i+1)) ≤ 2*ord (radius X (i+1)) ∧
    2*ord (radius X (i+1)) ≤ expected (ord L) (level p X (i+1))+4*ord (charge X n) := by
  obtain ⟨⟨_,a⟩,o⟩ := edge w (i:=i) (by omega)
  obtain ⟨⟨_,b⟩,_⟩ := edge w (i:=i+1) (by omega)
  have q : ord (h (X i).site)+2*ord (C (X i))=ord L := total (X i).site
  have r : ord (h (X (i+1)).site)+2*ord (C (X (i+1)))=ord L := total (X (i+1)).site
  refine ⟨lower b r,?_⟩
  have s := upper a b o q r
  have j := bound_move (p:=p) X l
  unfold level at *
  omega

theorem compare (w : Path X (n+1)) (l : 1 ≤ i) (a : i ≤ n) (b : 1 ≤ j) (d : j ≤ n) :
    ord (radius X i) ≤ ord (radius X j)+6*ord (charge X n) := by
  obtain _|i := i
  · omega
  obtain _|j := j
  · omega
  have s := band (i:=i) (p:=p) w (by omega)
  have u := band (i:=j) (p:=p) w (by omega)
  have q := bound_expected (p:=p) X a d
  omega

theorem forms (w : Path X (n+1)) (l : i < n) (b : 1 ≤ j) (d : j ≤ n) :
    Deep p (ord (radius X j)-10*ord (charge X n)) (left X i) ∧
    Deep p (ord (radius X j)-10*ord (charge X n)) (right X i) := by
  obtain ⟨⟨_,a⟩,o⟩ := edge w (i:=i) (by omega)
  obtain ⟨⟨_,k⟩,_⟩ := edge w (i:=i+1) (by omega)
  have q : ord (h (X i).site)+2*ord (C (X i))=ord L := total (X i).site
  have r : ord (h (X (i+1)).site)+2*ord (C (X (i+1)))=ord L := total (X (i+1)).site
  obtain ⟨e,f⟩ := control a k o q r ((height _).trans (height _).symm)
  have t := compare (p:=p) (j:=i+1) w b d (by omega) l
  have u := bound_move (p:=p) X l
  unfold level at u
  exact ⟨e.down (by omega),f.down (by omega)⟩

#print axioms band
#print axioms compare
#print axioms forms
end
end SigmaGannet

/-! One common multiplier clears the denominators of all the needed ratios. -/

namespace SigmaGannet
noncomputable section
open Finset
open SigmaPetrel (Point C Path level overlap changeUp changeDown)
open scoped Classical
open SigmaTurning (Frame start finish)
open SigmaHolly (Site)
open SigmaHazel (Deep order_pow)
open SigmaFern (h height record total linear)
open SigmaCypress (Good)
variable {f g l r : Frame} {L : ℤ} {t p N : ℕ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p
variable {K i j k n : ℕ}
variable {X : ℕ → Point L t}

def multiplier (X : ℕ → Point L t) (n : ℕ) := charge X n^10

omit [Fact p.Prime] in
lemma mult_pos (X : ℕ → Point L t) (n : ℕ) : 0 < multiplier X n :=
  pow_pos (charge_pos X n) _

omit [Fact p.Prime] in
lemma from_primes {a b : ℤ} (h : a ≠ 0)
    (d : ∀ p : ℕ,[Fact p.Prime] → Deep p (padicValInt p a) b) : a ∣ b := by
  by_cases v : b=0
  · rw [v];exact dvd_zero _
  rw [←Int.natAbs_dvd_natAbs,←Nat.factorization_le_iff_dvd
    (Int.natAbs_ne_zero.mpr h) (Int.natAbs_ne_zero.mpr v)]
  intro p
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp]
    exact (d p).le v
  rw [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Nat.zero_le _

omit [Fact p.Prime] in
lemma clear {a : ℤ} (d : ∀ p : ℕ,[Fact p.Prime] →
    Deep p (padicValInt p (radius X j)-10*padicValInt p (charge X n)) a) :
    radius X j ∣ multiplier X n*a := by
  apply from_primes (positive X j).ne'
  intro p hp
  have h := Deep.of_le (p:=p) (order_pow (charge_pos X n).ne' 10).ge
  exact (h.mul (d p)).down (by omega)

omit [Fact p.Prime] in
theorem norm_dvd (w : Path X (n+1)) (l : 1 ≤ i) (a : i ≤ n) (b : 1 ≤ j) (d : j ≤ n) :
    radius X j ∣ multiplier X n*radius X i := by
  apply clear
  intro p hp
  have q := compare (p:=p) w b d l a
  exact Deep.of_le (by omega)

omit [Fact p.Prime] in
theorem forms_dvd (w : Path X (n+1)) (a : i < n) (b : 1 ≤ j) (d : j ≤ n) :
    radius X j ∣ multiplier X n*left X i ∧
    radius X j ∣ multiplier X n*right X i :=
  ⟨clear fun p _ => (forms (p:=p) w a b d).1, clear fun p _ => (forms (p:=p) w a b d).2⟩

#print axioms multiplier
#print axioms mult_pos
#print axioms from_primes
#print axioms clear
#print axioms norm_dvd
#print axioms forms_dvd
end
end SigmaGannet
