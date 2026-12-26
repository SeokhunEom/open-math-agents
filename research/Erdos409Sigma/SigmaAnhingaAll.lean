import SigmaAlbatrossAll

/-! Local slope dynamics and a reduced-height bound for integral quartic paths. -/

/- The input derivative on an upward edge and on a drop below half the quadratic order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma ascending (w : Contact c d h s x y a z u v) (r : ord c < ord d) :
    Deep p (ord d) s := by
  have k := w.total (p:=p)
  have l := w.norm_order r
  have h₀ := w.rise r
  have m : Deep p (2*ord d) (s*(y*d)) := by
    rw [show s*(y*d)=h*y^2+(a+1)*d^2-v by rw [w.cofactor];ring]
    exact (((Deep.of_le h₀).right _).add
      ((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _)).sub (.of_le (by omega))
  exact m.cancel (by rw [padicValInt.mul w.value w.right,w.unit (by omega)];omega)
    (mul_ne_zero w.value w.right)

lemma shallow (w : Contact c d h s x y a z u v) (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (drop : ord d < ord c) (low : 2*ord d < ord h) :
    s≠0 ∧ ord s + ord c ≤ 2*ord d := by
  have f := SigmaPetrel.observed w q drop low
  have n : s≠0 := fun z => f (by rw [z];exact dvd_zero _)
  have b : ord s≤ ord d := le_of_not_gt fun j => f (.of_le j)
  have a₀ := Deep.of_le (p:=p) (le_refl (ord d))
  have a₁ := Deep.of_le (p:=p) (le_refl (ord c))
  have t : Deep p (ord d+ord s) v := by
    rw [w.cofactor]
    have s₀ : Deep p (ord d+ord s) (s*y*d) :=
      (((Deep.of_le (p:=p) (x:=s) le_rfl).right y).mul a₀).down (by omega)
    exact (((Deep.of_le (p:=p) (x:=h) (by omega : ord d+ord s ≤ ord h)).right _).sub s₀).add
      (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down (by omega))
  have o : Deep p (ord d+ord s+1) (d*s-2*h*y-d*s) := by
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (((Deep.of_le (by omega : ord d+ord s+1 ≤ ord h)).left 2).right y)
  obtain ⟨r,m⟩ := o.order (padicValInt.mul w.right n) (mul_ne_zero w.right n)
  have i := SigmaGannet.shift (p:=p) w
  rw [min_eq_right drop.le] at i
  have j := (t.mul a₁).mul ((i.left 2).add a₀)
  rw [eq_neg_of_add_eq_zero_right w.slope] at j
  have g := (show Deep p (ord d+ord s+ord c+ord d) ((d*s-2*h*y)*u)
    from dvd_neg.mp j).le (mul_ne_zero r w.nonzero.1)
  rw [padicValInt.mul r w.nonzero.1,m] at g
  have := t.le w.nonzero.2
  have := w.total (p:=p)
  exact ⟨n,by omega⟩

#print axioms ascending
#print axioms shallow
end
end SigmaAnhinga

/- A rise to a large base order gives divisibility of the input derivative at half the quadratic order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma rise_high (w : Contact c d h s x y a z u v) (r : ord c < ord d)
    (b : ord h+2*ord c≤4*ord d) (m : 2*j≤ ord h+1) : Deep p j s := by
  have k := w.total (p:=p)
  have l := w.norm_order r
  have h₀ := w.rise r
  have d₀ := Deep.of_le (p:=p) (le_refl (ord d))
  have c₀ := Deep.of_le (p:=p) (le_refl (ord c))
  have z₀ := SigmaGannet.shift (p:=p) w
  rw [min_eq_left r.le] at z₀
  have q : Deep p (4*ord d) (v*c*(2*z+d)) :=
    (((Deep.of_le (le_refl (ord v))).mul c₀).mul
      ((z₀.left 2).add (d₀.down r.le))).down (by omega)
  have n : Deep p (4*ord d) ((d*s-2*h*y)*u) := by
    rw [eq_neg_of_add_eq_zero_left w.slope]
    exact dvd_neg.mpr q
  have t : Deep p (j+ord d) (d*s-2*h*y) := n.cancel (by omega) w.nonzero.1
  have a := t.add (((Deep.of_le (by omega : j+ord d≤ ord h)).left 2).right y)
  rw [sub_add_cancel,mul_comm d s] at a
  exact a.cancel le_rfl w.right

def Guard (p e : ℕ) (L c s : ℤ) :=
  ∃ j,Deep p j s ∧ (padicValInt p L ≤ j+3*padicValInt p c+e ∨
    padicValInt p L ≤ 2*j+2*padicValInt p c+e)

omit [Fact p.Prime] in
lemma low (l : 4*ord c+e≤ ord L) (b : Guard p e L c s) :
    ∃ j,Deep p j s ∧ ord L ≤ 2*j+2*ord c+e := by
  obtain ⟨j,t,q⟩ := b
  exact ⟨j,t,by omega⟩

omit [Fact p.Prime] in
lemma high (l : ord L≤4*ord c+e) (b : Guard p e L c s) :
    ∃ j,Deep p j s ∧ ord L ≤ j+3*ord c+e := by
  obtain ⟨j,t,q⟩ := b
  exact ⟨j,t,by omega⟩

#print axioms rise_high
#print axioms low
#print axioms high

end
end SigmaAnhinga

/- The minimum of the two linear lower bounds on the derivative order propagates backwards without loss. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma reverse_divisibility (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (a : k + ord c ≤ ord h) (b : k + ord d ≤ ord h)
    (l : k+2*ord c≤ j+2*ord d) (m : Deep p j t) : Deep p k s := by
  have z := Deep.of_le (p:=p) (x:=h) le_rfl
  have i := Deep.of_le (p:=p) (x:=c) le_rfl
  have g := Deep.of_le (p:=p) (x:=d) le_rfl
  have q : Deep p (k+ord d+2*ord c) (s*(d*c^2)) := by
    rw [show s*(d*c^2)=t*d^3-h*c*d*(2*x+1)+2*h*y*c^2 by unfold Turn at o;linarith]
    exact (((m.mul (.of_le (order_pow w.right 3).ge)).down (by omega)).sub
      ((((z.mul i).mul g).right _).down (by omega))).add
      ((((z.left 2).right y).mul (.of_le (order_pow w.left 2).ge)).down (by omega))
  exact q.cancel (by
    rw [padicValInt.mul w.right (pow_ne_zero 2 w.left),order_pow w.left];omega)
    (mul_ne_zero w.right (pow_ne_zero 2 w.left))

theorem reverse_guard (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (q : 0 < ord c → ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (g : Guard p e L d t) : Guard p e L c s := by
  by_contra bad
  have n : s≠0 := fun f => bad ⟨ord L,by rw [f];exact dvd_zero _,.inl (by omega)⟩
  have k : ¬ (ord L≤ ord s+3*ord c+e ∨ ord L≤2*ord s+2*ord c+e) :=
    fun a => bad ⟨ord s,.of_le le_rfl,a⟩
  have x₀ : ord d ≤ ord c ∨ ord d ≤ ord s :=
    or_iff_not_imp_left.mpr fun m => (ascending w (lt_of_not_ge m)).le n
  obtain ⟨j,m,y₀⟩ := g
  have l : j+2*ord d ≤ ord s+2*ord c := by
    by_contra! z₀
    have := (reverse_divisibility w o (k:=ord s+1) (by omega) (by omega) (by omega) m).le n
    omega
  have r : ord d < ord c := by omega
  have := (shallow w (q (by omega)) r (by omega)).2
  omega

#print axioms reverse_divisibility
#print axioms reverse_guard

end
end SigmaAnhinga

/- The derivative bound at the output prevents a drop to a base with a deficient order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma drop_upper (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (g : Guard p e L d t) (r : ord d < ord c) : ord h ≤ 2*ord d+e := by
  by_contra! v
  obtain ⟨n,a⟩ := shallow w q r (by omega)
  obtain ⟨j,m,u⟩ := low (by omega : 4*ord d+e≤ ord L) g
  have x := reverse_divisibility w o (k:=ord s+1) (by omega) (by omega) (by omega) m
  have := x.le n
  omega

lemma all_depth (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (g : Guard p e L d t) (r : ord d < ord c) :
    ∃ j, Deep p j s ∧ ord h ≤ j + ord c + e := by
  have a := drop_upper w o b q g r
  obtain ⟨j,m,u⟩ := high (by omega : ord L≤4*ord c+e)
    (reverse_guard w o b (fun _ => q) g)
  exact ⟨j,m,by omega⟩

#print axioms drop_upper
#print axioms all_depth

end
end SigmaAnhinga

/- A fourth power splitting at the final row bounds the derivatives on the whole path. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma start_guard (x : Point L t) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G x) : Guard p (ord M) L (C x) (linear x.site) := by
  have r : Deep p (ord G) G := .of_le le_rfl
  have k : Deep p (ord G) (C x) := dvd_trans r s.base
  have f := k.le x.site.nz
  have b : ord L = 4*ord G+ord M := by
    rw [z,padicValInt.mul (pow_ne_zero 4 a) m,order_pow a]
  exact ⟨ord G,dvd_trans r s.middle,.inl (by omega)⟩

theorem guards (w : Path X k)
    (b : Guard p e L (C (X k)) (linear (X k).site)) (u : i≤ k) :
    Guard p e L (C (X i)) (linear (X i).site) := by
  induction u using Nat.decreasingInduction with
  | self => exact b
  | of_succ i u ih =>
    obtain ⟨⟨v,x⟩,y⟩ := edge w u
    exact reverse_guard x y (total _) (SigmaPetrel.unit _ _ (w i u) (X (i+1)).safe) ih

theorem falls (w : Path X k)
    (b : Guard p e L (C (X k)) (linear (X k).site)) (u : i< k)
    (r : ord (C (X (i+1))) < ord (C (X i))) :
    ord L ≤ 2*ord (C (X i))+2*ord (C (X (i+1)))+e := by
  obtain ⟨⟨v,x⟩,y⟩ := edge w u
  have f : ord (h (X i).site)+2*ord (C (X i))=ord L := total _
  have m := drop_upper x y f
    (SigmaPetrel.unit _ _ (w i u) (X (i+1)).safe (Nat.zero_lt_of_lt r)) (guards w b u) r
  omega

#print axioms start_guard
#print axioms guards
#print axioms falls

end
end SigmaAnhinga

/- An excess of divisibility of the output derivative forces cancellation of the two summands in the normalized contact weight. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

omit [Fact p.Prime] in
lemma difference (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y) :
    c*(2*z+d)*(h*u^2-c^2*d^4)=(t*d^3-2*h*c^2*y)*u^2 := by
  unfold Turn at o
  rw [o,←w.product]
  linear_combination -c^2*u*w.slope + 2*c*h*u^2*w.diff

lemma cancel_weight (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (r : ord d≤ ord c) (b : 2*ord d+ord 3< ord u)
    (m : Deep p j t) (k₀ : ord d+k≤ ord c) (k₁ : ord h+ord c+k≤ j+2*ord d) :
    Deep p (ord h+2*ord u+k) (c^2*d^4-h*u^2) := by
  obtain ⟨z₀,z₁⟩ := SigmaGannet.exact_shift w r b
  have t₀ := m.mul (.of_le (order_pow w.right 3).ge)
  have h₀ := ((((Deep.of_le (p:=p) (x:=h) le_rfl).left 2).mul
    (.of_le (order_pow w.left 2).ge)).right y)
  have a : Deep p (ord h+ord c+ord d+k) (t*d^3-2*h*c^2*y) :=
    (t₀.down (by omega)).sub (h₀.down (by omega))
  have q := a.mul (.of_le (order_pow w.nonzero.1 2).ge)
  rw [←difference w o,mul_comm (c*(2*z+d)),←neg_sub (c^2*d^4),neg_mul] at q
  exact (show Deep p (ord h+ord c+ord d+k+2*ord u)
    ((c^2*d^4-h*u^2)*(c*(2*z+d))) from dvd_neg.mp q).cancel
    (by rw [padicValInt.mul w.left z₀,z₁];omega) (mul_ne_zero w.left z₀)

lemma equal_terms (w : Contact c d h s x y a z u v)
    (n : Deep p (ord h+2*ord u+1) (c^2*d^4-h*u^2)) :
    2*ord c + 4*ord d = ord h+2*ord u := by
  have z := (n.order (by rw [padicValInt.mul w.quad (pow_ne_zero 2 w.nonzero.1),
    order_pow w.nonzero.1]) (mul_ne_zero w.quad (pow_ne_zero 2 w.nonzero.1))).2
  rwa [padicValInt.mul (pow_ne_zero 2 w.left) (pow_ne_zero 4 w.right),
    order_pow w.left,order_pow w.right] at z

#print axioms difference
#print axioms cancel_weight
#print axioms equal_terms

end
end SigmaAnhinga

/- Any drop with an unexpectedly large output order is small, and lands above the threshold. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma no_excess (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (r : ord d< ord c) (n : ord h+2*ord 3<2*ord d) (m : Deep p j t) :
    j+2*ord d≤ ord h+ord c := by
  by_contra! y₀
  have b := SigmaHolly.cost w r.le
  have a := cancel_weight w o r.le (by omega) m (k:=1) (by omega) y₀
  have q := equal_terms w a
  have := SigmaGannet.exact_order w r.le (by omega)
  omega

theorem drop_lower (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (g : Guard p e L d t) (r : ord d< ord c)
    (a : 2*ord 3≤ e) (n : ord h+e<2*ord d) :
    ord c ≤ ord d+e ∧ ord L < 4*ord d+e := by
  obtain ⟨j,m,f⟩ := g
  have := no_excess w o r (by omega) m
  constructor
  · omega
  by_contra! t₀
  have k : 2*j+2*ord d+e≥ ord L := by omega
  omega

lemma drop_interval (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (q : ¬ (p:ℤ) ∣ (a+1)*(x^2+x+1)-1)
    (g : Guard p e L d t) (r : ord d< ord c) (a : 2*ord 3≤ e) :
    ord L ≤ 2*(ord c+ord d)+e ∧
      (ord c ≤ ord d+e ∧ ord L < 4*ord d+e ∨ 2*(ord c+ord d) ≤ ord L+e) := by
  have u := drop_upper w o b q g r
  refine ⟨by omega,?_⟩
  by_cases m : ord h+e<2*ord d
  · exact .inl (drop_lower w o b g r a m)
  exact .inr (by omega)

#print axioms no_excess
#print axioms drop_lower
#print axioms drop_interval

end
end SigmaAnhinga

/- Above the dyadic error a rising edge cannot end far below one fourth of the leading order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma rise_axis (w : Contact c d h s x y a z u v) (k : ord c+ord 2< ord d) :
    2*z+d≠0 ∧ ord (2*z+d) = ord c+ord 2 := by
  have a : Deep p (ord c+ord 2+1) ((2*z+d)-(-(c*2*y))) := by
    rw [w.diff,show 2*(d*x-c*y)+d-(-(c*2*y))=d*(2*x+1) by ring]
    exact (Deep.of_le k).right _
  have i : (2:ℤ)≠0 := by decide
  have j := mul_ne_zero w.left i
  exact a.order (by
    rw [show ord (-(c*2*y))=ord (c*2*y) from congrArg (padicValNat p) (Int.natAbs_neg _),
      padicValInt.mul j w.value,padicValInt.mul w.left i,w.unit (by omega),add_zero])
    (neg_ne_zero.mpr (mul_ne_zero j w.value))

lemma rise_avoid (w : Contact c d h s x y a z u v) (k : ord c+ord 2< ord d) :
    ¬ Deep p (4*ord d+ord 2+1) ((d*s-2*h*y)*c^2) := by
  intro m
  obtain ⟨a,f⟩ := rise_axis w k
  have u₀ := w.norm_order (p:=p) (by omega)
  have b := w.total (p:=p)
  have y := m.mul (Deep.of_le (p:=p) (x:=u) le_rfl)
  rw [mul_right_comm,eq_neg_of_add_eq_zero_left w.slope,neg_mul] at y
  have v₀ := mul_ne_zero w.nonzero.2 w.left
  have e := mul_ne_zero v₀ a
  have q := (show Deep p (4*ord d+ord 2+1+ord u) (v*c*(2*z+d)*c^2)
    from dvd_neg.mp y).le (mul_ne_zero e (pow_ne_zero 2 w.left))
  rw [padicValInt.mul e (pow_ne_zero 2 w.left),order_pow w.left,padicValInt.mul v₀ a,
    padicValInt.mul w.nonzero.2 w.left,f] at q
  omega

theorem rise_interval (w : Contact c d h s x y a z u v) (o : Turn c d h s t x y)
    (b : ord h+2*ord c=ord L) (g : Guard p e L d t) (k : ord c+ord 2< ord d) :
    2*(ord d+ord c) ≤ ord L ∧ ord L ≤ 4*ord d+2*ord 2+e := by
  have := w.rise (p:=p) (by omega)
  refine ⟨by omega,?_⟩
  by_contra! b₀
  obtain ⟨j,m,u⟩ := g
  have a := Deep.of_le (p:=p) (x:=h) le_rfl
  have f := Deep.of_le (p:=p) (x:=c) le_rfl
  have i := Deep.of_le (p:=p) (x:=d) le_rfl
  apply rise_avoid w k
  rw [show (d*s-2*h*y)*c^2=t*d^3-h*c*d*(2*x+1) by rw [o];ring]
  exact ((m.mul (.of_le (order_pow w.right 3).ge)).down (by omega)).sub
    ((((a.mul f).mul i).right _).down (by omega))

#print axioms rise_axis
#print axioms rise_avoid
#print axioms rise_interval

end
end SigmaAnhinga

/- An input derivative of excessive order is incompatible with a steep drop landing close to the reflected order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma steep (w : Contact c d h s x y a z u v)
    (g : 0< ord d) (a : ord h≤2*ord d)
    (j : 3*ord d+ord 2 < ord h+ord c) (r : Deep p i s) :
    i+ord d ≤ ord h+ord 2 := by
  by_contra! b
  have h₀ := Deep.of_le (p:=p) (x:=h) le_rfl
  have d₀ := Deep.of_le (p:=p) (x:=d) le_rfl
  have c₀ := Deep.of_le (p:=p) (x:=c) le_rfl
  have v₀ : Deep p (ord h) v := by
    rw [w.cofactor]
    exact ((h₀.right _).sub (((r.right y).mul d₀).down (by omega))).add
      (((Deep.of_le (p:=p) (order_pow w.right 2).ge).left _).down a)
  have z₀ := SigmaGannet.shift (p:=p) w
  rw [min_eq_right (by omega : ord d≤ ord c)] at z₀
  have f := w.total (p:=p)
  have u₀ := v₀.le w.nonzero.2
  have t : Deep p (ord h+ord c+ord d) ((d*s-2*h*y)*u) := by
    rw [eq_neg_of_add_eq_zero_left w.slope]
    exact dvd_neg.mpr ((v₀.mul c₀).mul ((z₀.left 2).add d₀))
  have k : Deep p (ord h+ord 2+1) (d*s-2*h*y) := t.cancel (by omega) w.nonzero.1
  have l := ((d₀.mul r).down (by omega : ord h+ord 2+1≤ ord d+i)).sub k
  rw [sub_sub_cancel] at l
  have a₂ : (2:ℤ)≠0 := by decide
  have n := mul_ne_zero a₂ w.quad
  have q := l.le (mul_ne_zero n w.value)
  rw [padicValInt.mul n w.value,padicValInt.mul a₂ w.quad,w.unit g] at q
  omega

#print axioms steep

end
end SigmaAnhinga

/- After an increase to a high order the next order is close to the point of departure unless the fall itself is small. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep Contact order_pow)
open SigmaFern (Turn)
variable {p i j k e f g : ℕ} {a b c d h s x y z u v L t m n r U V Z A B R Y : ℤ}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma spike (w : Contact c d h s x y a z u v) (k : Contact d r b t y n A Z U V)
    (o : Turn c d h s t x y) (j : Turn d r b t R y n)
    (l : ord h+2*ord c=ord b+2*ord d) (f : ord b+2*ord d=ord L)
    (up : ord c < ord d) (big : ord L < 4*ord d)
    (q : ¬ (p:ℤ) ∣ (A+1)*(y^2+y+1)-1) (p₀ : ord 3=0)
    (g : Guard p e L r R) :
    ord c ≤ ord r ∧ (ord d ≤ ord r + e + ord 2 ∨ ord r ≤ ord c + ord 2) := by
  obtain ⟨m,v₀,b₀,_,_⟩ := SigmaPetrel.beyond w k o j l up (by omega) q p₀
  refine ⟨m,?_⟩
  by_contra! bad
  have a : 2*ord r ≤ ord b + e := by
    by_contra! n₀
    have := (drop_lower k j f g (by omega) (by omega) n₀).1
    omega
  have h₀ := w.rise up
  have r₀ := SigmaPetrel.upward w o up l (j:=min (ord d) (ord b-ord c))
    (by omega) (by omega)
  have := steep k (by omega) v₀ (by omega) r₀
  omega

#print axioms spike

end
end SigmaAnhinga

/- Local comparisons for the valuations of consecutive linear coefficients, including at the endpoints. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

def lev (p : ℕ) (X : ℕ → Point L t) (i : ℕ) := padicValInt p (C (X i))

structure End (p e : ℕ) (X : ℕ → Point L t) (k : ℕ) : Prop where
  path : Path X k
  guard : Guard p e L (C (X k)) (linear (X k).site)

lemma End.of_split (w : Path X k) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G (X k)) : End p (ord M) X k :=
  ⟨w,start_guard _ a m z s⟩

lemma End.down (w : End p e X k) (l : i< k) (r : lev p X (i+1) < lev p X i) :
    ord L ≤ 2*(lev p X i+lev p X (i+1))+e := by
  rw [mul_add]
  exact falls w.path w.guard l r

lemma End.up (w : End p e X k) (l : i< k) (r : lev p X i < lev p X (i+1)) :
    2*(lev p X i+lev p X (i+1))≤ ord L := by
  obtain ⟨⟨v,a⟩,_⟩ := edge w.path l
  have t : ord (h (X i).site)+2*lev p X i=ord L := total _
  have u : 2*lev p X (i+1)≤ ord (h (X i).site) := a.rise r
  omega

lemma End.drop (w : End p e X k) (l : i< k) (r : lev p X (i+1)< lev p X i)
    (a : 2*ord 3≤ e) :
    lev p X i ≤ lev p X (i+1)+e ∧ ord L<4*lev p X (i+1)+e ∨
      2*(lev p X i+lev p X (i+1)) ≤ ord L+e := by
  obtain ⟨⟨v,x⟩,y⟩ := edge w.path l
  exact (drop_interval x y (total _)
    (SigmaPetrel.unit _ _ (w.path i l) (X (i+1)).safe (Nat.zero_lt_of_lt r))
    (guards w.path w.guard l) r a).2

lemma End.rise (w : End p e X k) (l : i< k) (r : lev p X i+ord 2 < lev p X (i+1)) :
    ord L ≤ 4*lev p X (i+1)+2*ord 2+e := by
  obtain ⟨⟨v,x⟩,y⟩ := edge w.path l
  exact (rise_interval x y (total _) (guards w.path w.guard l) r).2

#print axioms End.of_split
#print axioms End.down
#print axioms End.up
#print axioms End.drop
#print axioms End.rise

end
end SigmaAnhinga

/- At a strict local maximum the two neighboring orders coincide unless the fall or the mismatch is small. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

lemma End.peak (w : End p e X k) (l : i+1< k)
    (r : lev p X i < lev p X (i+1)) (f : ord L < 4*lev p X (i+1)) :
    lev p X i ≤ lev p X (i+2) ∧ lev p X (i+2)< lev p X (i+1) ∧
    lev p X (i+1)+3*lev p X (i+2) ≤ ord L ∧
    (lev p X (i+1) ≤ lev p X (i+2)+e+ord 2 ∨ lev p X (i+2)≤ lev p X i+ord 2) := by
  have a := w.path i (by omega)
  have b := w.path (i+1) l
  obtain ⟨⟨v,x⟩,y⟩ := edge w.path (i:=i) (by omega)
  obtain ⟨⟨v',x'⟩,y'⟩ := edge w.path l
  have p₀ := SigmaPetrel.away _ _ _ a b (X i).good (X (i+1)).good (X (i+2)).good r
  have q := SigmaPetrel.unit _ _ b (X (i+2)).safe (Nat.zero_lt_of_lt r)
  have n := total (p:=p) (X (i+1)).site
  have t := spike x x' y y' ((total _).trans n.symm) n r f q p₀ (guards w.path w.guard l)
  have h := (SigmaPetrel.high_next _ _ _ a b (X i).good (X (i+1)).good (X (i+2)).good
    (X (i+2)).safe r f).2.2.1
  change lev p X (i+1) + 3*lev p X (i+2)≤ ord L at h
  exact ⟨t.1,by omega,h,t.2⟩

omit [Fact p.Prime] in
lemma last (l : 4*lev p X k≤ ord L+e)
    (h : i< k) (g : ord L+e<4*lev p X (i+1)) : i+1< k := by
  by_contra! b
  rw [show i+1=k by omega] at g
  omega

#print axioms End.peak
#print axioms last

end
end SigmaAnhinga

/- Every local order is nearly stationary, nearly reflected, or entering a neighborhood of the neutral order. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (move)

lemma final_order (x : Point L t) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G x) : move (4*ord (C x)) (ord L) ≤ ord M := by
  have r : Deep p (ord G) G := .of_le le_rfl
  have c : Deep p (ord G) (C x) := dvd_trans r s.base
  have i : Deep p (ord G+ord G) (h x.site) := dvd_trans (r.mul r) (by rw [←sq];exact s.high)
  have n : h x.site≠0 := by
    have y := height x.site
    intro u
    apply mul_ne_zero (pow_ne_zero 4 a) m
    rw [←z,←y,u,zero_mul]
  have c₀ := c.le x.site.nz
  have h₀ := i.le n
  have b : ord L = 4*ord G+ord M := by
    rw [z,padicValInt.mul (pow_ne_zero 4 a) m,order_pow a]
  have d : ord (h x.site)+2*ord (C x)=ord L := total x.site
  unfold move
  omega

theorem End.transition (w : End p e X k) (l : i< k) (a : 2*ord 3≤ e)
    (u : 4*lev p X k ≤ ord L+e) :
    move (lev p X i) (lev p X (i+1)) ≤ e+ord 2 ∨
    move (2*(lev p X i+lev p X (i+1))) (ord L) ≤ e+2*ord 2 ∨
    move (4*lev p X (i+1)) (ord L) ≤ 3*(e+ord 2) := by
  unfold move
  rcases lt_trichotomy (lev p X i) (lev p X (i+1)) with r|r|r
  · by_cases b : lev p X i+ord 2< lev p X (i+1)
    · have f := w.rise l b
      by_cases j : ord L+e < 4*lev p X (i+1)
      · have z := last u l j
        obtain ⟨_,v,h,y⟩ := w.peak z r (by omega)
        have q : ord L ≤ 2*(lev p X (i+1)+lev p X (i+2))+e := w.down z v
        have p₀ := w.up l r
        omega
      omega
    omega
  · omega
  have m := w.down l r
  have := w.drop l r a
  omega

theorem End.deviation (w : End p e X k) (l : i< k) :
    move (4*lev p X (i+1)) (ord L) ≤ move (4*lev p X i) (ord L) + 2*e := by
  unfold move
  rcases lt_trichotomy (lev p X i) (lev p X (i+1)) with r|r|r
  · have := w.up l r
    omega
  · omega
  have := w.down l r
  omega

#print axioms final_order
#print axioms End.transition
#print axioms End.deviation

end
end SigmaAnhinga

/- The error in the valuation bound is independent of the length of the intervening path. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (move)

theorem End.low (w : End p e X k) (u : i≤ j) (v : j≤ k)
    (a : lev p X j < lev p X i) :
    ord L ≤ 2*(lev p X i + lev p X j) + e := by
  induction u using Nat.decreasingInduction with
  | self => omega
  | of_succ i l ih =>
    have g : lev p X (i+1)≤ lev p X i := by
      by_contra! b
      exact a.not_ge (w.path.floor l v b)
    rcases lt_or_ge (lev p X j) (lev p X (i+1)) with r|r
    · have := ih r
      omega
    have := w.down (i:=i) (by omega) (by omega)
    omega

theorem End.envelope (w : End p e X k) (u : i≤ j) (v : j≤ k) :
    move (4*lev p X j) (ord L) ≤ move (4*lev p X i) (ord L) + 2*e := by
  unfold move
  induction j,u using Nat.le_induction with
  | base => omega
  | succ j l ih =>
    have b := ih (by omega)
    rcases lt_trichotomy (lev p X j) (lev p X (j+1)) with r|r|r
    · have := w.up v r
      omega
    · omega
    rcases lt_or_ge (lev p X (j+1)) (lev p X i) with f|f
    · have := w.low (by omega) v f
      omega
    omega

theorem End.movement (w : End p e X k) (u : i≤ j) (v : j≤ k) :
    2*move (lev p X i) (lev p X j) ≤ move (4*lev p X i) (ord L) + e := by
  have := w.envelope u v
  unfold move at *
  omega

#print axioms End.low
#print axioms End.envelope
#print axioms End.movement

end
end SigmaAnhinga

/- Product of the reduced numerator and denominator, with its exact prime orders. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaPetrel (gain gain_pos order_gain)
open SigmaGannet (move)

def ht (a b : ℤ) : ℤ := ((gain a.natAbs b.natAbs * gain b.natAbs a.natAbs:ℕ):ℤ)
def size (x : Point L t) := ht (C x^4) L

omit [Fact p.Prime] in
lemma ht_pos {a b : ℤ} (u : a≠0) (v : b≠0) : 0< ht a b := by
  unfold ht
  exact_mod_cast Nat.mul_pos (gain_pos (b:=b.natAbs) (Int.natAbs_pos.mpr u))
    (gain_pos (b:=a.natAbs) (Int.natAbs_pos.mpr v))

lemma ht_val {a b : ℤ} (u : a≠0) (v : b≠0) :
    ord (ht a b)=move (ord a) (ord b) := by
  have a₀ := Int.natAbs_pos.mpr u
  have b₀ := Int.natAbs_pos.mpr v
  have hp := (Fact.out : Nat.Prime p)
  change padicValNat p (ht a b).natAbs = _
  rw [ht,Int.natAbs_natCast,←Nat.factorization_def _ hp,Nat.factorization_mul
    (gain_pos a₀).ne' (gain_pos b₀).ne', Finsupp.add_apply,order_gain a₀ b₀,order_gain b₀ a₀,
    Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rfl

omit [Fact p.Prime] in
lemma nz (x : Point L t) : L≠0 := by
  rw [←height x.site]
  exact mul_ne_zero (SigmaHazel.leading x.site.model.cofactor (by rw [x.site.degree.two];decide))
    (pow_ne_zero _ x.site.nz)

omit [Fact p.Prime] in
lemma size_pos (x : Point L t) : 0< size x := ht_pos (pow_ne_zero 4 x.site.nz) (nz x)

lemma size_val (X : ℕ → Point L t) (i : ℕ) :
    ord (size (X i)) = move (4*lev p X i) (ord L) := by
  have f : C (X i)≠0 := (X i).site.nz
  rw [size,ht_val (pow_ne_zero 4 f) (nz (X i)),order_pow f]
  rfl

#print axioms ht_pos
#print axioms ht_val
#print axioms nz
#print axioms size_pos
#print axioms size_val

end
end SigmaAnhinga

/- Uniform divisibility of the reduced sizes and of each relative slope, without iterated error. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

omit [Fact p.Prime] in
theorem height_dvd (w : Path X k) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G (X k)) (u : i≤ j) (v : j≤ k) :
    size (X j) ∣ size (X i)*M^2 := by
  apply SigmaGannet.from_primes (size_pos _).ne'
  intro p hp
  apply Deep.of_le
  rw [padicValInt.mul (size_pos _).ne' (pow_ne_zero 2 m),order_pow m,size_val,size_val]
  exact (End.of_split w a m z s).envelope u v

omit [Fact p.Prime] in
theorem slope_dvd (w : Path X k) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G (X k)) (u : i≤ j) (v : j≤ k) :
    ht (C (X i)) (C (X j)) ^ 2 ∣ size (X i)*M := by
  have i₀ : C (X i)≠0 := (X i).site.nz
  have j₀ : C (X j)≠0 := (X j).site.nz
  have b := (ht_pos i₀ j₀).ne'
  apply SigmaGannet.from_primes (pow_ne_zero 2 b)
  intro p hp
  apply Deep.of_le
  rw [padicValInt.mul (size_pos _).ne' m,order_pow b,ht_val i₀ j₀,size_val]
  exact (End.of_split (p:=p) w a m z s).movement u v

#print axioms height_dvd
#print axioms slope_dvd

end
end SigmaAnhinga

/- A bound on total variation of a valley after subtracting a common lower bound. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open Finset
open SigmaGannet (move)

lemma shifted {w : ℕ → ℕ} {l a b c : ℕ}
    (v : ∀ i j, i< j → j≤ n → w i < w (i+1) → w (i+1) ≤ w j)
    (q : ∀ i≤ n,l ≤ 4*w i + a) (r : 4*w 0 ≤ l+b) (s : 4*w n ≤ l+c) :
    4*∑ i ∈ range n, move (w i) (w (i+1)) ≤ 2*a+b+c := by
  let f := fun i => 4*w i+a-l
  have h : ∀ i j, i< j → j≤ n → f i < f (i+1) → f (i+1) ≤ f j := by
    intro i j u t g
    have e := v i j u t (by unfold f at g;omega)
    unfold f
    omega
  obtain ⟨h₀,h₁⟩ := SigmaPetrel.variations h
  have y : 4*∑ i ∈ range n, move (w i) (w (i+1)) =
      (∑ i ∈ range n, (f (i+1)-f i)) + (∑ i ∈ range n, (f i-f (i+1))) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i u
    have l₀ := mem_range.mp u
    have x := q i l₀.le
    have z := q (i+1) l₀
    unfold f move
    omega
  rw [y]
  have b₀ : f 0≤ a+b := by unfold f;omega
  have c₀ : f n≤ a+c := by unfold f;omega
  omega

#print axioms shifted

end
end SigmaAnhinga

/- The fourth power of the total variation cost divides the initial reduced size cubed, up to a power of the terminal error. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open Finset
open SigmaPetrel (level)
open SigmaGannet (move cost_pos)

lemma spend_ord (w : End p e X (n+1)) (r : 4*lev p X (n+1)≤ ord L+e) :
    4*ord (cost X n:ℤ) ≤ 3*ord (size (X 0))+5*e := by
  let v := move (4*lev p X 0) (ord L)
  have l (i : ℕ) (u : i≤ n+1) : ord L ≤ 4*lev p X i+(v+2*e) := by
    have x := w.envelope (Nat.zero_le _) u
    change move (4*lev p X i) (ord L) ≤ v+2*e at x
    unfold move at x
    omega
  have x (i : ℕ) (u : i≤ n) : ord L ≤ 4*level p X i+(v+2*e) := by
    change ord L ≤ 4*min (lev p X i) (lev p X (i+1))+(v+2*e)
    have a := l i (by omega)
    have b := l (i+1) (by omega)
    omega
  have a : 4*level p X 0 ≤ ord L+v := by
    have k : level p X 0 ≤ lev p X 0 := min_le_left _ _
    unfold v move
    omega
  have b : 4*level p X n ≤ ord L+e :=
    le_trans (Nat.mul_le_mul_left 4 (min_le_right _ _)) r
  have y := shifted (w:=level p X)
    (fun i j i₀ j₀ => w.path.valley i₀ (by omega)) x a b
  have d := SigmaGannet.total_change (p:=p) X n
  have m : (cost X n:ℤ)≠0 := by exact_mod_cast (cost_pos X n).ne'
  rw [SigmaGannet.charge,padicValInt.mul (by decide : (3:ℤ)≠0) m] at d
  rw [size_val]
  change 4*ord (cost X n:ℤ) ≤ 3*v+5*e
  omega

omit [Fact p.Prime] in
theorem spend (w : Path X (n+1)) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G (X (n+1))) :
    (cost X n:ℤ)^4 ∣ size (X 0)^3*M^5 := by
  have b : (cost X n:ℤ)≠0 := by exact_mod_cast (cost_pos X n).ne'
  have f := (size_pos (X 0)).ne'
  apply SigmaGannet.from_primes (pow_ne_zero 4 b)
  intro p hp
  apply Deep.of_le
  rw [order_pow b,padicValInt.mul (pow_ne_zero 3 f) (pow_ne_zero 5 m),order_pow f,order_pow m]
  apply spend_ord (End.of_split w a m z s)
  have e := final_order (p:=p) _ a m z s
  unfold move at e
  unfold lev
  omega

#print axioms spend_ord
#print axioms spend

end
end SigmaAnhinga

/- After a fixed length the initial reduced size exceeds the total cost. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (cost_pos)
open SigmaLoft (bigger overhead stride factor induction_bound)

lemma drop_error {V H M : ℤ} (v : 0< V) (h : 0< H) (m : 0< M)
    (d : V^4 ∣ H^3*M^5) (b : (1000*M)^8≤ V) : V< H := by
  have a : 1 ≤ M := by omega
  have s : M^5 < V := by
    have i : M^5 ≤ M^8 := pow_le_pow_right₀ a (by decide)
    have j : M^8 < (1000*M)^8 := pow_lt_pow_left₀ (by omega) m.le (by decide)
    exact i.trans_lt (j.trans_le b)
  have q := Int.le_of_dvd (by positivity : 0< H^3*M^5) d
  by_contra! r
  have n := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (pow_le_pow_left₀ h.le r 3) s (by positivity) (pow_pos v 3)
  rw [←pow_succ] at n
  exact q.not_gt n

#print axioms drop_error

end
end SigmaAnhinga

/- Long paths spend strictly less than the reduced size of their first row. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (cost_pos)
open SigmaLoft (bigger overhead stride factor induction_bound)

theorem entry_aux (w : Path X (n+1)) (l : skip (k+1)+margin ≤ n) (d : 8 ≤ 2^(k+1)) :
    (cost X n:ℤ) < size (X 0) := by
  have p := SigmaRedpoll.sign w l
  obtain ⟨G,M,a,z,u,t⟩ := SigmaAlbatross.tail w l
  have m : 0< M := pos_of_mul_pos_right (z ▸ p : 0< G^4*M) (pow_pos a _).le
  rw [abs_of_pos m] at u
  have q : 5≤ margin := le_max_left ..
  have v : skip (k+1)+4 ≤ n+1 :=
    (Nat.add_le_add le_rfl ((show (4:ℕ)≤5 by decide).trans q)).trans (l.trans (Nat.le_succ _))
  apply drop_error (by exact_mod_cast cost_pos ..) (size_pos _) m (spend w a.ne' m.ne' z (t _ v le_rfl))
  exact (pow_le_pow_right₀ (show 1 ≤ 1000*M by omega) d).trans u

theorem entry : ∃ J : ℕ, ∀ {L : ℤ} {t n : ℕ} {X : ℕ → Point L t},
    Path X (n+1) → J ≤ n → (cost X n:ℤ) < size (X 0) := by
  refine ⟨skip (2+1)+margin,?_⟩
  intro L t n X w l
  exact entry_aux (k:=2) w l (by decide)

#print axioms entry_aux
#print axioms entry

end
end SigmaAnhinga

/- An absolute additive constant and the double logarithm of the initial reduced coefficient height bound the number of edges. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (cost_pos)
open SigmaLoft (bigger overhead stride factor induction_bound)

theorem length_bound : ∃ J : ℕ, ∀ {L : ℤ} {t K z : ℕ} {X : ℕ → Point L t},
    Path X K → (size (X 0)).natAbs ≤ z → K ≤ J + stride * Nat.clog 2 (Nat.clog 2 z) := by
  obtain ⟨y,d,e⟩ := bigger factor
  obtain ⟨N,q⟩ := entry
  refine ⟨max N (overhead y + 1),?_⟩
  intro L t K z X w l
  cases K with
  | zero => exact Nat.zero_le _
  | succ n =>
    by_cases f : N≤ n
    · have u : cost X n < (size (X 0)).natAbs := by
        have h := (q w f).trans_le Int.le_natAbs
        exact_mod_cast h
      have b := SigmaLoft.scale_bound l
      have g := induction_bound d e w (u.le.trans (b.trans (Nat.pow_le_pow_left d _)))
      exact (Nat.succ_le_succ g).trans (by
        rw [Nat.succ_eq_add_one, Nat.add_right_comm (overhead y) _ 1]
        exact Nat.add_le_add (le_max_right ..) le_rfl)
    exact (Nat.succ_le_of_lt (lt_of_not_ge f)).trans
      ((le_max_left ..).trans (Nat.le_add_right ..))

#print axioms length_bound

end
end SigmaAnhinga

/- At primes away from the terminal error and six there are exactly three possible types of transition. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (move)
variable {g : ℕ}

structure Regular (p g : ℕ) (X : ℕ → Point L t) (k : ℕ) : Prop extends End p 0 X k where
  small₂ : padicValInt p 2 = 0
  small₃ : padicValInt p 3 = 0
  weight : padicValInt p L = 4*g
  finish : lev p X k = g

lemma Regular.of_split (w : Path X k) (a : G≠0) (m : M≠0) (z : L=G^4*M)
    (s : Splits G (X k)) (b : ord 2=0) (r : ord 3=0) (f : ord M=0) :
    Regular p (ord G) X k := by
  have l : ord L=4*ord G := by
    rw [z,padicValInt.mul (pow_ne_zero 4 a) m,order_pow a,f,Nat.add_zero]
  have j := End.of_split (p:=p) w a m z s
  rw [f] at j
  refine ⟨j,b,r,l,?_⟩
  have d := final_order (p:=p) _ a m z s
  unfold move at d
  unfold lev
  omega

theorem Regular.step (w : Regular p g X k) (l : i< k) :
    lev p X i=lev p X (i+1) ∨
    lev p X i+lev p X (i+1)=2*g ∨
    lev p X i < g ∧ lev p X (i+1)=g := by
  have a := w.weight
  have b := w.finish
  have c := w.small₂
  have d := w.small₃
  have j := w.transition l (by omega) (by omega)
  unfold move at j
  by_cases z : lev p X (i+1)< lev p X i
  · have u := w.down l z
    have v := w.drop l z (by omega)
    omega
  omega

theorem Regular.jump (w : Regular p g X k) (l : i< k)
    (a : lev p X i < lev p X (i+1)) (f : g < lev p X (i+1)) :
    i+1 < k ∧ lev p X i + lev p X (i+1) = 2*g ∧ lev p X (i+2)=lev p X i := by
  have b := w.finish
  have c := w.weight
  have d := w.small₂
  have u : i+1< k := by
    by_contra! z
    rw [show i+1=k by omega] at f
    omega
  have j := w.step l
  have r := w.peak u a (by omega)
  exact ⟨u,by omega,by omega⟩

#print axioms Regular.of_split
#print axioms Regular.step
#print axioms Regular.jump

end
end SigmaAnhinga

/- Once a regular valuation reaches the central order it freezes. Until then its amplitude is invariant. -/

namespace SigmaAnhinga
noncomputable section
open SigmaHazel (Deep order_pow)
open SigmaPetrel (Path C Point)
open SigmaGannet (edge gap radius cost)
open SigmaFern (h linear height total)
open SigmaRedpoll (Splits skip margin)
variable {L G M : ℤ} {i j k t n p e : ℕ} {X : ℕ → Point L t}
variable [Fact p.Prime]
local notation "ord" => padicValInt p

open SigmaGannet (move)
variable {g : ℕ}

theorem Regular.values (w : Regular p g X k) (u : i≤ j) (v : j≤ k) :
    lev p X j=lev p X i ∨ lev p X j+lev p X i=2*g ∨ lev p X j=g := by
  induction j,u using Nat.le_induction with
  | base => exact .inl rfl
  | succ j u ih =>
    have a := ih (by omega)
    have b := w.step v
    omega

theorem Regular.fixed (w : Regular p g X k) (u : i≤ j) (v : j≤ k)
    (a : lev p X i=g) : lev p X j=g := by
  have d := w.values u v
  omega

theorem Regular.amplitude (w : Regular p g X k) (u : i≤ j) (v : j≤ k) :
    ord (size (X j))=ord (size (X i)) ∨ ord (size (X j))=0 := by
  rw [size_val,size_val,w.weight]
  have a := w.values u v
  unfold move
  omega

theorem Regular.exit (w : Regular p g X k) (l : i< k)
    (a : lev p X i≠g) (b : lev p X (i+1)=g) :
    lev p X i < g ∧ ∀ j, i < j → j ≤ k → lev p X j=g := by
  have d := w.step l
  exact ⟨by omega,fun _ u v => w.fixed u v b⟩

#print axioms Regular.values
#print axioms Regular.fixed
#print axioms Regular.amplitude
#print axioms Regular.exit

end
end SigmaAnhinga
