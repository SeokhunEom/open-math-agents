import SigmaAnhingaAll
import SigmaQuarticUniformAll

/-! The local order hypotheses and all four prime estimates for genuine sequences of split quartic paths. -/

/- The scaled contact equation at three excludes a contact of weight one. -/

namespace SigmaQuarticWeight
noncomputable section
open SigmaHazel (Contact)
open SigmaCypress (PrimeRow split scale tail norm multiple)
variable {a b c d h s x y z u v L A B : ℤ}
local notation "ord" => padicValInt 3

lemma tail_ne (p : PrimeRow x y a) (f : ¬3∣A) (g : ¬3∣B) :
    tail A B a x y ≠ A^2*B^2*y^2 := by
  intro e
  have m := congrArg (fun t : ℤ => (t:ZMod 3)) e
  change ((tail A B a x y:ℤ):ZMod 3) = ((A^2*B^2*y^2:ℤ):ZMod 3) at m
  unfold tail SigmaCypress.norm at m
  push_cast at m
  rw [p.left,p.right,p.factor] at m
  rw [←multiple] at f g
  generalize (A:ZMod 3)=r at f m
  generalize (B:ZMod 3)=t at g m
  fin_cases r <;> fin_cases t <;> contradiction

lemma obstruction (w : Contact c d h s x y a z u v) (p : PrimeRow x y a)
    (e : ord c=ord d) : h*u^2 ≠ c^2*d^4 := by
  intro he
  obtain ⟨A,r,f⟩ := split c w.left e.ge
  obtain ⟨B,t,g⟩ := split d w.right le_rfl
  have n := tail_ne p (mt f.mp (not_lt.mpr e.le)) (mt g.mp (lt_irrefl _))
  have b := scale w _ r t
  have i : u=(3^ord d)^2*norm A B x y := by
    conv_lhs => rw [w.norm,w.diff,t,r]
    unfold SigmaCypress.norm
    ring
  have l : h*(norm A B x y)^2=c^2*B^4 := by
    apply mul_left_cancel₀ (by positivity : ((3:ℤ)^ord d)^4≠0)
    conv_rhs at he => rw [t]
    rw [i] at he
    linear_combination he
  apply n
  apply mul_left_cancel₀ (pow_ne_zero 2 w.right)
  rw [←b, ←mul_assoc, mul_right_comm, l]
  conv_rhs => lhs; rw [t]
  conv_lhs => rw [r]
  ring

#print axioms tail_ne
#print axioms obstruction

end
end SigmaQuarticWeight

/- The obstruction applies to every interior contact of an admissible quartic path. -/

namespace SigmaQuarticWeight
noncomputable section
open SigmaHazel (Contact)
open SigmaCypress (PrimeRow split scale tail norm multiple)
variable {a b c d h s x y z u v L A B : ℤ}
local notation "ord" => padicValInt 3

open SigmaPetrel (Path Point C)
open SigmaAlbatross (weight lead nonzero)
open SigmaGannet (gap radius edge)
open SigmaFern (h)
variable {i k t : ℕ} {X : ℕ → Point L t}

theorem weight_ne (w : Path X k) (l : i+3 ≤ k) : weight X (i+1) ≠ 1 := by
  obtain ⟨⟨v,a⟩,_⟩ := edge w (i:=i+1) (by omega)
  have q := SigmaCypress.make (X (i+1)).site (X (i+2)).site (X (i+1)).good (X (i+2)).good
  have j := obstruction a q (SigmaKittiwake.interior w l)
  intro z
  apply j
  have r := nonzero (X (i+1))
  have s := nonzero (X (i+2))
  unfold weight lead SigmaAlbatross.norm at z
  have e : (h (X (i+1)).site:ℚ)*(radius X (i+1):ℚ)^2 =
      (C (X (i+1)):ℚ)^2*(C (X (i+2)):ℚ)^4 := by
    field_simp at z
    exact z
  exact_mod_cast e

#print axioms weight_ne

end
end SigmaQuarticWeight

/- Stability of order classes under multiplication by an integer, translations and reflections. -/

namespace SigmaQuarticPath
noncomputable section
open SigmaQuarticPlace
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a d e x y s t : R} {j k : ℤ}

omit [IsStrictOrderedRing R] in
lemma times (h : Tiny a x) (n : ℕ) : Tiny a (n*x) :=
  ⟨h.1.nat n,by rw [←mul_neg];exact h.2.nat n⟩

lemma same (h : Match a d x j) (b : Tiny a (y-x)) : Match a d y j := by
  unfold Match at *
  rw [show y-j*d=(y-x)+(x-j*d) by ring]
  exact b.add h

omit [IsStrictOrderedRing R] in
lemma scaled (h : Match a d x j) (n : ℕ) : Match a d (n*x) (n*j) := by
  unfold Match at *
  rw [Int.cast_mul,Int.cast_natCast,mul_assoc,←mul_sub]
  exact times h n

lemma diff (h : Match a d x j) (g : Match a d y k) : Match a d (x-y) (j-k) := by
  unfold Match at *
  rw [Int.cast_sub,sub_mul,sub_sub_sub_comm]
  exact h.sub g

omit [IsStrictOrderedRing R] in
lemma at_zero : Match a d x 0 ↔ Tiny a x := by simp [Match]

lemma at_one (h : 0≤ a) : Match a d d 1 := by simpa [Match] using Tiny.zero h

lemma shrink (h : Tiny a e) (b : |x|≤ e) : Tiny a x := h.down (b.trans (le_abs_self _))

lemma cancel (h : Good a (x-y)) (b : Good a y) : Good a x := by
  simpa only [sub_add_cancel] using h.add b

lemma strip (h : Match a d x j) (b : Good a x) : Good a (j*d) := by
  exact (h.2.add b).up (le_of_eq (by ring))

lemma stay (h : Match a d x j) (e : Tiny a t) (q : |y-x|≤ t) : Match a d y j :=
  same h (shrink e q)

lemma switch (h : Match a d x j) (e : Tiny a t) (q : |y+x|≤ t) : Match a d y (-j) :=
  same h.neg (shrink e (by simpa using q))

#print axioms times
#print axioms same
#print axioms scaled
#print axioms diff
#print axioms at_zero
#print axioms at_one
#print axioms shrink
#print axioms cancel
#print axioms strip
#print axioms stay
#print axioms switch

end
end SigmaQuarticPath

/- After neglecting the split error a level can stay or reflect. Only the positive side has an additional exit to zero. -/

namespace SigmaQuarticPath
noncomputable section
open SigmaQuarticPlace
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a d e x y s t : R} {j k : ℤ}

def Drift (e x y : R) := |y-x|≤ e ∨ |y+x|≤ e ∨ |y|≤ e ∧ -x≤ e

def Band (a d x : R) := Match a d x (-1) ∨ Match a d x 1 ∨ Match a d x 0

def Motion (a d x y : R) :=
  (Match a d x (-1) ∧ (Match a d y (-1) ∨ Match a d y 1)) ∨
  (Match a d x 1 ∧ Band a d y) ∨ (Match a d x 0 ∧ Match a d y 0)

lemma entry (h : 0< a) (x : R) :
    ∃ d, 0< d ∧ ¬Tiny a d ∧ Band a d x := by
  by_cases r : Tiny a x
  · exact ⟨a,h,fun g => g.2.impossible h,Or.inr (Or.inr (at_zero.mpr r))⟩
  have b : x≠0 := fun e => r (e.symm ▸ Tiny.zero h.le)
  rcases lt_or_gt_of_ne b with e|e
  · refine ⟨-x,neg_pos.mpr e,fun g => r (by simpa using g.neg),Or.inl ?_⟩
    simpa using (at_one (d:=-x) h.le).neg
  exact ⟨x,e,r,Or.inr (Or.inl (at_one h.le))⟩

lemma no_drop (v : 0< d) (b : ¬Tiny a d) (r : Match a d x (-1))
    (h : Tiny a e) (q : -x≤ e) : False := by
  have f : Good a x := h.2.up (neg_le.mp q)
  have l := strip r f
  exact b ⟨good h.1.base v.le,by simpa using l⟩

theorem motion (v : 0< d) (b : ¬Tiny a d) (r : Band a d x)
    (h : Tiny a e) (q : Drift e x y) : Motion a d x y := by
  rcases r with r|r|r
  · refine Or.inl ⟨r,?_⟩
    rcases q with q|q|q
    · exact Or.inl (stay r h q)
    · exact Or.inr (by simpa using switch r h q)
    exact (no_drop v b r h q.2).elim
  · refine Or.inr (Or.inl ⟨r,?_⟩)
    rcases q with q|q|q
    · exact Or.inr (Or.inl (stay r h q))
    · exact Or.inl (switch r h q)
    exact Or.inr (Or.inr (at_zero.mpr (shrink h q.1)))
  refine Or.inr (Or.inr ⟨r,?_⟩)
  rcases q with q|q|q
  · exact stay r h q
  · simpa using switch r h q
  exact at_zero.mpr (shrink h q.1)

omit [IsStrictOrderedRing R] in
lemma Motion.next (h : Motion a d x y) : Band a d y := by
  rcases h with ⟨_,p|p⟩|⟨_,p⟩|⟨_,p⟩
  · exact .inl p
  · exact .inr (.inl p)
  · exact p
  exact .inr (.inr p)

#print axioms entry
#print axioms no_drop
#print axioms motion
#print axioms Motion.next

end
end SigmaQuarticPath

/- Choose the amplitude once and use it throughout an infinite sequence. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {W : ℕ → Z u} {i : ℕ}

lemma amplitude (r : Clean p a) (h : Tiny a e) (f : ∀ i, Drift e (W i) (W (i+1))) :
    ∃ d, Large a d ∧ ∀ i, Motion a d (W i) (W (i+1)) := by
  obtain ⟨d,x,y,z⟩ := entry r.pos (W 0)
  have b (i : ℕ) : Band a d (W i) := by
    induction i with
    | zero => exact z
    | succ i g => exact (motion x y g h (f i)).next
  exact ⟨d,⟨x,y⟩,fun i => motion x y (b i) h (f i)⟩

lemma coefficient (h : Models p a d v) (b : x≠0) (f : ord p x = 4*t+e)
    (s : Tiny a e) (r : Match a d t j) : v.At x (4*j) := by
  apply (h.exactOrder b).mpr
  have g := scaled r 4
  norm_num at g
  exact same g (by rw [f,add_sub_cancel_left];exact s)

lemma ratio (h : Models p a d v) (b : x≠0) (f : ord p x = t-e)
    (r : Match a d t j) {k : ℤ} (s : Match a d e k) : v.At x (j-k) := by
  apply (h.exactOrder b).mpr
  rw [f]
  exact diff r s

lemma move (h : Models p a d v) (b : Basic A) (f : ord p A.b = 4*t+c)
    (g : ord p A.m = t-e) (s : Tiny a c) (r : Motion a d t e) : Move v A := by
  have L := fun {j : ℤ} => coefficient (j:=j) h b.b f s
  have H := fun {j k : ℤ} => ratio (j:=j) (k:=k) h b.m g
  rcases r with ⟨z,r|r⟩|⟨z,r|r|r⟩|⟨z,r⟩
  · exact .inl ⟨L z,.inl (H z r)⟩
  · exact .inl ⟨L z,.inr (H z r)⟩
  · exact .inr (.inl ⟨L z,.inr (.inr (H z r))⟩)
  · exact .inr (.inl ⟨L z,.inl (H z r)⟩)
  · exact .inr (.inl ⟨L z,.inr (.inl (H z r))⟩)
  exact .inr (.inr ⟨L z,H z r⟩)

#print axioms amplitude
#print axioms coefficient
#print axioms ratio
#print axioms move

end
end SigmaQuarticPath

/- The integral derivative guard supplies the two slope inequalities in the local classification. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {W : ℕ → Z u} {i : ℕ}

def Guard (e b t : Z u) := b≤ t+e ∨ b≤2*t+e

lemma guard_lower (r : Match a d b (2*j)) (s : Tiny a e) (g : Guard e b t)
    (v : 0≤ d) (k : 0≤ j) : Lower a d t j := by
  have h := r.1.add s.2
  push_cast at h
  have q : 0≤(j : Z u)*d := mul_nonneg (by exact_mod_cast k) v
  rcases g with g|g
  · exact h.up (by linarith)
  exact Good.half (h.up (by linarith))

lemma guard_at (h : Models p a d v) (l : Large a d) (s : Tiny a e)
    (r : v.At A.b (2*j)) (k : 0≤ j) (g : A.l=0 ∨ Guard e (ord p A.b) (ord p A.l)) :
    v.Ge A.l j := by
  by_cases p : A.l=0
  · rw [p]
    unfold Scale.Ge
    rw [map_zero]
    exact zero_le
  exact (h.ge p).mpr (guard_lower (h.order r) s (g.resolve_left p) l.pos.le k)

lemma integral (h : Models p a d v) (r : Clean p a) (k : 0≤ ord p x) : v.Ge x 0 := by
  by_cases g : x=0
  · rw [g]
    unfold Scale.Ge
    rw [map_zero]
    exact zero_le
  exact (h.ge g).mpr (by simpa using good r.pos.le k)

lemma prime (h : Models p a d v) (r : Clean p a) (n : y≠0)
    (f : ord p y=0 ∨ t=0) (g : ord p x=4*t+e) (b : x≠0)
    (s : Tiny a e) (q : ¬v.At x 0) : v.At y 0 := by
  rcases f with f|f
  · apply (h.exactOrder n).mpr
    simpa [f] using Tiny.zero r.pos.le
  apply (q _).elim
  apply (h.exactOrder b).mpr
  simpa [g,f] using s

#print axioms guard_lower
#print axioms guard_at
#print axioms integral
#print axioms prime

end
end SigmaQuarticPath

/- Explicit arithmetic input for the trace construction. The auxiliary error is four times a sum of three integer orders. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {W : ℕ → Z u} {i : ℕ}

def error (m r s : ℤ) := 4*(|m|+|r|+2* |s|)

def slack (p : ℕ) (M : ℚ) := error (padicValRat p M) (padicValRat p 2) (padicValRat p 3)

def extra (p : Pr) (M : Q u) := 4*(|ord p M|+|ord p (2 : Q u)|+2* |ord p (3 : Q u)|)

lemma extra_eq (p : Pr) (u : Ultrafilter ℕ) (M : ℕ → ℚ) :
    z u (fun n => slack (p n) (M n)) = extra p (q u M) := by
  change _ = 4*(|z u (fun i => padicValRat (p i) (M i))|+
    |z u (fun i => padicValRat (p i) 2)|+2* |z u (fun i => padicValRat (p i) 3)|)
  rw [←SigmaQuarticUniform.zabs,←SigmaQuarticUniform.zabs,←SigmaQuarticUniform.zabs]
  rfl

lemma extra_tiny (r : Clean p a) (t : Tiny a (ord p x)) : Tiny a (extra p x) := by
  have b : Tiny a (ord p (2 : Q u)) := by simpa using r.small 2
  have c : Tiny a (ord p (3 : Q u)) := by simpa using r.small 3
  simpa [extra] using times ((t.abs.add b.abs).add (times c.abs 2)) 4

structure Input (p : ℕ) (M : ℚ) (A B : Row ℚ) (x y : ℤ) : Prop where
  level : padicValRat p A.b = 4*x+padicValRat p M
  slope : padicValRat p A.m = x-y
  change : Drift (slack p M) x y
  sample : 0≤ padicValRat p A.sample
  qin : 0≤ padicValRat p A.q
  qout : 0≤ padicValRat p B.q
  unit : padicValRat p B.q=0 ∨ x=0
  guard : A.l=0 ∨ padicValRat p A.b≤ padicValRat p A.l+slack p M ∨
    padicValRat p A.b≤2*padicValRat p A.l+slack p M

structure Control (p : Pr) (M : Q u) (A B : Row (Q u)) (x y : Z u) : Prop where
  level : ord p A.b = 4*x+ord p M
  slope : ord p A.m = x-y
  change : Drift (extra p M) x y
  sample : 0≤ ord p A.sample
  qin : 0≤ ord p A.q
  qout : 0≤ ord p B.q
  unit : ord p B.q=0 ∨ x=0
  guard : A.l=0 ∨ Guard (extra p M) (ord p A.b) (ord p A.l)

#print axioms extra_eq
#print axioms extra_tiny

end
end SigmaQuarticPath

/- Lifting explicit integer comparisons to a sequence of primes preserves the one-sided exit rule. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {W : ℕ → Z u} {i : ℕ}
open SigmaQuarticUniform
variable {m : ℕ → ℚ} {X Y : ℕ → Row ℚ} {f g s : ℕ → ℤ}

lemma drift_lift (h : ∀ᶠ i in u, Drift (s i) (f i) (g i)) :
    Drift (z u s) (z u f) (z u g) := by
  simp only [Drift,Ultrafilter.eventually_or,Filter.eventually_and] at h
  rcases h with h|h|⟨h,k⟩
  · left
    have b := (z_le (x:=fun i => |g i-f i|) (y:=s) (u:=u)).mpr h
    rw [zabs] at b
    exact b
  · right;left
    have b := (z_le (x:=fun i => |g i+f i|) (y:=s) (u:=u)).mpr h
    rw [zabs] at b
    exact b
  right;right
  exact ⟨by rw [←zabs];exact z_le.mpr h,z_le.mpr k⟩

lemma control (h : ∀ᶠ i in u, Input (p i) (m i) (X i) (Y i) (f i) (g i)) :
    Control p (q u m) (row u X) (row u Y) (z u f) (z u g) := by
  constructor
  · exact Germ.coe_eq.mpr (h.mono fun i e => e.level)
  · exact Germ.coe_eq.mpr (h.mono fun i e => e.slope)
  · rw [←extra_eq]
    exact drift_lift (h.mono fun i e => e.change)
  · exact z_le.mpr (h.mono fun i e => e.sample)
  · exact z_le.mpr (h.mono fun i e => e.qin)
  · exact z_le.mpr (h.mono fun i e => e.qout)
  · rcases Ultrafilter.eventually_or.mp (h.mono fun i e => e.unit) with l|l
    · exact .inl (Germ.coe_eq.mpr l)
    exact .inr (Germ.coe_eq.mpr l)
  have l := h.mono fun i e => e.guard
  simp only [Ultrafilter.eventually_or] at l
  rw [←extra_eq]
  rcases l with l|l|l
  · exact .inl (Germ.coe_eq.mpr l)
  · exact .inr (.inl (z_le.mpr l))
  exact .inr (.inr (z_le.mpr l))

#print axioms drift_lift
#print axioms control

end
end SigmaQuarticPath

/- Sufficient conditions for one contact to satisfy every hypothesis of the local order table. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {W : ℕ → Z u} {i : ℕ}
open SigmaQuarticUniform
variable {m : ℕ → ℚ} {X Y : ℕ → Row ℚ} {f g s : ℕ → ℤ}

lemma ready (h : Models p a d v) (r : Clean p a) (l : Large a d)
    (g : Step A B) (n : B.q≠0) (s : Tiny a (ord p x)) (c : Control p x A B t e)
    (w : Motion a d t e) : Ready v A B where
  toStep := g
  move := move h g.toBasic c.level c.slope s w
  qi := integral h r c.qin
  qo := integral h r c.qout
  qo' := prime h r n c.unit c.level g.toBasic.b s
  sampleInt := integral h r c.sample
  low := fun z => guard_at (j:=2) h l (extra_tiny r s) z (by decide) c.guard
  equal := fun z => guard_at (j:=0) h l (extra_tiny r s) z (by decide) c.guard

lemma qzero {X : ℕ → ℚ} : q u X=0 ↔ ∀ᶠ n in u, X n=0 := Germ.coe_eq

lemma lift_basic (h : ∀ᶠ i in u, Basic (X i)) : Basic (row u X) where
  b := q_ne.mpr (h.mono fun _ r => r.b)
  d := q_ne.mpr (h.mono fun _ r => r.d)
  m := q_ne.mpr (h.mono fun _ r => r.m)
  slope := Germ.coe_eq.mpr (h.mono fun _ r => r.slope)
  constant := Germ.coe_eq.mpr (h.mono fun _ r => r.constant)

lemma lift_step (h : ∀ᶠ i in u, Step (X i) (Y i)) : Step (row u X) (row u Y) where
  toBasic := lift_basic (h.mono fun _ r => r.toBasic)
  lead := Germ.coe_eq.mpr (h.mono fun _ r => r.lead)
  axis := Germ.coe_eq.mpr (h.mono fun _ r => r.axis)
  last := Germ.coe_eq.mpr (h.mono fun _ r => r.last)
  touch := Germ.coe_eq.mpr (h.mono fun _ r => r.touch)

#print axioms ready
#print axioms qzero
#print axioms lift_basic
#print axioms lift_step

end
end SigmaQuarticPath

/- A single family of ordinary integer inputs suffices to construct the required traces. -/

namespace SigmaQuarticPath
noncomputable section
open Filter SigmaQuarticLocal SigmaQuarticPlace SigmaQuarticUniform
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ}
variable {p : Pr} {a d : Z u} {i : ℕ}

structure Family (u : Ultrafilter ℕ) (M : ℕ → ℚ) (Y : ℕ → ℕ → Row ℚ) where
  index : ℕ → ℕ → ℕ → ℤ
  step : ∀ i, ∀ᶠ n in u, Step (Y i n) (Y (i+1) n)
  input : ∀ i, ∀ᶠ n in u, ∀ r : ℕ, Nat.Prime r →
    Input r (M n) (Y i n) (Y (i+1) n) (index i n r) (index (i+1) n r)
  sample : ∀ i, ∀ᶠ n in u, (Y i n).q≠0
  weight : ∀ i, ∀ᶠ n in u, (Y i n).U≠1

def Family.level (h : Family u M Y) (p : Pr) (i : ℕ) := z u (fun n => h.index i n (p n))

lemma Family.control (h : Family u M Y) (p : Pr) (i : ℕ) :
    Control p (q u M) (SigmaQuarticUniform.rows u Y i) (SigmaQuarticUniform.rows u Y (i+1))
      (h.level p i) (h.level p (i+1)) := by
  apply SigmaQuarticPath.control
  filter_upwards [h.input i] with n k
  exact k _ (p n).property

lemma Family.basic (h : Family u M Y) (i : ℕ) : Basic (SigmaQuarticUniform.rows u Y i) :=
  (lift_step (h.step i)).toBasic

lemma Family.ne (h : Family u M Y) (i : ℕ) : (SigmaQuarticUniform.rows u Y i).U≠1 :=
  sub_ne_zero.mp (q_ne.mpr ((h.weight i).mono fun _ e => sub_ne_zero.mpr e))

theorem Family.supply (h : Family u M Y) : Supply u M Y := by
  intro p a r s
  obtain ⟨d,l,w⟩ := amplitude (W:=h.level p) r (extra_tiny r s)
    (fun i => (h.control p i).change)
  refine ⟨d,l,?_⟩
  intro F Γ _ _ _ v m i
  exact ready m r l (lift_step (h.step i)) (q_ne.mpr (h.sample _)) s (h.control p i) (w i)

#print axioms Family.control
#print axioms Family.basic
#print axioms Family.ne
#print axioms Family.supply

end
end SigmaQuarticPath

/- Read a contact row directly from the normalized polynomial coefficients of the original path. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}

def read (X : ℕ → Point L t) (i : ℕ) : Row ℚ :=
  ⟨lead (X i),first (X i),last (X i),(X i).site.q,touch X i,slope X i⟩

lemma read_q (X : ℕ → Point L t) (i : ℕ) : (read X i).q≠0 := by
  change ((X i).site.q:ℚ)≠0
  exact_mod_cast (X i).site.positive

lemma read_sample (X : ℕ → Point L t) (i : ℕ) :
    (read X i).sample = (((X i).site.a+1:ℕ):ℚ) := by
  have z := SigmaAlbatross.coord (X i) 0
  simp only [mul_zero,add_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at z
  unfold Row.sample read
  push_cast
  exact congrArg (·+1) z

lemma read_norm (X : ℕ → Point L t) (i : ℕ) :
    (read X i).D=norm X i := by
  change touch X i^2+touch X i+1=norm X i
  unfold touch SigmaAlbatross.norm radius
  have x := nonzero (X (i+1))
  push_cast
  field_simp

lemma read_touch (X : ℕ → Point L t) (i : ℕ) :
    (read X i).m*(read X i).T=(read X (i+1)).q := by
  change slope X i*(((X i).site.q:ℚ)-touch X i)=(X (i+1)).site.q
  have x := nonzero (X i)
  have y := nonzero (X (i+1))
  unfold SigmaAlbatross.slope touch gap
  push_cast
  field_simp
  ring

lemma read_weight (X : ℕ → Point L t) (i : ℕ) :
    (read X i).U=weight X i := by
  unfold Row.U
  rw [read_norm]
  rfl

#print axioms read_q
#print axioms read_sample
#print axioms read_norm
#print axioms read_touch
#print axioms read_weight

end
end SigmaQuarticSource

/- Recover the local step equations from the quartic polynomial identities, before any choice of prime. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}

lemma of_link {A B : Row ℚ} (x : A.m*A.T=B.q)
    (g : SigmaAlbatross.Link A.b A.l A.k B.b B.l B.k A.m A.w A.D A.U) : Step A B where
  b := g.pos.ne'
  d := g.positive.1.ne'
  m := g.nz
  slope := by
    have h := g.axis
    have l := g.slope
    unfold Row.U at h l
    unfold Row.Z
    linear_combination h+l
  constant := by
    have h := g.left
    unfold Row.U at h
    unfold Row.Z
    linear_combination h
  lead := g.lead.symm
  axis := g.slope
  last := by linear_combination g.right
  touch := x

lemma read_step (e : 0< L) (w : Path X k) (f : i< k) :
    Step (read X i) (read X (i+1)) := by
  apply of_link (read_touch X i)
  rw [read_norm,read_weight]
  exact SigmaAlbatross.link e w f

lemma read_ne (w : Path X k) (e : i+3≤ k) : (read X (i+1)).U≠1 :=
  (read_weight X (i+1)).symm ▸ SigmaQuarticWeight.weight_ne w e

#print axioms of_link
#print axioms read_step
#print axioms read_ne

end
end SigmaQuarticSource

/- Integer orders of the normalized coordinates, expressed at the center determined by the terminal split. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

def level (p : ℕ) (G : ℤ) (X : ℕ → Point L t) (i : ℕ) : ℤ :=
  (padicValInt p G:ℤ) - (lev p X i:ℤ)

lemma lead_order (X : ℕ → Point L t) (i : ℕ) :
    padicValRat p (read X i).b = (ord L:ℤ)-4*lev p X i := by
  have c := nonzero (X i)
  have b := SigmaAlbatross.scaled (X i)
  have f : lead (X i)=(L:ℚ)/(C (X i):ℚ)^4 := (eq_div_iff (pow_ne_zero 4 c)).mpr b
  have n : (L:ℚ)≠0 := by exact_mod_cast SigmaAnhinga.nz (X i)
  change padicValRat p (lead (X i)) = _
  rw [f,padicValRat.div n (pow_ne_zero 4 c),padicValRat.pow,padicValRat.of_int,padicValRat.of_int]
  norm_num [lev]

lemma lead_split (X : ℕ → Point L t) (i : ℕ) (q : L=G^4*M) (a : G≠0) (b : M≠0) :
    padicValRat p (read X i).b=4*level p G X i+padicValRat p (M:ℚ) := by
  rw [lead_order,padicValRat.of_int]
  have r : ord L=4*ord G+ord M := by
    rw [q,padicValInt.mul (pow_ne_zero 4 a) b,order_pow a]
  unfold level
  omega

lemma slope_order (X : ℕ → Point L t) (i : ℕ) (G : ℤ) :
    padicValRat p (read X i).m=level p G X i-level p G X (i+1) := by
  change padicValRat p ((C (X (i+1)):ℚ)/(C (X i):ℚ)) = _
  rw [padicValRat.div (nonzero _) (nonzero _),padicValRat.of_int,padicValRat.of_int]
  unfold level lev
  omega

#print axioms lead_order
#print axioms lead_split
#print axioms slope_order

end
end SigmaQuarticSource

/- An active level at any index forces every prime sample, including the next one, to be a unit. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

omit [Fact p.Prime] in
lemma sample_order (p : ℕ) (X : ℕ → Point L t) (i : ℕ) :
    0≤ padicValRat p (read X i).sample := by
  rw [read_sample,padicValRat.of_nat]
  exact Int.natCast_nonneg _

omit [Fact p.Prime] in
lemma q_order (p : ℕ) (X : ℕ → Point L t) (i : ℕ) :
    0≤ padicValRat p (read X i).q := by
  change 0≤ padicValRat p ((X i).site.q:ℚ)
  rw [padicValRat.of_nat]
  exact Int.natCast_nonneg _

lemma small_prime (X : ℕ → Point L t) (i j : ℕ) (h : lev p X i≠0) :
    padicValRat p (read X j).q=0 := by
  have r := SigmaPetrel.less (p:=p) (X i).site (X j).safe.2.2.2 (Nat.pos_of_ne_zero h)
  have k : ¬p∣(X j).site.q :=
    fun d => r.ne ((Nat.prime_dvd_prime_iff_eq Fact.out (X j).safe.2.1).mp d)
  change padicValRat p ((X j).site.q:ℚ) = 0
  rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd k,Int.natCast_zero]

lemma unit_order (e : Splits G (X k)) (i j : ℕ) :
    padicValRat p (read X j).q=0 ∨ level p G X i=0 := by
  by_cases h : lev p X i=0
  · by_cases f : lev p X k=0
    · have a : Deep p (ord G) (C (X k)) := dvd_trans (Deep.of_le (p:=p) (x:=G) le_rfl) e.base
      have b := a.le (X k).site.nz
      change ord (C (X k))=0 at f
      exact .inr (by unfold level;omega)
    exact .inl (small_prime X k j f)
  exact .inl (small_prime X i j h)

#print axioms sample_order
#print axioms q_order
#print axioms small_prime
#print axioms unit_order

end
end SigmaQuarticSource

/- Control of all fixed steps from just the final split, allowing errors at 2 and 3. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

def fee (p : ℕ) (M : ℤ) := padicValInt p M + 2*padicValInt p 3

omit [Fact p.Prime] in
lemma slack_eq (p : ℕ) (M : ℤ) :
    slack p (M:ℚ)=4*((fee p M:ℤ)+padicValInt p 2) := by
  have h : padicValRat p 2=(padicValInt p 2:ℤ) := by simpa using padicValRat.of_int (p:=p) (z:=2)
  have k : padicValRat p 3=(padicValInt p 3:ℤ) := by simpa using padicValRat.of_int (p:=p) (z:=3)
  unfold slack error fee
  rw [h,k,padicValRat.of_int]
  simp only [abs_of_nonneg (Int.natCast_nonneg _)]
  omega

omit [Fact p.Prime] in
lemma slack_le (p : ℕ) (M : ℤ) : (fee p M:ℤ) ≤ slack p (M:ℚ) := by
  rw [slack_eq]
  omega

lemma terminal (w : Path X k) (q : L=G^4*M) (a : G≠0) (b : M≠0) (e : Splits G (X k)) :
    End p (fee p M) X k ∧ 4*lev p X k≤ ord L+fee p M := by
  obtain ⟨h,z⟩ := End.of_split (p:=p) w a b q e
  obtain ⟨j,t,x⟩ := z
  have r := SigmaAnhinga.final_order (p:=p) _ a b q e
  unfold SigmaGannet.move at r
  unfold fee lev
  exact ⟨⟨h,j,t,by omega⟩,by omega⟩

#print axioms slack_eq
#print axioms slack_le
#print axioms terminal

end
end SigmaQuarticSource

/- The three approximate moves, with a one-sided sign restriction on the exit to zero. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

open SigmaGannet (move)

lemma arithmetic {x y g m e v l : ℕ} (a : l=4*g+m) (b : m≤ e)
    (d : y< x → (x≤ y+e ∧ l<4*y+e) ∨ 2*(x+y)≤ l+e)
    (f : move x y≤ e+v ∨ move (2*(x+y)) l≤ e+2*v ∨ move (4*y) l≤3*(e+v)) :
    Drift (4*((e:ℤ)+v)) ((g:ℤ)-x) ((g:ℤ)-y) := by
  unfold SigmaGannet.move at f
  unfold Drift
  rcases f with f|f|f
  · left
    rw [abs_le]
    omega
  · right;left
    rw [abs_le]
    omega
  right;right
  rw [abs_le]
  by_cases h : y< x
  · have := d h
    omega
  omega

lemma read_move (w : Path X k) (q : L=G^4*M) (a : G≠0) (b : M≠0)
    (e : Splits G (X k)) (l : i< k) :
    Drift (slack p (M:ℚ)) (level p G X i) (level p G X (i+1)) := by
  obtain ⟨h,f⟩ := terminal (p:=p) w q a b e
  have r : ord L=4*ord G+ord M := by
    rw [q,padicValInt.mul (pow_ne_zero 4 a) b,order_pow a]
  have m : 2*ord 3≤ fee p M := by unfold fee;omega
  rw [slack_eq]
  exact arithmetic r (by unfold fee;omega) (fun k => h.drop l k m) (h.transition l m f)

#print axioms arithmetic
#print axioms read_move

end
end SigmaQuarticSource

/- Passing to the prime coordinate preserves the derivative lower bound. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

lemma correction (X : ℕ → Point L t) (i : ℕ) (e : 0< L) :
    padicValRat p (lead (X i)) ≤ padicValRat p (2*lead (X i)*((X i).site.q:ℚ)) := by
  have z := (SigmaAlbatross.lead_pos e (X i)).ne'
  have t : (2:ℚ)≠0 := by norm_num
  have s : ((X i).site.q:ℚ)≠0 := read_q X i
  have b : 0≤ padicValRat p 2 := by
    simpa using (show 0≤ padicValRat p ((2:ℕ):ℚ) by rw [padicValRat.of_nat];omega)
  have q : 0≤ padicValRat p ((X i).site.q:ℚ) := q_order p X i
  rw [padicValRat.mul (mul_ne_zero t z) s,padicValRat.mul t z]
  omega

lemma before_shift {x y : ℚ} {b e : ℤ} (m : 0≤ e) (q : b≤ padicValRat p y)
    (h : x≠0 → b≤ padicValRat p x+e ∨ b≤2*padicValRat p x+e) :
    x-y=0 ∨ b≤ padicValRat p (x-y)+e ∨ b≤2*padicValRat p (x-y)+e := by
  by_cases r : x=0
  · rw [r,zero_sub,padicValRat.neg]
    exact .inr (.inl (by omega))
  by_cases s : x-y=0
  · exact .inl s
  have t := padicValRat.min_le_padicValRat_add (p:=p) (q:=x) (r:=-y)
    (by rwa [←sub_eq_add_neg])
  rw [padicValRat.neg,← sub_eq_add_neg] at t
  have j := h r
  right
  omega

#print axioms correction
#print axioms before_shift

end
end SigmaQuarticSource

/- Use the full backward guard from the terminal split in normalized coordinates. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

lemma read_guard (e : 0< L) (h : End p (fee p M) X k) (v : i< k) :
    (read X i).l=0 ∨ padicValRat p (read X i).b ≤ padicValRat p (read X i).l + slack p M ∨
      padicValRat p (read X i).b ≤ 2*padicValRat p (read X i).l + slack p M := by
  have a := slack_le p M
  have u := SigmaAnhinga.guards h.path h.guard v.le
  have d : 0≤ slack p (M:ℚ) := (Int.natCast_nonneg _).trans a
  apply before_shift (x:=(linear (X i).site:ℚ)/(C (X i):ℚ)) d (correction X i e)
  intro x
  have y : (linear (X i).site:ℚ)≠0 := (div_ne_zero_iff.mp x).1
  obtain ⟨j,s,r⟩ := u
  have t := s.le (by exact_mod_cast y)
  change padicValRat p (read X i).b ≤ _ ∨ padicValRat p (read X i).b ≤ _
  rw [lead_order,padicValRat.div y (nonzero _),padicValRat.of_int,padicValRat.of_int]
  unfold lev
  omega

#print axioms read_guard

end
end SigmaQuarticSource

/- A genuine quartic path with a terminal split satisfies the finite input at every step and every rational prime. -/

namespace SigmaQuarticSource
noncomputable section
open SigmaQuarticLocal SigmaQuarticPath
open SigmaPetrel (Point C Path)
open SigmaAlbatross (lead first last slope touch norm weight nonzero)
open SigmaGannet (gap radius)
open SigmaRedpoll (Splits)
variable {L G M : ℤ} {k t i p : ℕ} {X : ℕ → Point L t}
open SigmaAnhinga (lev End)
open SigmaFern (linear)
open SigmaHazel (Deep order_pow)
local notation "ord" => padicValInt p
variable [Fact p.Prime]

theorem read_input (w : Path X k) (q : L=G^4*M) (a : 0< G) (b : 0< M)
    (e : Splits G (X k)) (l : i< k) :
    Input p M (read X i) (read X (i+1)) (level p G X i) (level p G X (i+1)) where
  level := lead_split X i q a.ne' b.ne'
  slope := slope_order X i G
  change := read_move w q a.ne' b.ne' e l
  sample := sample_order p X i
  qin := q_order p X i
  qout := q_order p X (i+1)
  unit := unit_order e i (i+1)
  guard := read_guard (by rw [q];positivity) (terminal w q a.ne' b.ne' e).1 l

structure Sample where
  L : ℤ
  t : ℕ
  X : ℕ → Point L t
  length : ℕ
  path : Path X length
  G : ℤ
  M : ℤ
  posG : 0< G
  posM : 0< M
  split : L=G^4*M
  finish : Splits G (X length)

lemma Sample.positive (s : Sample) : 0< s.L := by
  rw [s.split]
  exact mul_pos (pow_pos s.posG _) s.posM

def Sample.row (s : Sample) (i : ℕ) := read s.X (i+1)
def Sample.level (s : Sample) (i p : ℕ) := SigmaQuarticSource.level p s.G s.X (i+1)

lemma Sample.input (s : Sample) (l : i+1< s.length) (r : ℕ) (e : Nat.Prime r) :
    Input r s.M (s.row i) (s.row (i+1)) (s.level i r) (s.level (i+1) r) := by
  let : Fact r.Prime := ⟨e⟩
  exact read_input s.path s.split s.posG s.posM s.finish l

#print axioms read_input
#print axioms Sample.positive
#print axioms Sample.input

end
end SigmaQuarticSource

/- An arbitrary sequence of longer and longer split paths supplies the local hypotheses, including the weight obstruction. -/

namespace SigmaQuarticSource
noncomputable section
open Filter SigmaQuarticLocal SigmaQuarticPath SigmaQuarticUniform
variable {u : Ultrafilter ℕ} {s : ℕ → Sample} {i : ℕ}

def tracks (s : ℕ → Sample) (i n : ℕ) := (s n).row i
def factor (s : ℕ → Sample) (n : ℕ) : ℚ := (s n).M

def Long (u : Ultrafilter ℕ) (s : ℕ → Sample) := Tendsto (fun i => (s i).length) u atTop

def family (h : Long u s) : Family u (factor s) (tracks s) where
  index := fun i n => (s n).level i
  step := by
    intro i
    filter_upwards [h.eventually (eventually_gt_atTop (i+1))] with n e
    exact read_step (s n).positive (s n).path e
  input := by
    intro i
    filter_upwards [h.eventually (eventually_gt_atTop (i+1))] with n e
    exact (s n).input e
  sample := fun i => .of_forall fun n => read_q (s n).X (i+1)
  weight := by
    intro i
    filter_upwards [h.eventually (eventually_ge_atTop (i+3))] with n e
    exact read_ne (s n).path e

theorem supply (h : Long u s) : Supply u (factor s) (tracks s) := (family h).supply

theorem first_bound (h : Long u s) (hu : Tendsto id (u : Filter ℕ) atTop) (i : ℕ) :
    Bounded u (factor s) (fun n r => SigmaQuarticPlace.retention
      (padicValRat r ((s n).row i).b) (padicValRat r ((s n).row (i+1)).b)) :=
  keep (supply h) hu i

theorem second_bound (h : Long u s) (hu : Tendsto id (u : Filter ℕ) atTop) (i : ℕ) :
    Bounded u (factor s) (fun n r => SigmaQuarticPlace.balance
      (padicValRat r ((s n).row i).b) (padicValRat r ((s n).row i).m)
      (padicValRat r ((s n).row i).U) (padicValRat r ((s n).row (i+1)).U)
      (padicValRat r (((s n).row i).U-1))) :=
  offset (supply h) hu i ((family h).ne i)

theorem alternative (h : Long u s) (hu : Tendsto id (u : Filter ℕ) atTop)
    (w : SigmaParula.Within SigmaParula.Base) :
    (∃ t : ℕ, ∀ i≥ t, Free (SigmaQuarticUniform.rows u (tracks s) (i+1)) ∧
      ∀ k, i+1< k → Funded u (factor s) (tracks s) i k) ∨
      ∃ t : ℕ, ∀ i≥ t, ∀ k, i≤ k → Limited u (factor s) (tracks s) i k :=
  fork w (supply h) hu (family h).basic

#print axioms family
#print axioms supply
#print axioms first_bound
#print axioms second_bound
#print axioms alternative

end
end SigmaQuarticSource
