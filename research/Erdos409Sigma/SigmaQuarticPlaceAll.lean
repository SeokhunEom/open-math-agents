import SigmaQuarticSpecializationAll

/-! Residue scales on rational germs and the transfer of the four inequalities at variable primes. -/

/- Integer orders of rational germs at a variable prime. The value on zero is a placeholder. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}

abbrev Q (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℚ
abbrev Z (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℤ
abbrev Pr := ℕ → Nat.Primes

def q (u : Ultrafilter ℕ) (x : ℕ → ℚ) : Q u := ↑x
def z (u : Ultrafilter ℕ) (x : ℕ → ℤ) : Z u := ↑x

lemma q_ne {x : ℕ → ℚ} : q u x ≠ 0 ↔ ∀ᶠ i in u, x i≠0 := by
  change ¬(x : Germ (u : Filter ℕ) ℚ)=↑(0 : ℕ → ℚ) ↔ _
  rw [Germ.coe_eq, Filter.EventuallyEq, not_eventually, Ultrafilter.frequently_iff_eventually]
  rfl

lemma z_le {x y : ℕ → ℤ} : z u x ≤ z u y ↔ ∀ᶠ i in u, x i≤ y i := Germ.coe_le
lemma z_lt {x y : ℕ → ℤ} : z u x < z u y ↔ ∀ᶠ i in u, x i< y i := Germ.coe_lt

def ord (p : Pr) (x : Q u) : Z u :=
  Germ.map₂ (fun r : Nat.Primes => padicValRat r) (↑p) x

lemma ord_q (p : Pr) (x : ℕ → ℚ) :
    ord p (q u x) = z u (fun i => padicValRat (p i) (x i)) := rfl

variable (p : Pr) {x y : Q u}

lemma ord_zero : ord p (0 : Q u) = 0 := by
  change ord p (q u 0) = z u 0
  rw [ord_q]
  exact Germ.coe_eq.mpr (.of_forall fun i => padicValRat.zero)

lemma ord_one : ord p (1 : Q u) = 0 := by
  change ord p (q u 1) = z u 0
  rw [ord_q]
  exact Germ.coe_eq.mpr (.of_forall fun i => padicValRat.one)

lemma ord_neg (x : Q u) : ord p (-x) = ord p x := by
  induction x using Germ.inductionOn with
  | _ f => exact Germ.coe_eq.mpr (.of_forall fun i => padicValRat.neg (f i))

lemma ord_inv (x : Q u) : ord p x⁻¹ = -ord p x := by
  induction x using Germ.inductionOn with
  | _ f =>
    refine Germ.coe_eq.mpr (.of_forall fun i => ?_)
    let : Fact (p i).val.Prime := ⟨(p i).property⟩
    exact padicValRat.inv (p:=(p i).val) (f i)

lemma ord_mul (a : x≠0) (b : y≠0) : ord p (x*y)=ord p x+ord p y := by
  induction x,y using Germ.inductionOn₂ with
  | _ f g =>
    refine Germ.coe_eq.mpr ?_
    filter_upwards [q_ne.mp a,q_ne.mp b] with i h k
    let : Fact (p i).val.Prime := ⟨(p i).property⟩
    exact padicValRat.mul (p:=(p i).val) h k

#print axioms q_ne
#print axioms z_le
#print axioms z_lt
#print axioms ord_q
#print axioms ord_zero
#print axioms ord_one
#print axioms ord_neg
#print axioms ord_inv
#print axioms ord_mul

end
end SigmaQuarticPlace

/- An ultrametric inequality and a uniformizer of any specified integer order. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}

lemma ord_div (p : Pr) (h : x≠0) (k : y≠0) :
    ord p (x/y)=ord p x-ord p y := by
  rw [div_eq_mul_inv,ord_mul p h (inv_ne_zero k),ord_inv,sub_eq_add_neg]

lemma ord_add (p : Pr) (h : x+y≠0) :
    min (ord p x) (ord p y) ≤ ord p (x+y) := by
  induction x,y using Germ.inductionOn₂ with
  | _ f g =>
    change q u (f+g) ≠0 at h
    change min (ord p (q u f)) (ord p (q u g)) ≤ ord p (q u (f+g))
    rcases le_total (ord p (q u f)) (ord p (q u g)) with l|l
    · rw [min_eq_left l]
      refine z_le.mpr ?_
      filter_upwards [z_le.mp l,q_ne.mp h] with i h k
      let : Fact (p i).val.Prime := ⟨(p i).property⟩
      have s := padicValRat.min_le_padicValRat_add (p:=(p i).val) (q:=f i) (r:=g i) k
      rwa [min_eq_left h] at s
    rw [min_eq_right l]
    refine z_le.mpr ?_
    filter_upwards [z_le.mp l,q_ne.mp h] with i h k
    let : Fact (p i).val.Prime := ⟨(p i).property⟩
    have s := padicValRat.min_le_padicValRat_add (p:=(p i).val) (q:=f i) (r:=g i) k
    rwa [min_eq_right h] at s

lemma ord_zpow (p : Pr) (x : Q u) (n : ℤ) :
    ord p (x^n)=n*ord p x := by
  induction x using Germ.inductionOn with
  | _ f =>
    refine Germ.coe_eq.mpr (.of_forall fun i => ?_)
    let : Fact (p i).val.Prime := ⟨(p i).property⟩
    exact padicValRat.zpow (p:=(p i).val) (f i) (k:=n)

theorem realizes (p : Pr) (d : Z u) : ∃ x : Q u, x≠0 ∧ ord p x=d := by
  induction d using Germ.inductionOn with
  | _ f =>
    refine ⟨q u (fun i => ((p i).val:ℚ)^f i),q_ne.mpr (.of_forall fun i =>
      zpow_ne_zero _ (by exact_mod_cast (p i).property.ne_zero)),?_⟩
    refine Germ.coe_eq.mpr (.of_forall fun i => ?_)
    let : Fact (p i).val.Prime := ⟨(p i).property⟩
    change padicValRat (p i).val (((p i).val:ℚ)^f i)=f i
    rw [padicValRat.zpow,padicValRat.self (p i).property.one_lt,mul_one]

#print axioms ord_div
#print axioms ord_add
#print axioms ord_zpow
#print axioms realizes

end
end SigmaQuarticPlace

/- Order comparisons with an infinitesimal error relative to a positive reference amount. -/

namespace SigmaQuarticPlace
noncomputable section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b c d e t x y : R}

def Good (a x : R) := ∀ n : ℕ, -a ≤ n*x
def Tiny (a x : R) := Good a x ∧ Good a (-x)

lemma good (h : 0≤ a) (k : 0≤ x) : Good a x :=
  fun n => (neg_nonpos.mpr h).trans (mul_nonneg (Nat.cast_nonneg n) k)

lemma Good.base (h : Good a x) : 0≤ a := by simpa using h 0

lemma Good.up (h : Good a x) (k : x≤ y) : Good a y :=
  fun n => (h n).trans (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n))

lemma Good.add (h : Good a x) (k : Good a y) : Good a (x+y) := by
  intro n
  have l := h (n+n)
  have r := k (n+n)
  rw [Nat.cast_add] at l r
  linarith

omit [IsStrictOrderedRing R] in
lemma Good.min (h : Good a x) (k : Good a y) : Good a (min x y) := by
  rcases le_total x y with u|u
  · rwa [min_eq_left u]
  rwa [min_eq_right u]

omit [IsStrictOrderedRing R] in
lemma Good.nat (h : Good a x) (n : ℕ) : Good a (n*x) := by
  intro m
  rw [←mul_assoc,← Nat.cast_mul]
  exact h _

lemma Good.half (h : Good a (x+x)) : Good a x := by
  intro n
  have r := h n
  have := h.base
  linarith

lemma Good.impossible (h : Good a (-a)) (p : 0< a) : False := by
  have v := h 2
  norm_num at v
  linarith

lemma Tiny.zero (h : 0≤ a) : Tiny a 0 := ⟨good h le_rfl,by simpa using good h (le_refl (0:R))⟩

omit [IsStrictOrderedRing R] in
lemma Tiny.neg (h : Tiny a x) : Tiny a (-x) := ⟨h.2,by rw [neg_neg];exact h.1⟩

lemma Tiny.add (h : Tiny a x) (k : Tiny a y) : Tiny a (x+y) :=
  ⟨h.1.add k.1,by rw [neg_add];exact h.2.add k.2⟩

lemma Tiny.sub (h : Tiny a x) (k : Tiny a y) : Tiny a (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Tiny.abs (h : Tiny a x) : Tiny a |x| := by
  rcases le_total 0 x with r|r
  · rwa [abs_of_nonneg r]
  rw [abs_of_nonpos r]
  exact h.neg

#print axioms good
#print axioms Good.base
#print axioms Good.up
#print axioms Good.add
#print axioms Good.min
#print axioms Good.nat
#print axioms Good.half
#print axioms Good.impossible
#print axioms Tiny.zero
#print axioms Tiny.neg
#print axioms Tiny.add
#print axioms Tiny.sub
#print axioms Tiny.abs

end
end SigmaQuarticPlace

/- The germ valuation subring obtained by ignoring orders infinitesimal relative to the reference amount. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}

def ring (p : Pr) (ha : 0< a) : ValuationSubring (Q u) where
  carrier := {x | Good a (ord p x)}
  one_mem' := by
    change Good a (ord p (1 : Q u))
    rw [ord_one]
    exact good ha.le le_rfl
  zero_mem' := by
    change Good a (ord p (0 : Q u))
    rw [ord_zero]
    exact good ha.le le_rfl
  neg_mem' := by
    intro x h
    change Good a (ord p (-x))
    rwa [ord_neg]
  add_mem' := by
    intro x y h k
    change Good a (ord p (x+y))
    by_cases f : x+y=0
    · rw [f,ord_zero]
      exact good ha.le le_rfl
    exact (Good.min h k).up (ord_add p f)
  mul_mem' := by
    intro x y h k
    change Good a (ord p (x*y))
    by_cases f : x*y=0
    · rw [f,ord_zero]
      exact good ha.le le_rfl
    obtain ⟨s,t⟩ := mul_ne_zero_iff.mp f
    rw [ord_mul p s t]
    exact Good.add h k
  mem_or_inv_mem' := by
    intro x
    change Good a (ord p x) ∨ Good a (ord p x⁻¹)
    rw [ord_inv]
    rcases le_total 0 (ord p x) with h|h
    · exact Or.inl (good ha.le h)
    exact Or.inr (good ha.le (neg_nonneg.mpr h))

variable {ha : 0< a}

lemma mem_iff : x ∈ ring p ha ↔ Good a (ord p x) := Iff.rfl

lemma val_le : (ring p ha).valuation x ≤ 1 ↔ Good a (ord p x) :=
  (ring p ha).valuation_le_one_iff x

lemma val_one (h : x≠0) : (ring p ha).valuation x = 1 ↔ Tiny a (ord p x) := by
  rw [le_antisymm_iff,Valuation.one_le_val_iff _ h,val_le,val_le,ord_inv,Tiny]

#print axioms mem_iff
#print axioms val_le
#print axioms val_one

end
end SigmaQuarticPlace

/- A valuation subring with a chosen small nonzero element gives the reduction structure used by the local order table. -/

namespace SigmaQuarticPlace
noncomputable section
open SigmaQuarticLocal IsLocalRing
variable {K : Type*} [Field K] (V : ValuationSubring K)

def reduceAt (x : K) : ResidueField V := by
  classical
  exact if h : x ∈ V then residue V ⟨x,h⟩ else 0

lemma reduceAt_eq (x : K) (h : x ∈ V) :
    reduceAt V x = residue V ⟨x,h⟩ := by
  classical
  unfold reduceAt
  simp only [h, ↓reduceDIte]

lemma characteristic (h : ∀ n : ℕ, n≠0 → V.valuation (n:K)=1) : CharZero (ResidueField V) := by
  refine charZero_of_inj_zero fun n e => ?_
  by_contra d
  have a := h n d
  have b : (n:V) ∈ maximalIdeal V :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,e])
  have c := (V.valuation_lt_one_iff _).mp b
  rw [← ValuationSubring.subtype_apply,map_natCast,a] at c
  exact (lt_irrefl _ c)

def localScale (t : K) (p : t≠0) (l : V.valuation t < 1) :
    Scale K (ResidueField V) V.ValueGroup where
  val := V.valuation
  base := V.valuation t
  pos := V.valuation.pos_iff.mpr p
  small := l
  res := reduceAt V
  one := by rw [reduceAt_eq _ _ V.one_mem];exact map_one (residue V)
  add := by
    intro x y a b
    have h := V.mem_of_valuation_le_one x a
    have k := V.mem_of_valuation_le_one y b
    rw [reduceAt_eq _ _ (V.add_mem x y h k),reduceAt_eq _ _ h,reduceAt_eq _ _ k]
    exact map_add (residue V) ⟨x,h⟩ ⟨y,k⟩
  mul := by
    intro x y a b
    have h := V.mem_of_valuation_le_one x a
    have k := V.mem_of_valuation_le_one y b
    rw [reduceAt_eq _ _ (V.mul_mem x y h k),reduceAt_eq _ _ h,reduceAt_eq _ _ k]
    exact map_mul (residue V) ⟨x,h⟩ ⟨y,k⟩
  zero := by
    intro x a
    have h := V.mem_of_valuation_le_one x a
    rw [reduceAt_eq _ _ h,residue_eq_zero_iff]
    exact V.valuation_lt_one_iff ⟨x,h⟩

#print axioms reduceAt_eq
#print axioms characteristic
#print axioms localScale

end
end SigmaQuarticPlace

/- Exact order and one-sided order tests for the coarsened valuation at a prescribed scale. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}

structure Models (p : Pr) (a d : Z u) (v : Scale (Q u) F Γ) : Prop where
  ge : ∀ {x : Q u} {j : ℤ}, x≠0 → (v.Ge x j ↔ Good a (ord p x-j*d))
  exactOrder : ∀ {x : Q u} {j : ℤ}, x≠0 → (v.At x j ↔ Tiny a (ord p x-j*d))

variable {ha : 0< a}

lemma val_compare (h : x≠0) (k : y≠0) :
    (ring p ha).valuation x ≤ (ring p ha).valuation y ↔ Good a (ord p x-ord p y) := by
  rw [←ord_div p h k,← val_le (ha:=ha),map_div₀,div_le_one₀ (Valuation.pos_iff _ |>.mpr k)]

lemma val_match (h : x≠0) (k : y≠0) :
    (ring p ha).valuation x = (ring p ha).valuation y ↔ Tiny a (ord p x-ord p y) := by
  rw [←ord_div p h k,← val_one (ha:=ha) (div_ne_zero h k),map_div₀,
    div_eq_one_iff_eq (Valuation.ne_zero_iff _ |>.mpr k)]

lemma make_models (h : x≠0) (l : (ring p ha).valuation x < 1) (r : ord p x=d) :
    Models p a d (localScale (ring p ha) x h l) := by
  constructor
  · intro y j b
    change (ring p ha).valuation y ≤ (ring p ha).valuation x^j ↔ _
    rw [←map_zpow₀,val_compare b (zpow_ne_zero _ h),ord_zpow,r]
  intro y j b
  change (ring p ha).valuation y = (ring p ha).valuation x^j ↔ _
  rw [←map_zpow₀,val_match b (zpow_ne_zero _ h),ord_zpow,r]

#print axioms val_compare
#print axioms val_match
#print axioms make_models

end
end SigmaQuarticPlace

/- A valuation and characteristic-zero residue field are available for every non-negligible positive scale. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}

structure Clean (p : Pr) (a : Z u) : Prop where
  pos : 0< a
  small : ∀ n : ℕ, Tiny a (ord p (n : Q u))

structure Large (a d : Z u) : Prop where
  pos : 0< d
  ne : ¬Tiny a d

lemma Large.one (h : Large a d) : 1≤ d := by
  have e := h.pos
  clear h
  induction d using Germ.inductionOn with
  | _ f =>
    change z u 0 < z u f at e
    change z u 1 ≤ z u f
    exact z_le.mpr ((z_lt.mp e).mono (fun _ r => Int.add_one_le_of_lt r))

lemma Clean.char (h : Clean p a) : CharZero (ResidueField (ring p h.pos)) := by
  refine characteristic _ fun n k => ?_
  exact (val_one (by exact_mod_cast k)).mpr (h.small n)

theorem Clean.model (h : Clean p a) (r : Large a d) :
    ∃ (F Γ : Type) (_ : Field F) (_ : CharZero F) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Scale (Q u) F Γ), Models p a d v := by
  obtain ⟨x,k,b⟩ := realizes p d
  have s : (ring p h.pos).valuation x < 1 := by
    refine lt_of_le_of_ne (val_le.mpr ?_) ?_
    · rw [b]
      exact good h.pos.le r.pos.le
    intro w
    have c := (val_one k).mp w
    rw [b] at c
    exact r.ne c
  exact ⟨_,_,inferInstance,h.char,inferInstance,_,make_models k s b⟩

#print axioms Large.one
#print axioms Clean.char
#print axioms Clean.model

end
end SigmaQuarticPlace

/- A nonzero infinitesimal integer order pays a single fee at negligible cost. Strict reduction to zero pays the same fee in full. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}

lemma discrete (h : 0< d) : 1≤ d := by
  induction d using Germ.inductionOn with
  | _ f =>
    change z u 0 < z u f at h
    change z u 1 ≤ z u f
    exact z_le.mpr ((z_lt.mp h).mono fun _ r => Int.add_one_le_of_lt r)

lemma Models.tiny (h : Models p a d v) (e : v.At x 0) : Tiny a (ord p x) := by
  simpa using (h.exactOrder e.nz).mp e

lemma Models.pays (h : Models p a d v) (r : 0< a) (e : v.R x 0) (c : x≠0) : 1≤ ord p x := by
  apply discrete
  by_contra! k
  have b : Good a (ord p x) := by simpa using (h.ge c).mp e.ge
  have s : Tiny a (ord p x) := ⟨b,good r.le (neg_nonneg.mpr k)⟩
  exact e.ne ((h.exactOrder c).mpr (by simpa using s)) rfl

def charge (b c : Z u) : Z u := by
  classical
  exact if b=0 ∧ c=0 then 0 else 1

lemma charge_one : charge b c ≤ 1 := by
  unfold charge
  split <;> simp

lemma charge_tiny (h : Tiny a b) (k : Tiny a c) : Good a (-charge b c) := by
  unfold charge
  split
  · rw [neg_zero]
    exact good h.1.base le_rfl
  next r =>
    have w : 0< |b|+|c| := by
      by_cases e : b=0
      · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr fun t => r ⟨e,t⟩)
      exact add_pos_of_pos_of_nonneg (abs_pos.mpr e) (abs_nonneg _)
    exact (h.abs.add k.abs).2.up (neg_le_neg (discrete w))

#print axioms discrete
#print axioms Models.tiny
#print axioms Models.pays
#print axioms charge_one
#print axioms charge_tiny

end
end SigmaQuarticPlace

/- Pass from Paid to an integer estimate including a full unit charge whenever a selected coordinate has nonzero order. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {Y : ℕ → Row (Q u)} {G : ℕ → Kind} {k i : ℕ}

def Safe (A : Row (Q u)) := ∀ c : Chart, c.inverse A≠0

def gain (p : Pr) (A : Row (Q u)) (c : Chart) :=
  ord p (c.inverse A)-charge (ord p A.b) (ord p (c.value A))

theorem Models.gain (h : Models p a d v) (r : Clean p a) (l : Large a d)
    (e : Paid v A j) (s : Safe A) :
    ∃ c, Good a (SigmaQuarticPlace.gain p A c-j*d) := by
  obtain ⟨c,w⟩ := e
  refine ⟨c,?_⟩
  unfold SigmaQuarticPlace.gain
  rcases w with ⟨b,t,q⟩|q|⟨rfl,q⟩
  · refine (((h.ge (s c)).mp q).add (charge_tiny (h.tiny b) (h.tiny t))).up ?_
    exact le_of_eq (by ring)
  · have g := (h.ge (s c)).mp q
    have k : charge (ord p A.b) (ord p (c.value A)) ≤ d := charge_one.trans l.one
    apply g.up
    push_cast
    linarith
  have b := h.pays r.pos q (s c)
  simp only [Int.cast_zero,zero_mul,sub_zero]
  exact good r.pos.le (sub_nonneg.mpr (charge_one.trans b))

#print axioms Models.gain

end
end SigmaQuarticPlace

/- Lower and two-sided approximations to a multiple of the local scale. -/

namespace SigmaQuarticPlace
noncomputable section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b c d e t x y : R}
variable {i j k : ℤ}

def Lower (a d x : R) (j : ℤ) := Good a (x-j*d)
def Match (a d x : R) (j : ℤ) := Tiny a (x-j*d)

lemma Tiny.down (h : Tiny a x) (p : |y| ≤ |x|) : Tiny a y := by
  obtain ⟨s,t⟩ := abs_le.mp p
  exact ⟨h.abs.2.up s,h.abs.2.up (neg_le_neg t)⟩

omit [IsStrictOrderedRing R] in
lemma Match.lower (h : Match a d x i) : Lower a d x i := h.1

omit [IsStrictOrderedRing R] in
lemma Match.neg (h : Match a d x i) : Match a d (-x) (-i) := by
  unfold Match at *
  rw [Int.cast_neg,neg_mul,neg_sub_neg]
  simpa only [neg_sub] using h.neg

lemma Match.abs (h : Match a d x i) (p : 0≤ d) : Match a d |x| |i| := by
  unfold Match at *
  rw [Int.cast_abs,← abs_of_nonneg p,← abs_mul]
  exact h.down (abs_abs_sub_abs_le _ _)

lemma Match.plus (h : Match a d x i) (p : 0≤ d) : Match a d (max x 0) (max i 0) := by
  unfold Match at *
  rw [Int.cast_max,Int.cast_zero,max_mul_of_nonneg _ _ p,zero_mul]
  exact h.down (abs_max_sub_max_le_abs _ _ _)

lemma Lower.add (h : Lower a d x i) (l : Lower a d y j) : Lower a d (x+y) (i+j) := by
  unfold Lower at *
  rw [Int.cast_add,add_mul,add_sub_add_comm]
  exact h.add l

lemma Lower.sub (h : Lower a d x i) (l : Match a d y j) : Lower a d (x-y) (i-j) := by
  rw [sub_eq_add_neg,sub_eq_add_neg i]
  exact h.add l.neg.lower

omit [IsStrictOrderedRing R] in
lemma Lower.times (h : Lower a d x i) (n : ℕ) : Lower a d (n*x) (n*i) := by
  unfold Lower at *
  rw [Int.cast_mul,Int.cast_natCast,mul_assoc,←mul_sub]
  exact h.nat n

lemma Lower.good (h : Lower a d x i) (p : 0≤ d) (r : 0≤ i) : Good a x := by
  apply Good.up h
  exact sub_le_self _ (mul_nonneg (by exact_mod_cast r) p)

#print axioms Tiny.down
#print axioms Match.lower
#print axioms Match.neg
#print axioms Match.abs
#print axioms Match.plus
#print axioms Lower.add
#print axioms Lower.sub
#print axioms Lower.times
#print axioms Lower.good

end
end SigmaQuarticPlace

/- Translate the order table back to approximations in the ordered ring of integer germs. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {Y : ℕ → Row (Q u)} {G : ℕ → Kind} {k i : ℕ}

lemma Models.order (h : Models p a d v) (e : v.At x j) : Match a d (ord p x) j :=
  (h.exactOrder e.nz).mp e

lemma Models.lower (h : Models p a d v) (e : v.Ge x j) (k : x≠0) :
    Lower a d (ord p x) j := (h.ge k).mp e

lemma Lower.of_le {x y : Z u} (h : Lower a d x j) (k : x≤ y) :
    Lower a d y j := Good.up h (sub_le_sub k le_rfl)

lemma lower_zero {x : Z u} (h : 0≤ a) (r : 0≤ x) : Lower a d x 0 := by
  unfold Lower
  simpa using good h r

lemma Models.forced [CharZero F] (h : Models p a d v) (r : Clean p a) (q : Trace v Y G k)
    (w : i< k) (e : (Y i).U≠1) :
    Lower a d (max (ord p ((Y i).U-1)) 0) ((G i).forced (G (i+1))) := by
  by_cases f : (G i).forced (G (i+1))=0
  · rw [f]
    exact lower_zero r.pos.le (le_max_right _ _)
  have g : (G i).forced (G (i+1))=1 := by
    unfold Kind.forced at *
    split_ifs at * <;> simp_all
  rw [g]
  exact (h.lower (q.forced w f) (sub_ne_zero.mpr e)).of_le (le_max_left _ _)

#print axioms Models.order
#print axioms Models.lower
#print axioms Lower.of_le
#print axioms lower_zero
#print axioms Models.forced

end
end SigmaQuarticPlace

/- Four expressions whose negative parts must be small in the global height argument. -/

namespace SigmaQuarticPlace
noncomputable section
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable {a b c d e t x y : R}
variable {i j k : ℤ}

def retention (b c : R) := |c| - max (-b) 0
def balance (b m x y w : R) := -b+8*m+16*(|x|+|y|+max w 0)-|b|
def late (x b : R) := |b| - max (-x) 0
def pair (x y b r s : R) := (4*r-x)+(4*s-y)+5* |b| - max (-y) 0

lemma retention_good (p : 0≤ d) (v : Match a d b i) (w : Match a d c j)
    (h : max (-i) 0 ≤ |j|) : Good a (retention b c) :=
  ((w.abs p).lower.sub (v.neg.plus p)).good p (sub_nonneg.mpr h)

lemma late_good (p : 0≤ d) (v : Match a d x i) (w : Match a d b j)
    (h : max (-i) 0 ≤ |j|) : Good a (late x b) := retention_good p v w h

lemma balance_good {l n : ℤ} (p : 0≤ d) (v : Match a d b i) (w : Match a d c j)
    (r : Match a d x k) (s : Match a d y l) (u : Lower a d (max t 0) n)
    (h : |i| ≤ -i+8*j+16*(|k|+|l|+n)) : Good a (balance b c x y t) := by
  have e := (((r.abs p).lower.add (s.abs p).lower).add u).times 16
  have z := ((v.neg.lower.add (w.lower.times 8)).add e).sub (v.abs p)
  norm_num at z
  exact z.good p (sub_nonneg.mpr h)

lemma pair_good {l n : ℤ} (p : 0≤ d) (v : Match a d x i) (w : Match a d y j)
    (b' : Match a d b k) (g : Lower a d c l) (f : Lower a d e n)
    (h : max (-j) 0 ≤ (4*l-i)+(4*n-j)+5* |k|) : Good a (pair x y b c e) := by
  have z := ((((g.times 4).sub v).add ((f.times 4).sub w)).add
    ((b'.abs p).lower.times 5)).sub (w.neg.plus p)
  norm_num at z
  exact z.good p (sub_nonneg.mpr h)

#print axioms retention_good
#print axioms late_good
#print axioms balance_good
#print axioms pair_good

end
end SigmaQuarticPlace

/- All four local estimates in integer orders, with variable primes and the discrete fee included. -/

namespace SigmaQuarticPlace
noncomputable section
open Filter
variable {u : Ultrafilter ℕ}
variable {a b c d e t : Z u} {x y : Q u} {p : Pr}
open SigmaQuarticLocal IsLocalRing
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Scale (Q u) F Γ}
variable {j : ℤ}
variable {A B : Row (Q u)} {Y : ℕ → Row (Q u)} {G : ℕ → Kind} {k i : ℕ}

lemma Models.retention (h : Models p a d v) (l : Large a d) (q : Trace v Y G k) (r : i< k) :
    Good a (retention (ord p (Y i).b) (ord p (Y (i+1)).b)) := by
  have t := q.cell i r.le
  have b := q.cell (i+1) r
  exact retention_good l.pos.le (h.order t.coeff) (h.order b.coeff)
    (Kind.first _ _ (t.next_kind (q.step _ r) b))

lemma Models.balance [CharZero F] (h : Models p a d v) (r : Clean p a) (l : Large a d)
    (q : Trace v Y G k) (z : i< k) (e : (Y i).U≠1) :
    Good a (balance (ord p (Y i).b) (ord p (Y i).m) (ord p (Y i).U)
      (ord p (Y (i+1)).U) (ord p ((Y i).U-1))) := by
  have t := q.cell i z.le
  have b := q.cell (i+1) z
  exact balance_good l.pos.le (h.order t.coeff) (h.order t.slopeOrder) (h.order t.weight)
    (h.order b.weight) (h.forced r q z e) (Kind.balance _ _ (t.next_kind (q.step _ z) b))

lemma Models.late [CharZero F] (h : Models p a d v) (l : Large a d)
    (q : Trace v Y G (k+1)) (z : i≤ k) (e : SigmaQuarticSpecialization.Controlled.{0,0,0} Y i) :
    Good a (late (ord p (Y (i+1)).U) (ord p (Y (k+1)).b)) :=
  late_good l.pos.le (h.order (q.cell _ (Nat.succ_le_succ z)).weight)
    (h.order (q.cell _ le_rfl).coeff) (e F Γ v G k z q)

theorem Models.pair [CharZero F] (h : Models p a d v) (r : Clean p a) (l : Large a d)
    (q : Trace v Y G (k+1)) (z : i+1< k) (s : Safe (Y (i+1))) (w : Safe (Y (i+2))) :
    ∃ c e, Good a (pair (ord p (Y (i+1)).U) (ord p (Y (i+2)).U) (ord p (Y (k+1)).b)
      (SigmaQuarticPlace.gain p (Y (i+1)) c) (SigmaQuarticPlace.gain p (Y (i+2)) e)) := by
  obtain ⟨j,t,b,f,o⟩ := q.estimate z
  obtain ⟨c,g⟩ := h.gain r l b s
  obtain ⟨e,m⟩ := h.gain r l f w
  exact ⟨c,e,pair_good l.pos.le (h.order (q.cell (i+1) (by omega)).weight)
    (h.order (q.cell (i+2) (by omega)).weight) (h.order (q.cell _ le_rfl).coeff) g m o⟩

#print axioms Models.retention
#print axioms Models.balance
#print axioms Models.late
#print axioms Models.pair

end
end SigmaQuarticPlace
