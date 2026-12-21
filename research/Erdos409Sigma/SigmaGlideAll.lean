import Mathlib

/-! The dyadic slopes of polynomial prime-square trajectories in all degrees. -/

/- Reduction of a dyadic integer in the rational field. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}

local notation "ν" => padicNorm 2

lemma pos (h : x ≠ 0) : 0 < ν x :=
  lt_of_le_of_ne (padicNorm.nonneg x) (padicNorm.nonzero h).symm

lemma power (x : ℚ) (i : ℕ) : ν (x^i) = ν x ^ i := by
  induction i with
  | zero => simp only [pow_zero, padicNorm.one]
  | succ i ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

lemma discrete (h : ν x < 1) : ν x ≤ 1/2 := by
  by_cases z : x = 0
  · rw [z, padicNorm.zero]; norm_num
  obtain ⟨k, hk⟩ := padicNorm.values_discrete (p := 2) z
  change ν x = (2 : ℚ)^(-k) at hk
  rw [hk] at h ⊢
  have m : -k < 0 := by
    by_contra! e
    exact h.not_ge (one_le_zpow₀ (by norm_num) e)
  calc
    _ ≤ (2 : ℚ)^(-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = _ := by norm_num

lemma half (h : ν x < ν y) : 2 * ν x ≤ ν y := by
  have p : 0 < ν y := (padicNorm.nonneg x).trans_lt h
  have s := discrete (x := x/y) (by rw [padicNorm.div]; exact (div_lt_one p).mpr h)
  rw [padicNorm.div] at s
  linarith [(div_le_iff₀ p).mp s]

lemma close_one (h : ν x = 1) : ν (x-1) < 1 := by
  have e : x * (↑(x.den:ℤ):ℚ) = (x.num : ℚ) := by
    rw [Int.cast_natCast, Rat.mul_den_eq_num]
  have k : ν x.num = ν (↑(x.den:ℤ):ℚ) := by
    rw [← e, padicNorm.mul, h, one_mul]
  have d : ¬2 ∣ (x.den:ℤ) := by
    intro z
    have a := (padicNorm.int_lt_one_iff (p := 2) x.num).mp (by
      rw [k]; exact (padicNorm.int_lt_one_iff _).mpr z)
    have t := Nat.dvd_gcd (Int.natCast_dvd.mp a) (Int.natCast_dvd_natCast.mp z)
    rw [x.reduced] at t
    omega
  have b := (padicNorm.int_eq_one_iff (p := 2) (x.den : ℤ)).mpr d
  have a := (padicNorm.int_eq_one_iff (p := 2) x.num).mp (k.trans b)
  have g := (padicNorm.int_lt_one_iff (p := 2) (x.num - (x.den : ℤ))).mpr (by
    norm_num at a ⊢; omega)
  rw [Int.cast_sub, ← e, ← sub_one_mul, padicNorm.mul, b, mul_one] at g
  exact g

def Bits (x : ℚ) (u : ZMod 2) : Prop :=
  ∃ m : ℤ, (m : ZMod 2) = u ∧ ν (x - m) < 1

lemma bit_zero (h : ν x < 1) : Bits x 0 :=
  ⟨0, by simp, by simpa using h⟩

lemma bit_one (h : ν x = 1) : Bits x 1 :=
  ⟨1, by simp, by simpa using close_one h⟩

lemma Bits.bound (h : Bits x u) : ν x ≤ 1 := by
  obtain ⟨m,-,a⟩ := h
  rw [← sub_add_cancel x (m:ℚ)]
  exact padicNorm.nonarchimedean.trans (max_le a.le (padicNorm.of_int m))

lemma Bits.zero (h : Bits x u) : u = 0 ↔ ν x < 1 := by
  obtain ⟨m,rfl,a⟩ := h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← padicNorm.int_lt_one_iff]
  constructor
  · intro s
    rw [← sub_add_cancel x (m:ℚ)]
    exact padicNorm.nonarchimedean.trans_lt (max_lt a s)
  · intro s
    have g : ν ((m:ℚ) - x) < 1 := by
      rw [← neg_sub, padicNorm.neg]; exact a
    rw [← sub_add_cancel (m:ℚ) x]
    exact padicNorm.nonarchimedean.trans_lt (max_lt g s)

#print axioms pos
#print axioms power
#print axioms discrete
#print axioms half
#print axioms close_one
#print axioms bit_zero
#print axioms bit_one
#print axioms Bits.bound
#print axioms Bits.zero
end
end SigmaGlide

/- Scaled reduction and its compatibility with polynomial multiplication. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

lemma Bits.add (h : Bits x u) (k : Bits y v) : Bits (x+y) (u+v) := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a+b, Int.cast_add _ _, ?_⟩
  rw [Int.cast_add, add_sub_add_comm]
  exact padicNorm.nonarchimedean.trans_lt (max_lt ha hb)

lemma Bits.mul (h : Bits x u) (k : Bits y v) : Bits (x*y) (u*v) := by
  have g := k.bound
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  refine ⟨a*b, Int.cast_mul _ _, ?_⟩
  rw [Int.cast_mul, show x*y - a*b = (x-a)*y + a*(y-b) by ring]
  apply padicNorm.nonarchimedean.trans_lt
  rw [padicNorm.mul, padicNorm.mul]
  exact max_lt ((mul_le_of_le_one_right (padicNorm.nonneg _) g).trans_lt ha)
    ((mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans_lt hb)

lemma Bits.sum {α : Type} {S : Finset α} {f : α → ℚ} {g : α → ZMod 2}
    (h : ∀ i ∈ S, Bits (f i) (g i)) : Bits (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact bit_zero (by simp)
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma bit_eq (h : u = 0 ↔ v = 0) : u = v := by
  have f : ∀ x y : ZMod 2, (x = 0 ↔ y = 0) → x = y := by decide
  exact f u v h

lemma Bits.unit (h : Bits x u) : u ≠ 0 ↔ ν x = 1 := by
  rw [Ne, h.zero, not_lt]
  exact ⟨fun p => h.bound.antisymm p, fun p => p.ge⟩

def Red (t a : ℚ) (P : ℚ[X]) (F : (ZMod 2)[X]) : Prop :=
  ∀ i, Bits (P.coeff i * t^i / a) (F.coeff i)

lemma Red.add (h : Red t a P F) (k : Red t a Q G) : Red t a (P+Q) (F+G) := by
  intro i
  rw [coeff_add, coeff_add, add_mul, add_div]
  exact (h i).add (k i)

lemma Red.mul (h : Red t a P F) (k : Red t b Q G) : Red t (a*b) (P*Q) (F*G) := by
  intro i
  rw [coeff_mul, coeff_mul, Finset.sum_mul, Finset.sum_div]
  apply Bits.sum
  rintro ⟨j,l⟩ e
  have r : j+l = i := by simpa using e
  dsimp only
  rw [← r, pow_add, mul_mul_mul_comm, ← div_mul_div_comm]
  exact (h j).mul (k l)

#print axioms Bits.add
#print axioms Bits.mul
#print axioms Bits.sum
#print axioms bit_eq
#print axioms Bits.unit
#print axioms Red.add
#print axioms Red.mul
end
end SigmaGlide

/- A weighted face of a polynomial and uniqueness of its reduction. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

def mass (t : ℚ) (P : ℚ[X]) (i : ℕ) : ℚ := ν (P.coeff i * t^i)

lemma mass_eq (t : ℚ) (P : ℚ[X]) (i : ℕ) :
    mass t P i = ν (P.coeff i) * (ν t)^i := by
  rw [mass, padicNorm.mul, power]

structure Top (t h : ℚ) (P : ℚ[X]) (F : (ZMod 2)[X]) : Prop where
  ne : F ≠ 0
  rep : ∃ a : ℚ, a ≠ 0 ∧ ν a = h ∧ Red t a P F

lemma Top.pos (h : Top t a P F) : 0 < a := by
  obtain ⟨z,hz,rfl,-⟩ := h.rep
  exact SigmaGlide.pos hz

lemma Top.bound (h : Top t a P F) (i : ℕ) : mass t P i ≤ a := by
  obtain ⟨z,hz,rfl,p⟩ := h.rep
  have e := (p i).bound
  rw [padicNorm.div] at e
  exact (div_le_one (SigmaGlide.pos hz)).mp e

lemma Top.hit (h : Top t a P F) (i : ℕ) :
    F.coeff i ≠ 0 ↔ mass t P i = a := by
  obtain ⟨z,hz,rfl,p⟩ := h.rep
  rw [(p i).unit, padicNorm.div, div_eq_one_iff_eq (padicNorm.nonzero hz)]
  rfl

lemma Top.peak (h : Top t a P F) : mass t P F.natDegree = a :=
  (h.hit _).mp (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr h.ne)

lemma Top.left (h : Top t a P F) : mass t P F.natTrailingDegree = a :=
  (h.hit _).mp (trailingCoeff_nonzero_iff_nonzero.mpr h.ne)

lemma Top.degree (h : Top t a P F) : F.natDegree ≤ P.natDegree := by
  by_contra! l
  have e := h.peak
  rw [mass, coeff_eq_zero_of_natDegree_lt l, zero_mul, padicNorm.zero] at e
  exact h.pos.ne e

lemma Top.le (h : Top t a P F) (g : Top t b P G) : a ≤ b :=
  h.peak ▸ g.bound F.natDegree

lemma Top.uniq (h : Top t a P F) (g : Top t b P G) : a = b ∧ F = G := by
  have z := (h.le g).antisymm (g.le h)
  refine ⟨z, ?_⟩
  ext i
  apply bit_eq
  exact not_iff_not.mp (by rw [← Ne, ← Ne, h.hit, g.hit, z])

lemma Top.mul (h : Top t a P F) (g : Top t b Q G) : Top t (a*b) (P*Q) (F*G) := by
  obtain ⟨x,hx,rfl,p⟩ := h.rep
  obtain ⟨y,hy,rfl,q⟩ := g.rep
  exact ⟨mul_ne_zero h.ne g.ne, x*y, mul_ne_zero hx hy, padicNorm.mul _ _, p.mul q⟩

lemma Top.sq (h : Top t a P F) : Top t (a^2) (P^2) (F^2) := by
  simpa only [_root_.sq] using h.mul h

#print axioms mass_eq
#print axioms Top.pos
#print axioms Top.bound
#print axioms Top.hit
#print axioms Top.peak
#print axioms Top.left
#print axioms Top.degree
#print axioms Top.le
#print axioms Top.uniq
#print axioms Top.mul
#print axioms Top.sq
end
end SigmaGlide

/- Reading and constructing the initial form from the indices of maximal mass. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

lemma bit_of (h : ν x ≤ 1) (k : u ≠ 0 ↔ ν x = 1) : Bits x u := by
  rcases h.eq_or_lt with e|e
  · have g : u = 1 := bit_eq (iff_of_false (k.mpr e) one_ne_zero)
    rw [g]; exact bit_one e
  · have g : u = 0 := Classical.byContradiction fun t => e.ne (k.mp t)
    rw [g]; exact bit_zero e

lemma top_of (z : F ≠ 0) (p : 0 < a)
    (h : ∀ i, mass t P i ≤ a)
    (k : ∀ i, F.coeff i ≠ 0 ↔ mass t P i = a) : Top t a P F := by
  let q := P.coeff F.natDegree * t^F.natDegree
  have e : ν q = a := (k _).mp (by rw [coeff_natDegree]; exact leadingCoeff_ne_zero.mpr z)
  have f : q ≠ 0 := by
    intro x
    rw [x, padicNorm.zero] at e
    exact p.ne e
  refine ⟨z, q, f, e, fun i => bit_of ?_ ?_⟩
  · rw [padicNorm.div, e, div_le_one p]
    exact h i
  · rw [padicNorm.div, e, div_eq_one_iff_eq p.ne']
    exact k i

lemma exists_top (nt : t ≠ 0) (h : P ≠ 0) : ∃ a F, Top t a P F := by
  have m : P.natDegree ∈ P.support := by
    rw [Polynomial.mem_support_iff, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr h
  obtain ⟨i,hi,u⟩ := P.support.exists_max_image (mass t P) ⟨_,m⟩
  have p : 0 < mass t P i := pos (mul_ne_zero (Polynomial.mem_support_iff.mp hi) (pow_ne_zero _ nt))
  let s := P.support.filter fun j => mass t P j = mass t P i
  let G : (ZMod 2)[X] := ∑ j ∈ s, monomial j 1
  have b (j : ℕ) : j ∉ P.support → mass t P j = 0 := by
    rw [Polynomial.mem_support_iff, not_not]
    intro e
    rw [mass, e, zero_mul, padicNorm.zero]
  have v (j : ℕ) : G.coeff j ≠ 0 ↔ mass t P j = mass t P i := by
    change (∑ k ∈ s, monomial k (1 : ZMod 2)).coeff j ≠ 0 ↔ _
    rw [finsetSum_coeff]
    by_cases g : j ∈ P.support
    · simp [coeff_monomial, s, g]
    · simp [coeff_monomial, s, g, b j g, p.ne]
  refine ⟨_, G, top_of ?_ p ?_ v⟩
  · intro f
    have r := (v i).mpr rfl
    exact r (by rw [f, coeff_zero])
  · intro j
    by_cases g : j ∈ P.support
    · exact u j g
    · rw [b j g]; exact p.le

lemma Top.at_zero (h : Top t a P F) : ν (P.coeff 0) ≤ a := by
  simpa only [mass, pow_zero, mul_one] using h.bound 0

lemma Top.const (h : Top t a P F) : F.coeff 0 ≠ 0 ↔ ν (P.coeff 0) = a := by
  simpa only [mass, pow_zero, mul_one] using h.hit 0

#print axioms bit_of
#print axioms top_of
#print axioms exists_top
#print axioms Top.at_zero
#print axioms Top.const
end
end SigmaGlide

/- Changing the normalizing scalar and discarding summands of strictly smaller norm. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

lemma Top.red (h : Top t a P F) (e : ν x = a) : Red t x P F := by
  intro i
  apply bit_of
  · rw [padicNorm.div, e, div_le_one h.pos]
    exact h.bound i
  · rw [padicNorm.div, e, div_eq_one_iff_eq h.pos.ne']
    exact h.hit i

lemma Top.low (h : Top t a P F) (e : a < ν x) : Red t x P 0 := by
  intro i
  rw [coeff_zero]
  apply bit_zero
  rw [padicNorm.div, div_lt_one (h.pos.trans e)]
  exact (h.bound i).trans_lt e

lemma Top.more (h : Top t a P F) (g : Top t b Q G) (e : b < a) :
    Top t a (P+Q) F := by
  obtain ⟨c,hc,eq,p⟩ := h.rep
  have l := p.add (g.low (e.trans_eq eq.symm))
  rw [add_zero] at l
  exact ⟨h.ne,c,hc,eq,l⟩

lemma Top.tie (h : Top t a P F) (g : Top t a Q G) (e : F + G ≠ 0) :
    Top t a (P+Q) (F+G) := by
  obtain ⟨c,hc,eq,p⟩ := h.rep
  exact ⟨e,c,hc,eq,p.add (g.red eq)⟩

lemma Top.sum_le (h : Top t a P F) (g : Top t b Q G) (s : Top t c (P+Q) H) :
    c ≤ max a b := by
  rw [← s.peak, mass, coeff_add, add_mul]
  exact padicNorm.nonarchimedean.trans (max_le_max (h.bound _) (g.bound _))

lemma constant (t : ℚ) (h : x ≠ 0) : Top t (ν x) (C x) 1 := by
  refine top_of one_ne_zero (pos h) (fun i => ?_) (fun i => ?_)
  · by_cases e : i = 0
    · simp [mass, e]
    · simp only [mass, coeff_C, e, ite_false, zero_mul, padicNorm.zero]; exact (pos h).le
  · by_cases e : i = 0
    · simp [mass, e]
    · simp [mass, e, coeff_C, coeff_one, (pos h).ne]

lemma unity (t : ℚ) : Top t 1 1 1 := by
  simpa only [padicNorm.one, map_one] using constant t (one_ne_zero : (1:ℚ) ≠ 0)

lemma Top.add_one (h : Top t a P F) (e : 1 < a) : Top t a (P+1) F :=
  h.more (unity t) e

lemma Top.unadd (h : Top t a (P+1) F) (e : 1 < a) : Top t a P F := by
  have m := constant t (neg_ne_zero.mpr (one_ne_zero : (1:ℚ) ≠ 0))
  rw [padicNorm.neg, padicNorm.one, map_neg, map_one] at m
  simpa only [add_neg_cancel_right] using h.more m e

#print axioms Top.red
#print axioms Top.low
#print axioms Top.more
#print axioms Top.tie
#print axioms Top.sum_le
#print axioms constant
#print axioms unity
#print axioms Top.add_one
#print axioms Top.unadd
end
end SigmaGlide

/- The three forms of an affine factor and its cyclotomic factor. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

def line (q b : ℚ) : ℚ[X] := C q + C b * X

def phi {R : Type} [Semiring R] (x : R) : R := x^2+x+1

lemma topX (h : t ≠ 0) : Top t (ν t) X X := by
  refine top_of X_ne_zero (pos h) (fun i => ?_) (fun i => ?_)
  · by_cases e : 1 = i
    · simp [mass, ← e]
    · simp only [mass, coeff_X, e, ite_false, zero_mul, padicNorm.zero]; exact (pos h).le
  · by_cases e : 1 = i
    · simp [mass, ← e]
    · simp [mass, e, coeff_X, (pos h).ne]

lemma phi_ne (F : (ZMod 2)[X]) : phi F ≠ 0 := by
  have m : ∀ x : ZMod 2, x^2+x+1 = 1 := by decide
  intro h
  have k := congrArg (Polynomial.eval 0) h
  simp only [phi, eval_add, eval_pow, eval_one, eval_zero, m] at k
  exact one_ne_zero k

lemma Top.phi_eq (h : Top t 1 P F) : Top t 1 (phi P) (phi F) := by
  have u := h.red (x:=1) padicNorm.one
  have w := u.mul u
  rw [one_mul] at w
  refine ⟨phi_ne F, 1, one_ne_zero, padicNorm.one, ?_⟩
  simpa only [phi, _root_.sq] using (w.add u).add ((unity t).red (x:=1) padicNorm.one)

lemma Top.phi_lt (h : Top t a P F) (p : 1 < a) : Top t (a^2) (phi P) (F^2) := by
  have r : a < a^2 := by nlinarith
  exact (h.sq.more h r).add_one (p.trans r)

inductive Form : ℚ → (ZMod 2)[X] → (ZMod 2)[X] → Prop
  | small {x : ℚ} (h : x < 1) : Form x 1 (phi 1)
  | unit : Form 1 (X+1) (phi (X+1))
  | large {x : ℚ} (h : 1 < x) : Form x X (X^2)

lemma form_exists (ht : t ≠ 0) (ha : ν a = 1) (hb : b ≠ 0) :
    ∃ F G, Form (ν b * ν t) F G ∧ Top t (max 1 (ν b * ν t)) (line a b) F ∧
      Top t ((max 1 (ν b * ν t))^2) (phi (line a b)) G := by
  have h := constant t (show a ≠ 0 by intro e; rw [e,padicNorm.zero] at ha; exact zero_ne_one ha)
  rw [ha] at h
  have g := (constant t hb).mul (topX ht)
  rw [one_mul] at g
  unfold line
  rcases lt_trichotomy (ν b * ν t) 1 with e|e|e
  · rw [max_eq_left e.le, one_pow]
    exact ⟨_,_,Form.small e,h.more g e,(h.more g e).phi_eq⟩
  · rw [e] at g ⊢
    have k := g.tie h (by intro l; have w := congrArg (Polynomial.eval 0) l; simp at w)
    rw [add_comm] at k
    rw [max_self, one_pow]
    exact ⟨_,_,Form.unit,k,k.phi_eq⟩
  · rw [max_eq_right e.le, add_comm (C a)]
    exact ⟨_,_,Form.large e,g.more h e,(g.more h e).phi_lt e⟩

#print axioms topX
#print axioms phi_ne
#print axioms Top.phi_eq
#print axioms Top.phi_lt
#print axioms form_exists
end
end SigmaGlide

/- The cyclotomic factor is nonzero at one. At zero the two factors have matching orders. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2

lemma cop : IsCoprime (X+1 : (ZMod 2)[X]) X :=
  ⟨1, -1, by ring⟩

lemma Form.free (h : Form x F G) : IsCoprime (X+1) G := by
  cases h with
  | small =>
    have z : phi (1 : (ZMod 2)[X]) = 1 := by
      simp only [phi, one_pow]
      have e : (1 : (ZMod 2)[X])+1 = 0 := by
        simpa only [map_add, map_one, map_zero] using
          congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1:ZMod 2)+1=0 by decide)
      rw [e, zero_add]
    rw [z]
    exact isCoprime_one_right
  | unit => exact ⟨-(X+1)-1, 1, by unfold phi; ring⟩
  | large => exact cop.pow_right

lemma Form.keep (h : Form x F G) (p : X^3 ∣ H * F^2) : X^3 ∣ H * G := by
  cases h with
  | small =>
    rw [one_pow, mul_one] at p
    exact dvd_mul_of_dvd_left p _
  | unit => exact dvd_mul_of_dvd_left (cop.symm.pow_left.pow_right.dvd_of_dvd_mul_right p) _
  | large => exact p

lemma Form.at_large (h : Form x F G) (p : 1 < x) : F = X ∧ G = X^2 := by
  cases h with
  | small e => exact False.elim (e.asymm p)
  | unit => exact False.elim (lt_irrefl _ p)
  | large => exact ⟨rfl,rfl⟩

lemma Form.lift (h : Form x F G) (p : (X+1)^n ∣ H * G) :
    (X+1)^((if x = 1 then 2 else 0) + n) ∣ H * F^2 := by
  have q := h.free.pow_left.dvd_of_dvd_mul_right p
  rw [pow_add, mul_comm H]
  apply mul_dvd_mul _ q
  split_ifs with e
  · subst x
    cases h with
    | small k => exact False.elim (lt_irrefl _ k)
    | unit => exact dvd_refl _
    | large k => exact False.elim (lt_irrefl _ k)
  · rw [pow_zero]
    exact one_dvd _

lemma row_zero (x : (ZMod 2)[X]) : x + x = 0 := by
  have e : (1 : (ZMod 2)[X])+1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (C : ZMod 2 →+* (ZMod 2)[X]) (show (1:ZMod 2)+1=0 by decide)
  rw [← two_mul, ← (one_add_one_eq_two : (1 : (ZMod 2)[X])+1=2), e, zero_mul]

lemma Form.base (h : Form x F G) (p : X^2 ∣ H * G) : X^2 ∣ H * F^2 := by
  cases h with
  | small =>
    have e : phi (1 : (ZMod 2)[X]) = 1 := by rw [phi,one_pow,row_zero,zero_add]
    rw [e] at p
    rw [one_pow]
    exact p
  | unit =>
    have e : phi (X+1 : (ZMod 2)[X]) = X^2+X+1 := by
      rw [phi, show (X+1 : (ZMod 2)[X])^2 + (X+1) =
        X^2+X+(X+1+(X+1)) by ring, row_zero, add_zero]
    rw [e] at p
    have z : IsCoprime (X : (ZMod 2)[X]) (X^2+X+1) := ⟨-X-1,1,by ring⟩
    exact dvd_mul_of_dvd_left (z.pow_left.dvd_of_dvd_mul_right p) _
  | large => exact p

lemma at_two (H : (ZMod 2)[X]) : X^3 ∣ H * X^2 ↔ H.coeff 0 = 0 := by
  rw [show (X : (ZMod 2)[X])^3 = X * X^2 by ring,
    mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero), X_dvd_iff]

#print axioms cop
#print axioms Form.free
#print axioms Form.keep
#print axioms Form.at_large
#print axioms Form.lift
#print axioms at_two
end
end SigmaGlide

/- A dyadic step on the prime-square stratum. A block records a nonvanishing initial form at each end. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

def Step (b : ℚ) (P Q : ℚ[X]) : Prop :=
  b ≠ 0 ∧ ∃ q : ℚ, ∃ A : ℚ[X], ν q = 1 ∧ ν (A.coeff 0) = 1 ∧
    ν (A.coeff 0 + 1) = 1/2 ∧ P = A * line q b ^ 2 ∧ Q + 1 = (A+1) * phi (line q b)

inductive Run : List ℚ → ℚ[X] → ℚ[X] → Prop
  | nil (T : ℚ[X]) : Run [] T T
  | cons {d : ℚ} {ds : List ℚ} {S T W : ℚ[X]} :
      Step d S T → Run ds T W → Run (d::ds) S W

lemma Run.cut (h : Run (L++M) P R) : ∃ Q, Run L P Q ∧ Run M Q R := by
  induction L generalizing P with
  | nil => exact ⟨P, Run.nil P, h⟩
  | cons b L ih =>
    cases h with
    | cons s v =>
      obtain ⟨Q,w,g⟩ := ih v
      exact ⟨Q, Run.cons s w, g⟩

lemma Run.nonzero (h : Run L P R) : ∀ b ∈ L, b ≠ 0 := by
  induction h with
  | nil => simp
  | cons s _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|v
    · exact s.1
    · exact ih _ v

def load (t : ℚ) (L : List ℚ) : ℕ := 2 * (L.filter fun b => ν b * ν t = 1).length

lemma load_cons (b t : ℚ) (L : List ℚ) :
    load t (b::L) = (if ν b * ν t = 1 then 2 else 0) + load t L := by
  unfold load
  by_cases e : ν b * ν t = 1 <;> simp [e]
  omega

structure Zone (t B : ℚ) (P : ℚ[X]) (a : ℚ) (F : (ZMod 2)[X]) : Prop where
  top : Top t a P F
  lower : B^2 ≤ a
  base : X^2 ∣ F
  guard : a = B^2 → ¬ X^3 ∣ F

lemma Step.start (h : Step b P Q) (ht : t ≠ 0) (hp : 1 < ν b * ν t) :
    ∃ a F, Zone t (ν b * ν t) P a F := by
  obtain ⟨nb,q,A,hq,hA,-,rfl,-⟩ := h
  obtain ⟨F,G,g,f,-⟩ := form_exists ht hq nb
  obtain ⟨rfl,rfl⟩ := g.at_large hp
  rw [max_eq_right hp.le] at f
  have z : A ≠ 0 := by intro e; rw [e, coeff_zero, padicNorm.zero] at hA; exact zero_ne_one hA
  obtain ⟨u,H,m⟩ := exists_top ht z
  have s : 1 ≤ u := hA ▸ m.at_zero
  refine ⟨_,_, m.mul f.sq, le_mul_of_one_le_left (sq_nonneg _) s, dvd_mul_left _ _, ?_⟩
  intro e
  have y : u = 1 := mul_right_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans hp).ne')
    (e.trans (one_mul _).symm)
  rw [at_two]
  exact m.const.mpr (hA.trans y.symm)

#print axioms Run.cut
#print axioms Run.nonzero
#print axioms load_cons
#print axioms Step.start
end
end SigmaGlide

/- Backward propagation through the part before a maximal slope. The coefficient at two rules out an equal-height cancellation. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

lemma Zone.strict (s : Zone t B Q a U) (p : 1 < B) (h : x ≤ B)
    (g : Form x F G) (m : Top t c (P+1) H)
    (v : ν (P.coeff 0+1) = 1/2) (e : c * (max 1 x)^2 = a) (r : H*G = U) :
    1 < c := by
  by_contra! l
  have z := s.lower
  have y := mul_le_of_le_one_left (sq_nonneg (max 1 x)) l
  have d := max_le p.le h
  have k : (max 1 x)^2 ≤ B^2 := by nlinarith [le_max_left (1 : ℚ) x]
  have j := z.antisymm ((e.symm.le.trans y).trans k)
  have j' := k.antisymm ((z.trans e.symm.le).trans y)
  have z' : 1 < x := by
    by_contra! z'
    rw [max_eq_left z'] at j'
    nlinarith
  have c' : c = 1 := mul_right_cancel₀ (pow_ne_zero 2 (zero_lt_one.trans
    (z'.trans_le (le_max_right _ _))).ne') (e.trans (j.symm.trans (j'.symm.trans (one_mul _).symm)))
  apply s.guard j.symm
  rw [← r, (g.at_large z').2, at_two]
  by_contra u
  have a' := m.const.mp u
  rw [coeff_add, coeff_one_zero, v, c'] at a'
  norm_num at a'

lemma Step.back (h : Step b P Q) (ht : t ≠ 0) (p : 1 < B)
    (le : ν b * ν t ≤ B) (s : Zone t B Q a U) (v : (X+1)^n ∣ U) :
    ∃ V, Zone t B P a V ∧ (X+1)^((if ν b * ν t = 1 then 2 else 0) + n) ∣ V := by
  obtain ⟨nb,q,A,hq,-,hA,rfl,w⟩ := h
  obtain ⟨F,G,g,f,r⟩ := form_exists ht hq nb
  have z : A+1 ≠ 0 := by
    intro e
    have l := congrArg (fun P : ℚ[X] => P.coeff 0) e
    simp only [coeff_add, coeff_one_zero, coeff_zero] at l
    rw [l,padicNorm.zero] at hA; norm_num at hA
  obtain ⟨c,H,m⟩ := exists_top ht z
  have high : 1 < a := by nlinarith [s.lower]
  have u := s.top.add_one high
  rw [w] at u
  obtain ⟨e,d⟩ := (m.mul r).uniq u
  have l := s.strict p le g m hA e d
  have y := (m.unadd l).mul f.sq
  rw [e] at y
  subst U
  exact ⟨_, ⟨y,s.lower,g.base s.base,fun t k => s.guard t (g.keep k)⟩,g.lift v⟩

lemma Run.back (h : Run L P Q) (ht : t ≠ 0) (p : 1 < B)
    (le : ∀ b ∈ L, ν b * ν t ≤ B) (s : Zone t B Q a U) :
    ∃ V, Zone t B P a V ∧ (X+1)^(load t L) ∣ V := by
  induction h with
  | nil => exact ⟨_,s,by simp [load]⟩
  | cons w _ ih =>
    obtain ⟨V,hV,hk⟩ := ih (fun b e => le b (List.mem_cons_of_mem _ e)) s
    rw [load_cons]
    exact w.back ht p (le _ List.mem_cons_self) hV hk

#print axioms Zone.strict
#print axioms Step.back
#print axioms Run.back
end
end SigmaGlide

/- Forward propagation when the starting norm dominates all remaining line norms squared. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

lemma Step.enter (h : Step b P Q) (ht : t ≠ 0) (p : 2 ≤ ν b * ν t) :
    ∃ a F, Top t a Q F ∧ X^2 ∣ F ∧ (ν b * ν t)^2 / 2 ≤ a := by
  obtain ⟨nb,q,A,hq,-,hA,-,w⟩ := h
  obtain ⟨F,G,g,-,r⟩ := form_exists ht hq nb
  obtain ⟨rfl,rfl⟩ := g.at_large (by linarith)
  have l : ν ((A+1).coeff 0) = 1/2 := by rw [coeff_add, coeff_one_zero,hA]
  have z : A+1 ≠ 0 := by
    intro e
    rw [e,coeff_zero,padicNorm.zero] at l; norm_num at l
  obtain ⟨c,H,m⟩ := exists_top ht z
  rw [max_eq_right (show 1 ≤ ν b * ν t by linarith)] at r
  have u := m.mul r
  rw [← w] at u
  have d : 1/2 ≤ c := l ▸ m.at_zero
  have k : (ν b * ν t)^2/2 ≤ c * (ν b * ν t)^2 := by
    linarith [mul_le_mul_of_nonneg_right d (sq_nonneg (ν b * ν t))]
  exact ⟨_,_,u.unadd (by nlinarith),dvd_mul_left _ _,k⟩

lemma Step.forward (h : Step b P Q) (ht : t ≠ 0)
    (p : (max 1 (ν b * ν t))^2 < a) (u : Top t a P U) :
    ∃ V, Top t a Q V ∧ ∀ n : ℕ, (X+1)^n ∣ V →
      (X+1)^((if ν b * ν t = 1 then 2 else 0) + n) ∣ U := by
  obtain ⟨nb,q,A,hq,hA,-,rfl,w⟩ := h
  obtain ⟨F,G,g,f,r⟩ := form_exists ht hq nb
  have z : A ≠ 0 := by
    intro e
    rw [e,coeff_zero,padicNorm.zero] at hA
    exact zero_ne_one hA
  obtain ⟨c,H,m⟩ := exists_top ht z
  obtain ⟨e,rfl⟩ := (m.mul f.sq).uniq u
  have y : 1 < c := by
    by_contra! k
    exact p.not_ge (e.symm.le.trans (mul_le_of_le_one_left (sq_nonneg _) k))
  have s := (m.add_one y).mul r
  rw [e, ← w] at s
  exact ⟨_,s.unadd (by nlinarith [le_max_left (1:ℚ) (ν b * ν t)]),fun _ k => g.lift k⟩

lemma Run.forward (h : Run L P Q) (ht : t ≠ 0)
    (le : ∀ b ∈ L, (max 1 (ν b * ν t))^2 < a) (u : Top t a P U) :
    (X+1)^(load t L) ∣ U := by
  induction h generalizing U with
  | nil => simp [load]
  | cons w _ ih =>
    obtain ⟨V,v,g⟩ := w.forward ht (le _ List.mem_cons_self) u
    rw [load_cons]
    exact g _ (ih (fun b e => le _ (List.mem_cons_of_mem _ e)) v)

lemma Step.after (h : Step b P Q) (g : Run L Q R) (ht : t ≠ 0)
    (p : 2 ≤ ν b * ν t) (le : ∀ x ∈ L, ν x < ν b) :
    ∃ a F, Top t a Q F ∧ X^2 ∣ F ∧ (X+1)^(load t L) ∣ F := by
  obtain ⟨a,F,m,d,r⟩ := h.enter ht p
  refine ⟨a,F,m,d,g.forward ht ?_ m⟩
  intro x hx
  have e : max 1 (ν x * ν t) ≤ (ν b * ν t)/2 := by
    apply max_le (by linarith)
    linarith [mul_le_mul_of_nonneg_right (half (le x hx)) (padicNorm.nonneg (p:=2) t)]
  nlinarith [le_max_left (1:ℚ) (ν x * ν t)]

#print axioms Step.enter
#print axioms Step.forward
#print axioms Run.forward
#print axioms Step.after
end
end SigmaGlide

/- The widths at distinct two-adic radii have disjoint interiors. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

lemma width (h : F ≠ 0) (k : (X+1)^n ∣ F) :
    F.natTrailingDegree + n ≤ F.natDegree := by
  obtain ⟨G,rfl⟩ := k
  have p := left_ne_zero_of_mul h
  have q := right_ne_zero_of_mul h
  have z : ((X+1 : (ZMod 2)[X])^n).natTrailingDegree = 0 := by
    apply natTrailingDegree_eq_zero.mpr
    right
    rw [coeff_zero_eq_eval_zero]; simp
  have y : (X+1 : (ZMod 2)[X]).natDegree = 1 := by
    simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
  rw [natTrailingDegree_mul p q, z, natDegree_mul p q, natDegree_pow, y]
  have g := G.natTrailingDegree_le_natDegree
  omega

lemma gap (a : Top r x P F) (b : Top s y P G) (p : r ≠ 0) (e : ν r < ν s) :
    F.natDegree ≤ G.natTrailingDegree := by
  by_contra! z
  obtain ⟨k,hk,eq⟩ : ∃ k : ℕ, 0 < k ∧ F.natDegree = G.natTrailingDegree + k :=
    ⟨F.natDegree-G.natTrailingDegree, by omega, by omega⟩
  have u := (a.bound G.natTrailingDegree).trans_eq a.peak.symm
  have v := (b.bound F.natDegree).trans_eq b.left.symm
  rw [mass_eq, mass_eq, eq, pow_add, mul_left_comm] at u
  rw [mass_eq, mass_eq, eq, pow_add] at v
  have d : 0 < ν (P.coeff (G.natTrailingDegree + k)) := by
    rw [← eq]
    apply pos
    intro w
    have t := a.peak
    rw [mass,w,zero_mul,padicNorm.zero] at t
    exact a.pos.ne t
  have s1 := pos p
  have s2 := s1.trans e
  have i := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e s1.le hk.ne') d
  rw [mul_comm (ν (P.coeff G.natTrailingDegree))] at u
  rw [mul_left_comm, mul_comm (ν (P.coeff G.natTrailingDegree))] at v
  exact (not_lt.mpr ((le_of_mul_le_mul_left v (pow_pos s2 _)).trans
    (le_of_mul_le_mul_left u (pow_pos s1 _)))) i

#print axioms width
#print axioms gap
end
end SigmaGlide

/- Charging each occurrence twice, including repetitions at the same radius. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

def rad (b : ℚ) := 1/b

lemma rad_ne (p : b ≠ 0) : rad b ≠ 0 := one_div_ne_zero p

lemma rad_eq (p : b ≠ 0) : ν b * ν (rad b) = 1 := by
  rw [rad,padicNorm.div,padicNorm.one,mul_one_div,div_self (padicNorm.nonzero p)]

lemma rad_big (p : b ≠ 0) (h : ν b < ν x) : 2 ≤ ν x * ν (rad b) := by
  rw [rad,padicNorm.div,padicNorm.one,mul_one_div]
  exact (le_div_iff₀ (pos p)).mpr (half h)

lemma rad_mono (p : b ≠ 0) (h : ν b < ν x) : ν (rad x) < ν (rad b) := by
  rw [rad,rad,padicNorm.div,padicNorm.div,padicNorm.one]
  exact one_div_lt_one_div_of_lt (pos p) h

lemma partition (t : ℚ) (L : List ℚ) :
    load t L + 2*(L.filter fun b => ν b * ν t ≠ 1).length = 2*L.length := by
  induction L with
  | nil => simp [load]
  | cons b L ih =>
    rw [load_cons,List.length_cons]
    by_cases z : ν b * ν t = 1 <;> simp [z] at ih ⊢ <;> omega

lemma spend {L : List ℚ} {n : ℕ} (hn : 2 ≤ n) (p : ∀ b ∈ L, b ≠ 0)
    (h : ∀ b ∈ L, ∃ a F, Top (rad b) a P F ∧ (X+1)^(load (rad b) L) ∣ F ∧
      X^2 ∣ F ∧ F.natDegree ≤ n) : 2 * L.length + 2 ≤ n := by
  by_cases z : L = []
  · simpa [z] using hn
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil L z
  obtain ⟨b,hb,u⟩ := L.toFinset.exists_min_image (padicNorm 2) ⟨w,List.mem_toFinset.mpr hw⟩
  have m := List.mem_toFinset.mp hb
  have nb := p b m
  obtain ⟨a,F,f,v,y0,k⟩ := h b m
  have w0 : 2 ≤ F.natTrailingDegree := by
    by_contra! l
    exact (trailingCoeff_nonzero_iff_nonzero.mpr f.ne) (X_pow_dvd_iff.mp y0 _ l)
  let M := L.filter fun x => ν x * ν (rad b) ≠ 1
  have sub : M.Sublist L := List.filter_sublist
  have eq : load (rad b) L + 2*M.length = 2*L.length := partition _ _
  have l : 0 < load (rad b) L := Nat.mul_pos (by decide)
    (List.length_filter_pos_iff.mpr ⟨b,m,by simp [rad_eq nb]⟩)
  have d : M.length < L.length := by omega
  have j : 2*M.length + 2 ≤ F.natTrailingDegree := by
    apply spend (L:=M) w0 (fun x hx => p x (sub.subset hx))
    intro x hx
    have j := sub.subset hx
    obtain ⟨c,G,g,r,zz,o⟩ := h x j
    have gt : ν b < ν x := by
      refine (u x (List.mem_toFinset.mpr j)).lt_of_ne ?_
      intro t
      have w := of_decide_eq_true (List.mem_filter.mp hx).2
      exact w (by rw [← t, rad_eq nb])
    have y : load (rad x) M ≤ load (rad x) L :=
      Nat.mul_le_mul_left 2 (sub.filter _).length_le
    exact ⟨c,G,g,(pow_dvd_pow _ y).trans r, zz, gap g f (rad_ne (p x j)) (rad_mono nb gt)⟩
  have d1 := width f.ne v
  omega
termination_by L.length
decreasing_by exact d

#print axioms rad_ne
#print axioms rad_eq
#print axioms rad_big
#print axioms rad_mono
#print axioms partition
#print axioms spend
end
end SigmaGlide

/- The first two powers of the variable cannot contribute to the count, on either side. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

lemma line_deg (x : ℚ) (p : b ≠ 0) : (line x b).natDegree = 1 := by
  rw [line,natDegree_C_add,natDegree_C_mul p,natDegree_X]

lemma plus_one (P : ℚ[X]) : (P+1).natDegree = P.natDegree := by
  simpa only [map_one] using (natDegree_add_C (p:=P) (a:=1))

lemma Step.degree (s : Step b P Q) : Q.natDegree ≤ P.natDegree ∧ 2 ≤ P.natDegree := by
  obtain ⟨nb,q,A,-,hA,-,rfl,w⟩ := s
  have e := line_deg q nb
  have z : A ≠ 0 := by
    intro h
    rw [h,coeff_zero,padicNorm.zero] at hA
    exact zero_ne_one hA
  have g : line q b ≠ 0 := by intro y; rw [y,natDegree_zero] at e; omega
  rw [natDegree_mul z (pow_ne_zero _ g), natDegree_pow,e]
  refine ⟨?_, by omega⟩
  rw [← plus_one Q, w]
  apply natDegree_mul_le.trans
  rw [plus_one, phi, plus_one]
  apply Nat.add_le_add_left
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_pow,e]
  · rw [e]; omega

lemma Run.degree (s : Run L P Q) : Q.natDegree ≤ P.natDegree := by
  induction s with
  | nil => exact le_rfl
  | cons h _ ih => exact ih.trans h.degree.1

def fewer (B : ℚ) (L : List ℚ) := L.filter fun b => ν b < B

lemma Run.left_limit (h : Run L P Q) (s : Step b Q R) (le : ∀ x ∈ L, ν x ≤ ν b) :
    2 * (fewer (ν b) L).length + 2 ≤ P.natDegree := by
  have sub : (fewer (ν b) L).Sublist L := List.filter_sublist
  apply spend (P:=P) (s.degree.2.trans h.degree) (fun x hx => h.nonzero x (sub.subset hx))
  intro x hx
  have nx := h.nonzero x (sub.subset hx)
  have e := of_decide_eq_true (List.mem_filter.mp hx).2
  have a : 1 < ν b * ν (rad x) := by linarith [rad_big nx e]
  have t := rad_ne nx
  obtain ⟨c,F,u⟩ := s.start t a
  obtain ⟨V,v,d⟩ := h.back t a (fun y hy =>
    mul_le_mul_of_nonneg_right (le y hy) (padicNorm.nonneg _)) u
  have z : load (rad x) (fewer (ν b) L) ≤ load (rad x) L :=
    Nat.mul_le_mul_left 2 (sub.filter _).length_le
  exact ⟨c,V,v.top,(pow_dvd_pow _ z).trans d,v.base,v.top.degree⟩

lemma Step.right_limit (s : Step b P Q) (h : Run L Q R) (le : ∀ x ∈ L, ν x < ν b) :
    2 * L.length + 2 ≤ P.natDegree := by
  apply spend (P:=Q) s.degree.2 h.nonzero
  intro x hx
  have nx := h.nonzero x hx
  obtain ⟨a,F,g,y,d⟩ := s.after h (rad_ne nx) (rad_big nx (le x hx)) le
  exact ⟨a,F,g,d,y,g.degree.trans s.degree.1⟩

#print axioms line_deg
#print axioms plus_one
#print axioms Step.degree
#print axioms Run.degree
#print axioms Run.left_limit
#print axioms Step.right_limit
end
end SigmaGlide

/- At most D minus two submaximal slopes in arbitrary degree D. -/

namespace SigmaGlide
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}

lemma last_split (z : L ≠ []) :
    ∃ l b r, L = l ++ b :: r ∧ (∀ x ∈ l, ν x ≤ ν b) ∧ (∀ x ∈ r, ν x < ν b) := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases u : L = []
    · exact ⟨[],a,[],by simp [u]⟩
    obtain ⟨l,b,r,h,v,w⟩ := ih u
    rcases le_or_gt (ν a) (ν b) with e|e
    · refine ⟨a::l,b,r,by rw [h,List.cons_append],?_,w⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|d
      · exact e
      · exact v _ d
    · refine ⟨[],a,L,rfl,by simp,?_⟩
      intro x hx
      rw [h] at hx
      rcases List.mem_append.mp hx with d|d
      · exact (v x d).trans_lt e
      rcases List.mem_cons.mp d with rfl|k
      · exact e
      · exact (w x k).trans e

theorem Run.slopes (h : Run L P Q) (z : L ≠ []) :
    ∃ b ∈ L, (∀ x ∈ L, ν x ≤ ν b) ∧ (fewer (ν b) L).length + 2 ≤ P.natDegree := by
  obtain ⟨l,b,r,rfl,v,w⟩ := last_split z
  obtain ⟨S,k,g⟩ := h.cut
  cases g with
  | cons s j =>
    refine ⟨b,List.mem_append.mpr (.inr List.mem_cons_self),?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with d|d
      · exact v _ d
      rcases List.mem_cons.mp d with rfl|d
      · exact le_rfl
      · exact (w _ d).le
    · have l1 := k.left_limit s v
      have l2 := (s.right_limit j w).trans k.degree
      have e : fewer (ν b) r = r := List.filter_eq_self.mpr (fun x hx => decide_eq_true (w x hx))
      have d : fewer (ν b) (l ++ b::r) = fewer (ν b) l ++ r := by
        unfold fewer at e ⊢
        simp [e]
      rw [d, List.length_append]
      omega

lemma Step.odd (h : Step b P Q) : ν (P.coeff 0) = 1 := by
  obtain ⟨_,q,A,hq,hA,-,rfl,-⟩ := h
  rw [coeff_zero_eq_eval_zero,eval_mul,eval_pow,← coeff_zero_eq_eval_zero,
    line,eval_add,eval_mul,eval_C,eval_C,eval_X,mul_zero,add_zero,padicNorm.mul,power,hq,hA]
  norm_num

lemma Run.normalized (h : Run L P Q) (ht : t ≠ 0) (e : ∀ b ∈ L, ν b * ν t ≤ 1)
    (r : P.natDegree < load t L) : ∃ F, Top t 1 P F := by
  have j : ν (P.coeff 0) = 1 := by
    cases h with
    | nil => simp [load] at r
    | cons k _ => exact k.odd
  have n : P ≠ 0 := by intro u; rw [u,coeff_zero,padicNorm.zero] at j; exact zero_ne_one j
  obtain ⟨a,F,v⟩ := exists_top ht n
  have k : 1 ≤ a := j ▸ v.at_zero
  rcases k.eq_or_lt with y|y
  · exact ⟨F, y.symm ▸ v⟩
  have i := h.forward ht (fun b hb => by rw [max_eq_left (e b hb),one_pow]; exact y) v
  have g := width v.ne i
  have a0 := v.degree
  omega

#print axioms last_split
#print axioms Run.slopes
#print axioms Step.odd
#print axioms Run.normalized
end
end SigmaGlide
