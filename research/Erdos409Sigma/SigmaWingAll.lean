import Mathlib

/-! Logarithmic length for prime pairs on polynomial trajectories in arbitrary degree. See SigmaWing.logarithmic. -/

/- The dyadic slopes of polynomial prime-square trajectories in all degrees. -/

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

/- No translated polynomial cycle through prime pairs of arbitrary size. -/


/- A linear polynomial taking prime values in two periods of residues avoids every small nonzero slope. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def Large (p : ℕ) (f : ℚ[X]) :=
  ∀ i ≤ 2*p+1,∃ v : ℕ,v.Prime ∧ 1<v ∧ f.eval (i:ℚ)=v

lemma Large.positive (v : Large p f) : 1 < f.eval 0 := by
  obtain ⟨n,h,_,e⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at e
  rw [e]
  exact_mod_cast h.one_lt

lemma Large.nonzero (v : Large p f) : f≠0 := by
  intro h
  have t := v.positive
  norm_num [h] at t

lemma Large.obstruction (v : Large p f) (w : 0<k) (t : k ≤ p)
    (e : (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0+k*i) ∨
      (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0-k*i)) : False := by
  obtain ⟨a,_,_,h⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at h
  let M := k+1
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have u : (k:ZMod M) = -1 := eq_neg_of_add_eq_zero_left (by
    rw [←Nat.cast_add_one]; exact ZMod.natCast_self M)
  obtain ⟨z,y⟩ : ∃ z : ZMod M,∀ i : ℕ,(i:ZMod M)=z →
      ∀ n : ℕ,f.eval (i:ℚ)=n → (n:ZMod M)=0 := by
    rcases e with l|l
    · refine ⟨a,fun i r n d => ?_⟩
      rw [l,h] at d
      have b : a+k*i=n := by exact_mod_cast d
      rw [←b,Nat.cast_add,Nat.cast_mul,u,r]
      ring
    · refine ⟨-(a:ZMod M),fun i r n d => ?_⟩
      rw [l,h,sub_eq_iff_eq_add] at d
      have b : a=n+k*i := by exact_mod_cast d
      have c := congrArg (fun x : ℕ => (x:ZMod M)) b
      simp only [Nat.cast_add,Nat.cast_mul,u,r] at c
      linear_combination -c
  have d : z.val < k+1 := ZMod.val_lt z
  obtain ⟨n,s,b,c⟩ := v z.val (by omega)
  have j : M∣n := (ZMod.natCast_eq_zero_iff n M).mp (y _ (ZMod.natCast_zmod_val z) _ c)
  have hM : 1 < M := by unfold M; omega
  have g : ((z.val+M:ℕ) : ZMod M) = z := by
    rw [Nat.cast_add,ZMod.natCast_self, add_zero,ZMod.natCast_zmod_val]
  obtain ⟨u',s',_,c'⟩ := v (z.val+M) (by unfold M; omega)
  have j' : M ∣ u' := (ZMod.natCast_eq_zero_iff _ M).mp (y _ g _ c')
  have x := (s.eq_one_or_self_of_dvd _ j).resolve_left hM.ne'
  have x' := (s'.eq_one_or_self_of_dvd _ j').resolve_left hM.ne'
  have a' : f.eval ((z.val+M:ℕ):ℚ) = f.eval (z.val:ℚ) := by rw [c',c,← x,← x']
  have u0 : 0 < (k:ℚ) * M := by positivity
  rcases e with l|l <;> rw [l,l,Nat.cast_add] at a' <;> linarith

#print axioms Large.positive
#print axioms Large.nonzero
#print axioms Large.obstruction
end
end SigmaTranslatedPrimePure

/- An affine coordinate contributes at most the reciprocal of the period to the normalized change in the next coefficient. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma linear (h : f.natDegree=1) (z : ℚ) :
    f.eval z=f.eval 0+f.leadingCoeff*z := by
  have r (y : ℚ) : f.eval y=f.coeff 1*y+f.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.le]
    simp
  rw [r,r,leadingCoeff,h]
  ring

def contribution (f : ℚ[X]) : ℚ :=
  if f.natDegree=1 then 1/f.leadingCoeff else 0

lemma Large.limit (v : Large p f) (t : 0 < p) :
    (p:ℚ)*contribution f ≤ 1 := by
  unfold contribution
  split
  next h =>
    have y := leadingCoeff_ne_zero.mpr v.nonzero
    rcases lt_or_gt_of_ne y with b|b
    · have a := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) p)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one b.le)
      exact a.trans zero_le_one
    rw [←mul_div_assoc,mul_one,div_le_iff₀ b,one_mul]
    by_contra! u
    obtain ⟨m,_,_,e⟩ := v 0 (Nat.zero_le _)
    obtain ⟨n,_,_,j⟩ := v 1 (by omega)
    rw [Nat.cast_zero] at e
    rw [Nat.cast_one,linear h,e,mul_one] at j
    have g : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
    have w : ((n-m:ℕ):ℚ)=f.leadingCoeff := by rw [Nat.cast_sub g.le];linarith
    have c : n-m ≤ p := by exact_mod_cast (w.trans_le u.le)
    apply v.obstruction (by omega : 0<n-m) c
    exact Or.inl (fun i => by rw [linear h,w])
  simp

#print axioms linear
#print axioms Large.limit
end
end SigmaTranslatedPrimePure

/- Translation by one adds the degree times the leading coefficient in the next slot. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma translated (s : f.natDegree=d+1) :
    (taylor 1 f).coeff d - f.coeff d = (d+1:ℕ)*f.leadingCoeff := by
  have h : (hasseDeriv d f).natDegree ≤ 1 := by
    rw [natDegree_hasseDeriv,s]
    omega
  rw [taylor_coeff]
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h]
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_one,hasseDeriv_coeff,
    zero_add,Nat.choose_self,Nat.cast_one,one_mul,add_sub_cancel_right,leadingCoeff,s]
  rw [Nat.add_comm 1 d,Nat.choose_succ_self_right]

lemma more (h : 0 < f.natDegree) (t : g+1=f) :
    g.natDegree=f.natDegree ∧ g.leadingCoeff=f.leadingCoeff := by
  have v : 0 < g.natDegree := by
    by_contra! k
    obtain ⟨x,b⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero k)
    rw [←t,←b,←map_one C,←map_add,natDegree_C] at h
    omega
  have w : (1:ℚ[X]).natDegree < g.natDegree := by simpa using v
  rw [←t]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt w).symm,by
    rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree w)]⟩

#print axioms translated
#print axioms more
end
end SigmaTranslatedPrimePure

/- Adding one to the cofactor and replacing the base square by its cyclotomic sum preserve degrees and increase absolute leading coefficients exactly in degree zero. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def phi (q : ℚ[X]) := q^2+q+1

structure Gains (f g : ℚ[X]) : Prop where
  live : g ≠ 0
  degree : g.natDegree=f.natDegree
  weak : |f.leadingCoeff| ≤ |g.leadingCoeff|
  strict : f.natDegree=0 → |f.leadingCoeff| < |g.leadingCoeff|

lemma Gains.of_degree (h : g.natDegree < f.natDegree) : Gains f (f+g) := by
  have e : (f+g).leadingCoeff=f.leadingCoeff :=
    by rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  exact ⟨leadingCoeff_ne_zero.mp (e ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega))),
    natDegree_add_eq_left_of_natDegree_lt h,by rw [e],fun a => by omega⟩

lemma Large.first (v : Large p a) : Gains a (a+1) := by
  by_cases h : a.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_one C,←map_add]
    refine ⟨C_ne_zero.mpr (by linarith),by simp,?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos (by linarith),abs_of_pos (by linarith)] <;> linarith
  exact Gains.of_degree (by rw [natDegree_one];omega)

lemma Large.second (v : Large p q) : Gains (q^2) (phi q) := by
  unfold phi
  by_cases h : q.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_pow,←map_add,←map_one C,←map_add]
    have w : 0 < x^2 := by positivity
    refine ⟨C_ne_zero.mpr (by linarith),by simp only [natDegree_C],?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos w,abs_of_pos (by linarith)] <;> linarith
  rw [add_assoc]
  apply Gains.of_degree
  rw [natDegree_pow,v.first.degree]
  omega

#print axioms Gains.of_degree
#print axioms Large.first
#print axioms Large.second
end
end SigmaTranslatedPrimePure

/- For any transition the state degree stays fixed and the absolute leading coefficient is nondecreasing. Equality excludes both constant coordinates. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def state (a q : ℚ[X]) := a*q^2

lemma degree (h : Large p a) (v : Large p q) :
    (state a q).natDegree=a.natDegree+2*q.natDegree := by
  rw [state,natDegree_mul h.nonzero (pow_ne_zero _ v.nonzero),natDegree_pow]

lemma gain (h : Large p a) (v : Large p q)
    (t : 0 < (state a q).natDegree) (s : f+1=(a+1)*phi q) :
    f.natDegree=(state a q).natDegree ∧
    |(state a q).leadingCoeff| ≤ |f.leadingCoeff| ∧
    (|f.leadingCoeff|=|(state a q).leadingCoeff| →
      0<a.natDegree ∧ 0<q.natDegree) := by
  have e := more (f:=(a+1)*phi q) (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    rwa [← degree h v]) s
  refine ⟨e.1.trans ?_,?_⟩
  · rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow,degree h v]
  rw [e.2,state,leadingCoeff_mul,leadingCoeff_mul,abs_mul,abs_mul]
  refine ⟨mul_le_mul h.first.weak v.second.weak (abs_nonneg _) (abs_nonneg _),fun z => ?_⟩
  have y := abs_pos.mpr (leadingCoeff_ne_zero.mpr h.nonzero)
  have u := abs_pos.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero 2 v.nonzero))
  constructor
  · by_contra! t
    exact z.not_gt ((mul_lt_mul_of_pos_right (h.first.strict (by omega)) u).trans_le
      (mul_le_mul_of_nonneg_left v.second.weak (abs_nonneg _)))
  by_contra! t
  have g := v.second.strict (by rw [natDegree_pow];omega)
  exact z.not_gt ((mul_lt_mul_of_pos_left g y).trans_le
    (mul_le_mul_of_nonneg_right h.first.weak (abs_nonneg _)))

#print axioms degree
#print axioms gain
end
end SigmaTranslatedPrimePure

/- Only linear coordinates enter the term of degree one below the state. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma sum_terms (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1) :
    (a*q+a+q^2+q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  rw [degree h v] at e
  rw [coeff_add,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < d),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d),state,leadingCoeff_mul,
    leadingCoeff_pow,add_zero,add_zero,mul_add]
  have r : (a*q).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution q := by
    unfold contribution
    have b := natDegree_mul h.nonzero v.nonzero
    split
    next z =>
      rw [show d=(a*q).natDegree by omega,←leadingCoeff,leadingCoeff_mul]
      have t := leadingCoeff_ne_zero.mpr v.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (a*q).natDegree < d),mul_zero]
  have s : (q^2).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution a := by
    unfold contribution
    have b := natDegree_pow q 2
    split
    next z =>
      rw [show d=(q^2).natDegree by omega,←leadingCoeff,leadingCoeff_pow]
      have t := leadingCoeff_ne_zero.mpr h.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (q^2).natDegree < d),mul_zero]
  rw [r,s,add_comm]

#print axioms sum_terms
end
end SigmaTranslatedPrimePure

/- A translated cycle with increasing initial state has positive coordinate degrees at every phase. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

structure Cycle (p : ℕ) (A Q : ℕ → ℚ[X]) : Prop where
  pos : 0<p
  big : ∀ i < p,Large p (A i) ∧ Large p (Q i)
  rule : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i)
  back : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))
  active : 0 < (state (A 0) (Q 0)).natDegree

def weight (A Q : ℕ → ℚ[X]) (i : ℕ) := |(state (A i) (Q i)).leadingCoeff|

lemma Cycle.equal_degree (g : Cycle p A Q) (i : ℕ) (h : i≤p) :
    (state (A i) (Q i)).natDegree=(state (A 0) (Q 0)).natDegree := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := g.big i h
    have t := ih (by omega)
    exact (gain a b (by rw [t];exact g.active) (g.rule i h)).1.trans t

lemma Cycle.degrees (g : Cycle p A Q) (h : i < p) :
    0 < (A i).natDegree ∧ 0 < (Q i).natDegree := by
  have t (j : ℕ) (v : j < p) :=
    (gain (g.big j v).1 (g.big j v).2
      (by rw [g.equal_degree j v.le];exact g.active) (g.rule j v)).2
  have m (j k : ℕ) (s : j ≤ k) (r : k ≤ p) : weight A Q j ≤ weight A Q k := by
    induction k, s using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (t k r).1
  have w : weight A Q p = weight A Q 0 := by
    rw [weight,weight,g.back,leadingCoeff_taylor]
  apply (t i h).2
  exact le_antisymm (((m (i+1) p h le_rfl).trans_eq w).trans (m 0 i (by omega) h.le)) (t i h).1

#print axioms Cycle.equal_degree
#print axioms Cycle.degrees
end
end SigmaTranslatedPrimePure

/- Each phase has the same leading coefficient and the normalized next coefficients differ by the two affine contributions. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma change_state (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1)
    (s : f+1=(a+1)*phi q) :
    f.leadingCoeff=(state a q).leadingCoeff ∧
      f.coeff d-(state a q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  have l := more (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    omega) s
  have p : f-state a q=a*q+a+q^2+q := by
    rw [eq_sub_of_add_eq s]
    unfold state phi
    ring
  refine ⟨l.2.trans ?_,?_⟩
  · have t : q.natDegree < (q^2).natDegree := by rw [natDegree_pow];omega
    have r : (q+1).natDegree < (q^2).natDegree := by rw [v.first.degree];exact t
    rw [phi,add_assoc (q^2),state,leadingCoeff_mul,leadingCoeff_mul,add_comm (q^2),
      leadingCoeff_add_of_degree_lt (degree_lt_degree r),add_comm a,
      leadingCoeff_add_of_degree_lt (degree_lt_degree (by simpa using u : (1:ℚ[X]).natDegree < a.natDegree))]
  rw [←coeff_sub,p,sum_terms h v u w e]

#print axioms change_state
end
end SigmaTranslatedPrimePure

/- Summing the individual prime progression bounds caps the possible translation contribution at two. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.ceiling (c : Cycle p A Q) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast c.pos)
  rw [mul_sum]
  have t : (∑ _i ∈ range p,(2:ℚ)) = p*2 := by simp
  apply le_trans _ t.le
  apply sum_le_sum
  intro i g
  obtain ⟨a,b⟩ := c.big i (mem_range.mp g)
  rw [mul_add]
  exact (add_le_add (a.limit c.pos) (b.limit c.pos)).trans_eq (by norm_num)

#print axioms Cycle.ceiling
end
end SigmaTranslatedPrimePure

/- The degree equals the sum of reciprocal slopes of the linear coordinates. This rules out translated cycles of any degree with the indicated prime samples. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.identity (c : Cycle p A Q) (e : (state (A 0) (Q 0)).natDegree=d+1) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) = (d+1:ℕ) := by
  let X i := state (A i) (Q i)
  have t (i : ℕ) (s : i < p) := change_state (c.big i s).1 (c.big i s).2
    (c.degrees s).1 (c.degrees s).2 ((c.equal_degree i s.le).trans e) (c.rule i s)
  have l (i : ℕ) (s : i≤p) : (X i).leadingCoeff=(X 0).leadingCoeff := by
    induction i with
    | zero => rfl
    | succ i ih => exact (t i s).1.trans (ih (by omega))
  have b : (X 0).leadingCoeff≠0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt c.active)
  apply mul_left_cancel₀ b
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range p,((X (i+1)).coeff d-(X i).coeff d) := by
      refine sum_congr rfl fun i g => ?_
      rw [←l i (mem_range.mp g).le]
      exact (t i (mem_range.mp g)).2.symm
    _ = (X p).coeff d-(X 0).coeff d := sum_range_sub (fun i => (X i).coeff d) p
    _ = _ := by rw [show X p=taylor 1 (X 0) from c.back,translated e,mul_comm]

theorem impossible (c : Cycle p A Q) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero c.active.ne'
  have z := c.ceiling
  rw [c.identity e] at z
  have l : d+1 ≤ 2 := by exact_mod_cast z
  have p := c.degrees c.pos
  rw [degree (c.big _ c.pos).1 (c.big _ c.pos).2] at e
  omega

#print axioms Cycle.identity
#print axioms impossible
end
end SigmaTranslatedPrimePure

/- Interpolate a truncated binomial expansion by rational polynomials of controlled degree. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}


def expandAt (d : ℕ) (u : ℕ → ℚ) :=
  ∑ i ∈ range d, C (u i / (i.factorial:ℚ)) * descPochhammer ℚ i

lemma expand_degree (d : ℕ) (u : ℕ → ℚ) : (expandAt d u).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i h
  exact natDegree_mul_le.trans (by simpa using (mem_range.mp h).le)

lemma expand_eval (d : ℕ) (u : ℕ → ℚ) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range d,u i * n.choose i := by
  rw [expandAt,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma truncate (u : ℕ → ℚ) (h : ∀ i ≥ d,u i=0) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range (n+1),u i*n.choose i := by
  rw [expand_eval]
  rcases le_total d (n+1) with a|a
  · exact sum_subset (range_mono a) fun i _ v => by
      rw [h i (le_of_not_gt (mt mem_range.mpr v)),zero_mul]
  exact (sum_subset (range_mono a) fun i _ v => by
    have t : n < i := le_of_not_gt (mt mem_range.mpr v)
    rw [Nat.choose_eq_zero_of_lt t,Nat.cast_zero,mul_zero]).symm

#print axioms expand_degree
#print axioms expand_eval
#print axioms truncate
end
end SigmaRecurrencePure

/- Sampling sufficiently many consecutive integers certifies a polynomial identity of the degree needed for a whole transition. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma identify (t : F.natDegree ≤ 3*d) (w : G.natDegree ≤ 3*d)
    (h : ∀ n : ℕ,n ≤ 3*d → F.eval (n:ℚ) = G.eval (n:ℚ)) : F=G := by
  apply eq_of_natDegree_lt_card_of_eval_eq F G (f:=fun i : Fin (3*d+1) => (i.val:ℚ))
  · exact Nat.cast_injective.comp Fin.val_injective
  · exact fun i => h _ (Nat.le_of_lt_succ i.isLt)
  simpa using max_le t w

lemma state_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    (state F G).natDegree ≤ 3*d := by
  unfold state
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  omega

lemma output_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    ((F+1)*phi G).natDegree ≤ 3*d := by
  apply natDegree_mul_le.trans
  have t : (F+1).natDegree ≤ d := natDegree_add_le_of_degree_le g (by simp)
  have y : (phi G).natDegree ≤ 2*d := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (by rw [natDegree_pow]; omega) (by omega)
  omega

#print axioms identify
#print axioms state_cost
#print axioms output_cost
end
end SigmaRecurrencePure

/- Collect the residue classes of one coordinate on a common bounded square of parameters. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

def horizon (k d p : ℕ) := k+p+p*(2*p+3*d+1)

structure Table (d p k : ℕ) (a : ℕ → ℕ) (A : ℕ → ℚ[X]) : Prop where
  low : ∀ i,(A i).natDegree ≤ d
  value : ∀ i ≤ p,∀ n ≤ 2*p+3*d+1,(A i).eval (n:ℚ)=a (k+i+p*n)


lemma Table.big (h : Table d p k a A)
    (s : ∀ i ≤ horizon k d p,(a i).Prime ∧ 1<a i)
    (t : i ≤ p) : Large p (A i) := by
  intro n r
  have e : k+i+p*n ≤ horizon k d p :=
    Nat.add_le_add (Nat.add_le_add_left t _) (Nat.mul_le_mul_left _ (by omega))
  exact ⟨_,(s _ e).1,(s _ e).2,h.value i t n (by omega)⟩


#print axioms Table.big
end
end SigmaRecurrencePure

/- The recurrence tables satisfy the transition as an identity, with translation by one after a full period. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma Table.state_eval (u : Table d p k a A) (v : Table d p k q Q) (b : i ≤ p)
    (c : n ≤ 2*p+3*d+1) :
    (state (A i) (Q i)).eval (n:ℚ)=(a (k+i+p*n)*q (k+i+p*n)^2:ℕ) := by
  rw [state,eval_mul,eval_pow,u.value i b n c,v.value i b n c,Nat.cast_mul,Nat.cast_pow]

lemma Table.back (u : Table d p k a A) (v : Table d p k q Q) :
    state (A p) (Q p) = taylor 1 (state (A 0) (Q 0)) := by
  apply identify (state_cost (u.low _) (v.low _))
    (by rw [natDegree_taylor];exact state_cost (u.low _) (v.low _))
  intro n e
  rw [u.state_eval v le_rfl (by omega),taylor_eval,←Nat.cast_succ,
    u.state_eval v (Nat.zero_le _) (by omega),Nat.mul_succ,show k+p+p*n=k+0+(p*n+p) by omega]

lemma Table.rule (u : Table d p k a A) (v : Table d p k q Q)
    (s : ∀ j < horizon k d p,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) (b : i < p) :
    state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i) := by
  apply identify (natDegree_add_le_of_degree_le (state_cost (u.low _) (v.low _)) (by simp))
    (output_cost (u.low _) (v.low _))
  intro n e
  have h : k+i+p*n < horizon k d p :=
    Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left b _) (Nat.mul_le_mul_left _ (by omega))
  rw [eval_add,eval_one,u.state_eval v b (by omega),eval_mul,eval_add,eval_one,phi,
    eval_add,eval_add,eval_pow,eval_one,u.value i b.le n (by omega),v.value i b.le n (by omega),
    show k+(i+1)+p*n=k+i+p*n+1 by omega]
  exact_mod_cast s _ h

#print axioms Table.state_eval
#print axioms Table.back
#print axioms Table.rule
end
end SigmaRecurrencePure

/- Positive large prime samples and the phase identities already force the initial state polynomial to be nonconstant. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma active {p : ℕ} (t : 0 < p)
    (h : ∀ i < p,Large p (A i) ∧ Large p (Q i))
    (s : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i))
    (w : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))) :
    0 < (state (A 0) (Q 0)).natDegree := by
  let x i := (state (A i) (Q i)).eval 0
  have e (i : ℕ) (b : i < p) : x i < x (i+1) := by
    have z := congrArg (fun g : ℚ[X] => g.eval 0) (s i b)
    change (state _ _+1).eval 0=(_*phi _).eval 0 at z
    rw [eval_add,eval_one,eval_mul,eval_add,eval_one,phi,eval_add,eval_add,eval_one,eval_pow] at z
    have a := (h i b).1.positive
    have q := (h i b).2.positive
    change (state _ _).eval 0 < (state _ _).eval 0
    conv_lhs => rw [state,eval_mul,eval_pow]
    nlinarith [mul_pos (zero_lt_one.trans a) (zero_lt_one.trans q)]
  have m : ∀ i,0 < i → i ≤ p → x 0 < x i := by
    intro i b
    induction i with
    | zero => omega
    | succ i ih =>
      intro k
      by_cases v : i=0
      · subst i;exact e _ k
      exact (ih (by omega) (by omega)).trans (e i k)
  have z := m p t le_rfl
  by_contra! g
  obtain ⟨b,k⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero g)
  unfold x at z
  rw [w,←k,taylor_eval,eval_C,eval_C] at z
  exact lt_irrefl _ z

#print axioms active
end
end SigmaRecurrencePure

/- A local smoothness condition on a finite sequence using half the forward difference. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
abbrev Row := ℕ → ℚ
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def whole (a : ℚ) := padicNorm 2 a≤1
def adv (f : Row) : Row := fun i => f (i+1)
def diff (f : Row) : Row := fun i => (f (i+1)-f i)/2

def All (n : ℕ) (f : Row) := ∀ i< n,whole (f i)

def Fine : ℕ → ℕ → Row → Prop
  | 0, n, f => All n f
  | d+1,n,f => All n f ∧ Fine d (n-1) (diff f)

lemma Fine.all (h : Fine d n f) : All n f := by
  cases d with
  | zero => exact h
  | succ d => exact h.1

lemma Fine.next (h : Fine (d+1) n f) : Fine d (n-1) (diff f) := h.2

lemma Fine.cut (h : Fine d n f) (t : m≤ n) : Fine d m f := by
  induction d generalizing f n m with
  | zero => exact fun i l => h.all i (l.trans_le t)
  | succ d ih =>
    exact ⟨fun i l => h.all i (l.trans_le t),ih h.next (Nat.sub_le_sub_right t 1)⟩

lemma Fine.lower (h : Fine (d+1) n f) : Fine d n f := by
  induction d generalizing f n with
  | zero => exact h.all
  | succ d ih => exact ⟨h.all,ih h.next⟩

lemma Fine.shift (h : Fine d n f) : Fine d (n-1) (adv f) := by
  induction d generalizing f n with
  | zero => exact fun i l => h.all (i+1) (by omega)
  | succ d ih =>
    exact ⟨fun i l => h.all (i+1) (by omega),ih h.next⟩

end
end SigmaOar

/- Changing representatives and constant sequences preserve regularity. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma Fine.congr (h : Fine d n f) (t : ∀ i< n,f i=g i) : Fine d n g := by
  induction d generalizing f g n with
  | zero => exact fun i l => (t i l) ▸ h.all i l
  | succ d ih =>
    refine ⟨fun i l => (t i l) ▸ h.all i l,ih h.next ?_⟩
    intro i l
    rw [diff,diff,t i (by omega),t (i+1) (by omega)]

lemma whole.zero : whole 0 := by simp [whole]
lemma whole.one : whole 1 := by simp [whole]

lemma whole.add (h : whole a) (k : whole b) : whole (a+b) :=
  padicNorm.nonarchimedean.trans (max_le h k)

lemma whole.mul (h : whole a) (k : whole b) : whole (a*b) := by
  rw [whole,padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) h).trans k

lemma whole.neg (h : whole a) : whole (-a) := by
  rwa [whole,padicNorm.neg]

lemma whole.nat (i : ℕ) : whole i := padicNorm.of_nat _
lemma whole.num (i : ℕ) [i.AtLeastTwo] : whole (OfNat.ofNat i) := by
  simpa only [Nat.cast_ofNat] using nat (OfNat.ofNat i)

lemma const (a : ℚ) (h : whole a) : Fine d n (fun _ => a) := by
  induction d generalizing a n with
  | zero => exact fun _ _ => h
  | succ d ih =>
    refine ⟨fun _ _ => h,?_⟩
    exact (ih _ whole.zero).congr fun _ _ => by simp [diff]

lemma Fine.zero : Fine d n 0 := const _ whole.zero
lemma Fine.one : Fine d n 1 := const _ whole.one
lemma Fine.num (i : ℕ) [i.AtLeastTwo] : Fine d n (OfNat.ofNat i) := const _ (whole.num i)

end
end SigmaOar

/- A half-difference product rule gives a ring of regular sequences. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma Fine.add (t : Fine d n f) (u : Fine d n g) : Fine d n (f+g) := by
  have v : All n (f+g) := fun i l => (t.all i l).add (u.all i l)
  induction d generalizing f g n with
  | zero => exact v
  | succ d ih =>
    refine ⟨v,(ih t.next u.next (fun i l => (t.next.all i l).add (u.next.all i l))).congr ?_⟩
    intro i _
    simp only [Pi.add_apply,diff]
    ring

lemma Fine.neg (t : Fine d n f) : Fine d n (-f) := by
  induction d generalizing f n with
  | zero => exact fun i l => (t.all i l).neg
  | succ d ih =>
    refine ⟨fun i l => (t.all i l).neg,(ih t.next).congr ?_⟩
    intro i _
    simp only [Pi.neg_apply,diff]
    ring

lemma Fine.sub (t : Fine d n f) (u : Fine d n g) : Fine d n (f-g) := by
  rw [sub_eq_add_neg]
  exact t.add u.neg

lemma Fine.mul (t : Fine d n f) (u : Fine d n g) : Fine d n (f*g) := by
  induction d generalizing f g n with
  | zero => exact fun i l => (t.all i l).mul (u.all i l)
  | succ d ih =>
    refine ⟨fun i l => (t.all i l).mul (u.all i l),?_⟩
    refine ((ih t.next (u.lower.cut (Nat.sub_le n 1))).add
      (ih t.lower.shift u.next)).congr ?_
    intro i _
    simp only [Pi.mul_apply,Pi.add_apply,adv,diff]
    ring

lemma Fine.pow (t : Fine d n f) (j : ℕ) : Fine d n (f^j) := by
  induction j with
  | zero => simpa only [pow_zero] using (Fine.one : Fine d n 1)
  | succ j ih => rw [pow_succ];exact ih.mul t

end
end SigmaOar

/- Inverting local units preserves regularity. Multiplication by two raises the order. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def UnitsOn (n : ℕ) (f : Row) := ∀ i< n,padicNorm 2 (f i)=1

lemma invert (h : padicNorm 2 a=1) : whole a⁻¹ := by
  simp only [whole,←one_div,padicNorm.div,padicNorm.one,h,div_one,le_refl]

lemma nonzero (h : padicNorm 2 a=1) : a≠0 := by intro z;simp [z] at h

lemma Fine.inv (t : Fine d n f) (u : UnitsOn n f) : Fine d n f⁻¹ := by
  induction d generalizing f n with
  | zero => exact fun i l => invert (u i l)
  | succ d ih =>
    refine ⟨fun i l => invert (u i l),?_⟩
    have g := ih (t.lower.cut (Nat.sub_le n 1)) (fun i l => u i (by omega))
    have j := ih t.lower.shift (fun i l => u (i+1) (by omega))
    refine ((t.next.neg.mul g).mul j).congr ?_
    intro i l
    have a := nonzero (u i (by omega))
    have b := nonzero (u (i+1) (by omega))
    simp only [Pi.inv_apply,Pi.mul_apply,Pi.neg_apply,adv,diff]
    field_simp
    ring

lemma Fine.twice (t : Fine d n f) : Fine (d+1) n (2*f) := by
  refine ⟨fun i l => (whole.num 2).mul (t.all i l),?_⟩
  refine (t.shift.sub (t.cut (Nat.sub_le n 1))).congr ?_
  intro i _
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.ofNat_apply,adv,diff]
  ring

end
end SigmaOar

/- Local odds, their ratios and their halves after subtraction. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma whole.int (z : ℤ) : whole z := padicNorm.of_int _

lemma whole.sub (h : whole a) (k : whole b) : whole (a-b) := by
  rw [sub_eq_add_neg];exact h.add k.neg

lemma whole.pow (h : whole a) (j : ℕ) : whole (a^j) := by
  induction j with
  | zero => rw [pow_zero];exact one
  | succ j ih => rw [pow_succ];exact ih.mul h

lemma whole.small (h : whole a) : padicNorm 2 (2*a)<1 := by
  have t : padicNorm 2 2=1/2 := by simpa using padicNorm.padicNorm_p (p:=2) (by decide)
  rw [padicNorm.mul,t]
  exact (mul_le_of_le_one_right (by norm_num) h).trans_lt (by norm_num)

end
end SigmaOar
/- Two ordinary half-differences control one stride-two difference divided by four. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

def skip (f : Row) : Row := fun i => (f (i+2)-f i)/4

def iter : ℕ → Row → Row
  | 0,f => f
  | d+1,f => iter d (skip f)

lemma Fine.skip (h : Fine (d+2) n f) : Fine d (n-2) (skip f) := by
  have u : Fine d (n-2) (diff (diff f)) := h.next.next
  refine ((h.next.lower.cut (show n-2≤ n-1 by omega)).add u).congr ?_
  intro i _
  simp only [Pi.add_apply,diff,SigmaOar.skip]
  ring

lemma Fine.iter (h : Fine (2*d) n f) (l : i+2*d< n) : whole (iter d f i) := by
  induction d generalizing f n with
  | zero => exact h.all _ (by omega)
  | succ d ih =>
    rw [Nat.mul_succ] at h
    exact ih h.skip (by omega)

def Solid (f : Row) := ∀ i,∃ z : ℤ,(z:ℚ)=f i

lemma Solid.iter (h : Solid f) (d i : ℕ) :
    ∃ z : ℤ,(z:ℚ)=2^(2*d)*iter d f i := by
  induction d generalizing i with
  | zero => simpa [SigmaOar.iter] using h i
  | succ d ih =>
    have a (j : ℕ) : SigmaOar.iter (d+1) f j=skip (SigmaOar.iter d f) j := by
      clear ih h
      induction d generalizing f with
      | zero => rfl
      | succ d t => exact t (f:=skip f)
    obtain ⟨x,s⟩ := ih (i+2)
    obtain ⟨y,t⟩ := ih i
    refine ⟨x-y,?_⟩
    rw [Int.cast_sub,s,t,a,skip,Nat.mul_succ,pow_add]
    ring

end
end SigmaOar

/- A dyadic rational integral at two is an ordinary integer. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma integral (h : whole a) (t : ∃ z : ℤ,(z:ℚ)=2^d*a) :
    ∃ z : ℤ,(z:ℚ)=a := by
  induction d with
  | zero => simpa using t
  | succ d ih =>
    obtain ⟨z,e⟩ := t
    have u : padicNorm 2 (z:ℚ)<1 := by
      rw [e,pow_succ',mul_assoc]
      exact (((whole.num 2).pow d).mul h).small
    obtain ⟨w,r⟩ := (padicNorm.int_lt_one_iff (p:=2) z).mp u
    rw [r,Int.cast_mul,Int.cast_natCast,Nat.cast_ofNat,pow_succ'] at e
    exact ih ⟨w,by linarith⟩

lemma tiny (h : whole a) (t : ∃ z : ℤ,(z:ℚ)=2^d*a) (g : |a|<1) : a=0 := by
  obtain ⟨z,rfl⟩ := integral h t
  have q : |z|<1 := by exact_mod_cast g
  obtain ⟨l,u⟩ := abs_lt.mp q
  simp [show z=0 by omega]

lemma vanish (h : Fine (2*d) n f) (a : Solid f) (l : i+2*d< n)
    (e : |iter d f i|<1) : iter d f i=0 :=
  tiny (h.iter l) (a.iter d i) e

end
end SigmaOar

/- Compared with their archimedean size, sufficiently high differences have too many factors of two. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}

lemma decay (z : ∀ i< n,|f i|<2^d) (l : i+2*d< n) : |iter d f i|<1 := by
  induction d generalizing f n with
  | zero => simpa [iter] using z i (by omega)
  | succ d ih =>
    refine ih (f:=skip f) (n:=n-2) ?_ (by omega)
    intro j w
    rw [skip,abs_div,abs_of_pos (by norm_num : (0:ℚ)<4)]
    apply (div_lt_iff₀ (by norm_num : (0:ℚ)<4)).mpr
    apply (abs_sub _ _).trans_lt
    have e := add_lt_add (z (j+2) (by omega)) (z j (by omega))
    rw [pow_succ] at e
    linarith

theorem zero (h : Fine (2*d) n f) (a : Solid f)
    (z : ∀ i< n,|f i|<2^d) (l : i+2*d< n) : iter d f i=0 :=
  vanish h a l (decay z l)

end
end SigmaOar

/- The stride-two Newton polynomial sums a fourfold multiple of its normalized difference. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

def co (f : Row) (i d : ℕ) := 4^d*iter d f i
def fit (f : Row) (d i : ℕ) := expandAt d (co f i)

lemma co_succ (f : Row) (i d : ℕ) : co f i (d+1)=4*co (skip f) i d := by
  rw [co,co,iter,pow_succ',mul_assoc]

lemma fit_start (f : Row) (i d : ℕ) : (fit f (d+1) i).eval 0=f i := by
  rw [fit,← Nat.cast_zero (R:=ℚ),expand_eval,sum_range_succ']
  simp [co,iter]

lemma fit_step (f : Row) (i d n : ℕ) :
    (fit f (d+1) i).eval ((n+1:ℕ):ℚ)-(fit f (d+1) i).eval (n:ℚ)=
      4*(fit (skip f) d i).eval (n:ℚ) := by
  simp only [fit,expand_eval]
  rw [sum_range_succ',sum_range_succ',Nat.choose_zero_right,Nat.choose_zero_right,
    add_sub_add_right_eq_sub,←sum_sub_distrib,Finset.mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [Nat.choose_succ_succ,Nat.cast_add,co_succ]
  ring

end
end SigmaOar

/- Interpolation recovers the whole observed window including the final difference stencil. -/

namespace SigmaOar
noncomputable section
open Filter Finset Polynomial
open scoped Classical
variable {f g x y z w : Row} {a b : ℚ} {d e n m k i j : ℕ}
variable {E B C V W : Row} {F : ℕ → ℚ[X]}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon)
variable {A Q : ℕ → ℕ}

lemma fit_eval (h : ∀ i,i+2*d< n → iter d f i=0)
    (l : i+2*j< n) : (fit f d i).eval (j:ℚ)=f (i+2*j) := by
  induction d generalizing f j n with
  | zero =>
    have a : f (i+2*j)=0 := h _ (by omega)
    simp [fit,expandAt,a]
  | succ d ih =>
    induction j with
    | zero => simp [fit_start]
    | succ j step =>
      have r := fit_step f i d j
      have u := ih (f:=skip f) (j:=j) (n:=n-2) (fun w z => h w (by omega)) (by omega)
      rw [step (by omega),u,skip,← show i+2*(j+1)=i+2*j+2 by omega] at r
      linarith

lemma table (h : Fine (2*d) n (fun i => (A i:ℚ)))
    (t : ∀ i< n,A i<2^d) (e : horizon 0 d 2< n) :
    ∃ G,Table d 2 0 A G := by
  let f : Row := fun i => A i
  have u : Solid f := fun j => ⟨A j,by simp [f]⟩
  have v : ∀ i< n,|f i|<2^d := by
    intro i r
    rw [show f i=(A i:ℚ) by rfl,abs_of_nonneg (by positivity)]
    exact_mod_cast t i r
  refine ⟨fit f d,fun i => expand_degree d (co f i),?_⟩
  intro i a j b
  rw [Nat.zero_add]
  apply fit_eval (f:=f) (n:=n) (fun _ l => zero h u v l)
  unfold horizon at e
  omega

end
end SigmaOar

#print axioms SigmaOar.Fine.add
#print axioms SigmaOar.Fine.mul
#print axioms SigmaOar.Fine.twice
#print axioms SigmaOar.Fine.inv
#print axioms SigmaOar.table
#print axioms SigmaOar.fit_eval
#print axioms SigmaOar.zero
#print axioms SigmaOar.whole.pow
#print axioms SigmaOar.whole.int

/- Over the residue field the cubic is invariant, and its difference takes two powers of the common linear form at every step. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}
open SigmaGlide
variable {A E S : ℚ[X]} {q : ℚ}

abbrev T : (ZMod 2)[X] := X+1

lemma tn : T ≠ 0 := by
  intro e
  have z := congrArg (Polynomial.eval 0) e
  simp [T] at z

lemma td : T.natDegree = 1 := by simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)

lemma tp : IsCoprime T (phi T) := Form.unit.free

lemma ch (F : (ZMod 2)[X]) : -F = F := by
  exact neg_eq_of_add_eq_zero_left (row_zero F)

lemma invariant (H : (ZMod 2)[X]) :
    (H+1)*phi T + 1 + T^3 = (H+T)*phi T := by
  have e : (H+1)*phi T + 1 + T^3 = (H+T)*phi T + (1+1) := by unfold phi; ring
  rw [e, row_zero, add_zero]

lemma next_ne (h : H.coeff 0 ≠ 0) : (H+1)*phi T + 1 ≠ 0 := by
  have c : H.coeff 0 = 1 := bit_eq (iff_of_false h one_ne_zero)
  rw [coeff_zero_eq_eval_zero] at c
  intro e
  have a := congrArg (Polynomial.eval 0) e
  rw [eval_add,eval_mul,eval_add,c,eval_one,eval_zero] at a
  have z : (1 : ZMod 2)+1 = 0 := by decide
  rw [z,zero_mul,zero_add] at a
  exact one_ne_zero a

lemma equal_line (ht : t ≠ 0) (hq : ν q = 1) (nb : b ≠ 0) (e : ν b * ν t = 1) :
    Top t 1 (line q b) T := by
  obtain ⟨F,G,h,f,_⟩ := form_exists ht hq nb
  rw [e] at h f
  rw [max_self] at f
  cases h with
  | small g => exact (lt_irrefl _ g).elim
  | unit => exact f
  | large g => exact (lt_irrefl _ g).elim

lemma advance (ht : t ≠ 0) (hq : ν q = 1) (nb : b ≠ 0) (e : ν b * ν t = 1)
    (ha : ν (A.coeff 0) = 1) (u : Top t 1 (A * line q b^2) F)
    (v : Q+1 = (A+1)*phi (line q b)) :
    ∃ H, Top t 1 A H ∧ F = H * T^2 ∧ Top t 1 Q ((H+1)*phi T + 1) := by
  have z : A ≠ 0 := by
    intro h
    rw [h,coeff_zero,padicNorm.zero] at ha
    exact zero_ne_one ha
  obtain ⟨a,H,g⟩ := exists_top ht z
  have l := equal_line ht hq nb e
  have y := g.mul l.sq
  rw [one_pow,mul_one] at y
  obtain ⟨rfl,rfl⟩ := u.uniq y
  refine ⟨H,g,rfl,next_ne (g.const.mpr ha),1,one_ne_zero,padicNorm.one,?_⟩
  have o := (unity t).red (x:=1) padicNorm.one
  have p := ((g.red (x:=1) padicNorm.one).add o).mul (l.phi_eq.red (x:=1) padicNorm.one)
  rw [one_mul,← v] at p
  have m := constant t (neg_ne_zero.mpr (one_ne_zero : (1:ℚ) ≠ 0))
  rw [padicNorm.neg,padicNorm.one,map_neg,map_one] at m
  simpa only [add_neg_cancel_right] using p.add (m.red (x:=1) padicNorm.one)

#print axioms tn
#print axioms td
#print axioms tp
#print axioms ch
#print axioms invariant
#print axioms next_ne
#print axioms equal_line
#print axioms advance
end
end SigmaWing

/- A sufficiently long interval of maximal slopes has exactly the cubic initial form. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}
open SigmaGlide
variable {A E S : ℚ[X]} {q : ℚ}

lemma take (h : Run L P Q) (ht : t ≠ 0) (e : ∀ b ∈ L, ν b * ν t = 1)
    (p : Top t 1 P F) : T ^ (2*L.length) ∣ F + T^3 := by
  induction h generalizing F with
  | nil => simp
  | @cons b L P S R h _ ih =>
    obtain ⟨nb,q,A,hq,hA,-,rfl,v⟩ := h
    obtain ⟨H,-,rfl,g⟩ := advance ht hq nb (e b List.mem_cons_self) hA p v
    have m := ih (fun x hx => e x (List.mem_cons_of_mem _ hx)) g
    rw [invariant] at m
    have k := tp.pow_left.dvd_of_dvd_mul_right m
    rw [List.length_cons, mul_add,mul_one,pow_add,show H*T^2+T^3=(H+T)*T^2 by ring]
    exact mul_dvd_mul k (dvd_refl _)

lemma locked (h : Run L P Q) (ht : t ≠ 0) (e : ∀ b ∈ L, ν b * ν t = 1)
    (l : max 3 P.natDegree < 2*L.length) : Top t 1 P (T^3) := by
  have m : load t L = 2*L.length := by
    rw [load, List.filter_eq_self.mpr (fun b hb => decide_eq_true (e b hb))]
  obtain ⟨F,f⟩ := h.normalized ht (fun b hb => (e b hb).le)
    (by rw [m]; exact (le_max_right _ _).trans_lt l)
  have d := take h ht e f
  have z : F+T^3 = 0 := by
    by_contra k
    have u := (natDegree_le_of_dvd d k).trans (natDegree_add_le _ _)
    rw [natDegree_pow, natDegree_pow,td] at u
    have v := f.degree
    omega
  have i : F = T^3 := (eq_neg_of_add_eq_zero_left z).trans (ch _)
  rw [i] at f
  exact f

lemma propagate (ht : t ≠ 0) (hq : ν q = 1) (nb : b ≠ 0) (e : ν b * ν t = 1)
    (ha : ν (A.coeff 0) = 1) (u : Top t 1 (A * line q b^2) (T^3))
    (v : Q+1 = (A+1)*phi (line q b)) :
    Top t 1 A T ∧ Top t 1 Q (T^3) := by
  obtain ⟨H,y,k,g⟩ := advance ht hq nb e ha u v
  have r : T = H := mul_right_cancel₀ (pow_ne_zero _ tn)
    ((show T*T^2=T^3 by ring).trans k)
  subst H
  have z := invariant T
  rw [row_zero,zero_mul] at z
  rw [(eq_neg_of_add_eq_zero_left z).trans (ch _)] at g
  exact ⟨y,g⟩

#print axioms take
#print axioms locked
#print axioms propagate
end
end SigmaWing

/- Translation of normalized initial forms to a common simple linear coordinate. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}
open SigmaGlide
variable {A E S : ℚ[X]} {q : ℚ}
open SigmaOar (whole Fine Row)
variable {d N p l : ℕ}

def center (t : ℚ) : ℚ[X] := C t * (X-1)

lemma redC (h : Bits x u) : Red 1 1 (C x) (C u) := by
  intro i
  by_cases z : i = 0
  · simpa [z] using h
  · simp only [coeff_C,z,ite_false,zero_mul,zero_div]
    exact bit_zero (by simp)

lemma redMul (f : Red 1 1 P F) (g : Red 1 1 Q G) : Red 1 1 (P*Q) (F*G) := by
  simpa only [one_mul] using f.mul g

lemma redPow (h : Red 1 1 P F) (k : ℕ) : Red 1 1 (P^k) (F^k) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact (unity 1).red padicNorm.one
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact redMul ih h

lemma redShift : Red 1 1 (X-1) T := by
  have h := (topX (one_ne_zero : (1:ℚ) ≠ 0)).red (x:=1) rfl
  have e := constant 1 (neg_ne_zero.mpr (one_ne_zero : (1:ℚ) ≠ 0))
  rw [padicNorm.neg,padicNorm.one,map_neg,map_one] at e
  rw [sub_eq_add_neg]
  exact h.add (e.red padicNorm.one)

lemma expand {R : Type} [CommRing R] (P Q : R[X]) (S : Finset ℕ) (h : P.support ⊆ S) :
    P.comp Q = ∑ i ∈ S, C (P.coeff i) * Q^i := by
  conv_lhs => rw [P.as_sum_support_C_mul_X_pow]
  rw [Polynomial.sum_comp]
  simp only [mul_comp,C_comp,pow_comp,X_comp]
  apply sum_subset h
  intro i _ hi
  rw [Polynomial.mem_support_iff,not_not] at hi
  rw [hi,map_zero,zero_mul]

lemma translate (h : Red t 1 P F) : Red 1 1 (P.comp (center t)) (F.comp T) := by
  let S := P.support ∪ F.support
  rw [expand P _ S subset_union_left,expand F _ S subset_union_right]
  intro j
  simp only [finsetSum_coeff,one_pow,mul_one,div_one]
  apply Bits.sum
  intro i _
  have u := h i
  rw [div_one] at u
  have v := redMul (redC u) (redPow redShift i) j
  rw [center,mul_pow,← mul_assoc,← map_pow,← map_mul]
  simpa only [one_pow,mul_one,div_one] using v

lemma to_half (h : ν x < 1) : whole (x/2) := by
  have k : ν 2 = 1/2 := by simpa using padicNorm.padicNorm_p (p:=2) (by decide)
  rw [whole,padicNorm.div,k,div_le_one (by norm_num : (0:ℚ)<1/2)]
  exact discrete h

lemma addX (h : Top t 1 A T) (i : ℕ) :
    whole (((A.comp (center t) + X).coeff i)/2) := by
  have r := translate (h.red (x:=1) padicNorm.one)
  have e := (topX (one_ne_zero : (1:ℚ) ≠ 0)).red (x:=1) rfl
  have k := r.add e i
  rw [show T.comp T + X = 0 by rw [T,add_comp,X_comp,one_comp,add_assoc X 1 1,row_zero,add_zero,row_zero],
    coeff_zero,one_pow,mul_one,div_one] at k
  exact to_half (k.zero.mp rfl)

#print axioms redC
#print axioms redMul
#print axioms redPow
#print axioms redShift
#print axioms expand
#print axioms translate
#print axioms to_half
#print axioms addX
end
end SigmaWing

/- Centered interior coordinates and exact control of their degree and two-adic denominators. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B D : ℚ} {U V : (ZMod 2)[X]} {L M : List ℚ}
open SigmaGlide
variable {A E S : ℚ[X]} {q : ℚ}
open SigmaOar (whole Fine Row)
variable {d N p l : ℕ}

def base (t : ℚ) (A : ℚ[X]) := C (1/2 : ℚ) * (A.comp (center t) + X)
def offset (t : ℚ) (P : ℚ[X]) := C (1/2 : ℚ) * (P.comp (center t) - X)

lemma base_eq (t : ℚ) (A : ℚ[X]) : A.comp (center t) = 2 * base t A - X := by
  unfold base
  have e : (2 : ℚ[X]) * C (1/2:ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]; norm_num
  rw [← mul_assoc,e,one_mul,add_sub_cancel_right]

lemma offset_eq (t : ℚ) (P : ℚ[X]) : P.comp (center t) = X + 2 * offset t P := by
  unfold offset
  have e : (2 : ℚ[X]) * C (1/2:ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* ℚ[X]) 2,← map_mul]; norm_num
  rw [← mul_assoc,e,one_mul,add_sub_cancel]

lemma base_ok (h : Top t 1 A T) (i : ℕ) : whole ((base t A).coeff i) := by
  rw [base,coeff_C_mul,one_div,inv_mul_eq_div]
  exact addX h i

lemma offset_ok (h : Top t 1 A T) (i : ℕ) : whole ((offset t A).coeff i) := by
  have x : whole ((X : ℚ[X]).coeff i) := by
    rw [coeff_X]
    split
    · exact whole.one
    · exact whole.zero
  have e := (addX h i).sub x
  rw [offset,coeff_C_mul,coeff_sub]
  rw [coeff_add] at e
  convert e using 1
  ring

lemma center_deg (h : t ≠ 0) : (center t).natDegree = 1 := by
  rw [center,natDegree_C_mul h]
  simpa only [map_one] using natDegree_X_sub_C (1:ℚ)

lemma base_deg (h : t ≠ 0) (m : A.natDegree ≤ d) (p : 1 ≤ d) :
    (base t A).natDegree ≤ d := by
  rw [base,natDegree_C_mul (by norm_num : (1/2:ℚ) ≠ 0)]
  apply natDegree_add_le_of_degree_le
  · rw [natDegree_comp,center_deg h,mul_one]; exact m
  · rw [natDegree_X]; exact p

lemma offset_deg (h : t ≠ 0) (m : b ≠ 0) :
    (offset t (line q b)).natDegree ≤ 1 := by
  rw [offset,natDegree_C_mul (by norm_num : (1/2:ℚ) ≠ 0)]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · rw [natDegree_comp,center_deg h,mul_one,line_deg _ m]
  · rw [natDegree_X]

lemma at_prime (P : ℚ[X]) (t : ℚ) : (P.comp (center t)).eval 1 = P.coeff 0 := by
  rw [eval_comp,coeff_zero_eq_eval_zero]
  simp [center]

#print axioms base_eq
#print axioms offset_eq
#print axioms base_ok
#print axioms offset_ok
#print axioms center_deg
#print axioms base_deg
#print axioms offset_deg
#print axioms at_prime
end
end SigmaWing

/- After centering at the cubic, the cofactor update is strictly triangular modulo two away from the diagonal. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
variable {a b c d e f g x y z t r s m : ℚ} {i j k n : ℕ} {P Q R : ℚ[X]} {F G H : (ZMod 2)[X]} {u v w : ZMod 2}
local notation "ν" => padicNorm 2
variable {B U V : ℚ[X]} {L M : List ℚ}
open SigmaGlide
variable {A E S : ℚ[X]} {q : ℚ}
open SigmaOar (whole Fine Row)
variable {d N p l : ℕ}

def remainder (A U B V : ℚ[X]) : ℚ[X] :=
  (2*A-X)*U*(X+U)+U*(A+U)-(2*B-X)*V*(X+V)

def Move (A U B V : ℚ[X]) : Prop :=
  U.natDegree ≤ 1 ∧ B * X^2 =
    A*X^2 + A*X + A + U*X + U + 2 * remainder A U B V

lemma move_of (h : (2*B-X)*(X+2*V)^2+1 = (2*A-X+1)*phi (X+2*U))
    (k : U.natDegree ≤ 1) : Move A U B V := by
  refine ⟨k, ?_⟩
  apply mul_left_cancel₀ (by norm_num : (2 : ℚ[X]) ≠ 0)
  unfold phi at h
  unfold remainder
  linear_combination h

lemma centered (h : B*Q^2 + 1 = (A+1)*phi (line q b)) (m : b ≠ 0) (ht : t ≠ 0) :
    Move (base t A) (offset t (line q b)) (base t B) (offset t Q) := by
  apply move_of _ (offset_deg ht m)
  have g := congrArg (fun P : ℚ[X] => P.comp (center t)) h
  simp only [phi,add_comp,mul_comp,pow_comp,one_comp] at g
  rw [base_eq t B,offset_eq t Q,base_eq t A,offset_eq t (line q b)] at g
  exact g

lemma Move.low (h : Move A U B V) :
    U.coeff 0 = -A.coeff 0 - 2*(remainder A U B V).coeff 0 ∧
    U.coeff 1 = -A.coeff 1 +
      2*((remainder A U B V).coeff 0 - (remainder A U B V).coeff 1) := by
  have g := congrArg (fun P : ℚ[X] => P.coeff 0) h.2
  have e := congrArg (fun P : ℚ[X] => P.coeff (0+1)) h.2
  simp only [two_mul,coeff_add,coeff_mul_X_zero,coeff_mul_X,coeff_mul_X_pow',
    show ¬2 ≤ 0 by decide, show ¬2 ≤ 0+1 by decide,ite_false] at g e
  constructor <;> linarith

def adjust (P : ℚ[X]) (k : ℕ) :=
  if k = 0 then P.coeff 2 + P.coeff 0 - P.coeff 1 else P.coeff (k+2)

lemma Move.high (h : Move A U B V) (k : ℕ) :
    B.coeff k - A.coeff k = A.coeff (k+2) + (if k = 0 then 0 else A.coeff (k+1)) +
      2 * adjust (remainder A U B V) k := by
  have g := congrArg (fun P : ℚ[X] => P.coeff (k+2)) h.2
  simp only [two_mul,coeff_add,coeff_mul_X_pow,coeff_mul_X,
    coeff_eq_zero_of_natDegree_lt (show U.natDegree < k+2 by have := h.1; omega)] at g
  unfold adjust
  by_cases z : k = 0
  · subst k
    simp only [ite_true,Nat.zero_add] at g ⊢
    linarith [h.low.2]
  · have w := coeff_eq_zero_of_natDegree_lt (show U.natDegree < k+1 by have := h.1; omega)
    rw [w] at g
    simp only [z,ite_false]
    linarith

#print axioms move_of
#print axioms centered
#print axioms Move.low
#print axioms Move.high
end
end SigmaWing

/- Regularity at an arbitrary stride, on all arithmetic subintervals of a finite interval. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaOar (whole Fine Row diff)
variable {d n p k i j m l r D N : ℕ} {f g e : Row} {a : ℚ} {A B U V : ℕ → ℚ[X]}

def reg (d n p : ℕ) (f : Row) :=
  ∀ r k : ℕ, (∀ i < k, r+p*i < n) → Fine d k (fun i => f (r+p*i))

lemma reg.start (h : ∀ i < n, whole (f i)) : reg 0 n p f :=
  fun _ _ u i hi => h _ (u i hi)

lemma reg.const (h : whole a) : reg d n p (fun _ => a) :=
  fun _ _ _ => SigmaOar.const _ h

lemma reg.zero : reg d n p (fun _ => 0) := reg.const whole.zero

lemma reg.congr (h : reg d n p f) (e : ∀ i < n, f i = g i) : reg d n p g :=
  fun r k u => (h r k u).congr (fun i hi => e _ (u i hi))

lemma reg.cut (h : reg d n p f) (t : m ≤ n) : reg d m p f :=
  fun r k u => h r k (fun i hi => (u i hi).trans_le t)

lemma reg.shift (h : reg d n p f) (j : ℕ) :
    reg d (n-j) p (fun i => f (i+j)) := by
  intro r k u
  have t := h (r+j) k (by intro i hi; have := u i hi; omega)
  exact t.congr (by intro i _; rw [show r+j+p*i=r+p*i+j by omega])

lemma reg.add (h : reg d n p f) (u : reg d n p g) : reg d n p (fun i => f i+g i) :=
  fun r k t => (h r k t).add (u r k t)

lemma reg.neg (h : reg d n p f) : reg d n p (fun i => -f i) :=
  fun r k t => (h r k t).neg

lemma reg.sub (h : reg d n p f) (u : reg d n p g) : reg d n p (fun i => f i-g i) :=
  fun r k t => (h r k t).sub (u r k t)

lemma reg.mul (h : reg d n p f) (u : reg d n p g) : reg d n p (fun i => f i*g i) :=
  fun r k t => (h r k t).mul (u r k t)

lemma reg.twice (h : reg d n p f) : reg (d+1) n p (fun i => 2*f i) :=
  fun r k t => (h r k t).twice

lemma reg.sum {α : Type} {s : Finset α} {f : ℕ → α → ℚ}
    (h : ∀ j ∈ s, reg d n p (fun i => f i j)) : reg d n p (fun i => ∑ j ∈ s, f i j) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact reg.zero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def jump (m : ℕ) (f : Row) := fun i => (f (i+m)-f i)/2

lemma reg.lift (h : reg d n p f) (v : reg d (n-p) p (jump p f)) : reg (d+1) n p f := by
  intro r k u
  refine ⟨(h r k u).all, ?_⟩
  have t := v r (k-1) (by
    intro i hi
    have b := u (i+1) (by omega)
    rw [Nat.mul_succ] at b
    omega)
  apply t.congr
  intro i _
  simp only [diff,jump,Nat.mul_succ,add_assoc]

#print axioms reg.start
#print axioms reg.const
#print axioms reg.zero
#print axioms reg.congr
#print axioms reg.cut
#print axioms reg.shift
#print axioms reg.add
#print axioms reg.neg
#print axioms reg.sub
#print axioms reg.mul
#print axioms reg.twice
#print axioms reg.sum
#print axioms reg.lift
end
end SigmaWing

/- Doubling the stride turns the upper triangular part of the recurrence into a sum of known half-differences. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaOar (whole Fine Row diff)
variable {d n p k i j m l r D N : ℕ} {f g e : Row} {a : ℚ} {A B U V : ℕ → ℚ[X]}

lemma telescoping (f : Row) (i m : ℕ) :
    ∑ j ∈ range m, (f (i+j+1)-f (i+j)) = f (i+m)-f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,show i+(m+1)=i+m+1 by omega]; ring

lemma jump_eq (h : ∀ i < n-1, f (i+1)-f i = g i + 2*e i) (hi : i < n-2*m) :
    jump (2*m) f i = f (i+m) - f i +
      ∑ j ∈ range m, (jump m g (i+j) + (e (i+j+m) - e (i+j))) := by
  have s : ∀ j ∈ range m, jump m g (i+j) + (e (i+j+m) - e (i+j)) =
      jump m f (i+j+1)-jump m f (i+j) := by
    intro j hj
    have u := mem_range.mp hj
    have a := h (i+j) (by omega)
    have b := h (i+j+m) (by omega)
    unfold jump
    rw [show i+j+1+m=i+j+m+1 by omega]
    linarith
  rw [sum_congr rfl s,telescoping]
  unfold jump
  rw [show i+2*m=i+m+m by omega]
  ring

lemma double (a : reg d n p f) (b : reg d (n-1-m) p (jump m g))
    (c : reg d (n-1) p e) (h : ∀ i < n-1, f (i+1)-f i = g i + 2*e i) :
    reg d (n-2*m) p (jump (2*m) f) := by
  have y : reg d (n-2*m) p (fun i => ∑ j ∈ range m,
      (jump m g (i+j) + (e (i+j+m)-e (i+j)))) := by
    apply reg.sum
    intro j hj
    have u := mem_range.mp hj
    exact ((b.shift j).cut (by omega)).add
      ((((c.shift m).shift j).cut (by omega)).sub ((c.shift j).cut (by omega)))
  exact ((((a.shift m).cut (by omega)).sub (a.cut (by omega))).add y).congr
    (fun i hi => (jump_eq h hi).symm)

lemma jump_add (a : reg d n p (jump m f)) (b : reg d n p (jump m g)) :
    reg d n p (jump m (fun i => f i + g i)) := by
  apply (a.add b).congr
  intro i _
  unfold jump
  ring

#print axioms telescoping
#print axioms jump_eq
#print axioms double
#print axioms jump_add
end
end SigmaWing

/- Coefficientwise regularity for polynomial operations and evaluation. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaOar (whole Fine Row diff)
variable {d n p k i j m l r D N : ℕ} {f g e : Row} {a : ℚ} {A B U V : ℕ → ℚ[X]}

def regP (d n p : ℕ) (A : ℕ → ℚ[X]) := ∀ k, reg d n p (fun i => (A i).coeff k)

lemma regP.cut (h : regP d n p A) (e : m ≤ n) : regP d m p A :=
  fun k => (h k).cut e

lemma regP.shift (h : regP d n p A) (l : ℕ) :
    regP d (n-l) p (fun i => A (i+l)) := fun k => (h k).shift l

lemma regP.add (h : regP d n p A) (g : regP d n p U) : regP d n p (fun i => A i + U i) :=
  fun k => ((h k).add (g k)).congr fun _ _ => (coeff_add _ _ _).symm

lemma regP.sub (h : regP d n p A) (g : regP d n p U) : regP d n p (fun i => A i - U i) :=
  fun k => ((h k).sub (g k)).congr fun _ _ => (coeff_sub _ _ _).symm

lemma regP.mul (h : regP d n p A) (g : regP d n p U) : regP d n p (fun i => A i * U i) := by
  intro k
  simp only [coeff_mul]
  apply reg.sum
  exact fun v _ => (h v.1).mul (g v.2)

lemma regP.two (h : regP d n p A) : regP d n p (fun i => 2*A i) := by
  simp only [two_mul]
  exact h.add h

lemma regP.var : regP d n p (fun _ => X) := by
  intro k
  apply reg.const
  rw [coeff_X]
  split
  · exact whole.one
  · exact whole.zero

lemma regP.err (h : regP d n p A) (g : regP d n p U)
    (a : regP d n p B) (u : regP d n p V) :
    regP d n p (fun i => remainder (A i) (U i) (B i) (V i)) :=
  ((((h.two.sub regP.var).mul g).mul (regP.var.add g)).add (g.mul (h.add g))).sub
    (((a.two.sub regP.var).mul u).mul (regP.var.add u))

lemma regP.adj (h : regP d n p A) (k : ℕ) :
    reg d n p (fun i => adjust (A i) k) := by
  by_cases e : k = 0
  · simp only [adjust,e,ite_true]
    exact ((h 2).add (h 0)).sub (h 1)
  · simp only [adjust,e,ite_false]
    exact h (k+2)

lemma regP.value (h : regP d n p A) (b : ∀ i < n, (A i).natDegree ≤ D) :
    reg d n p (fun i => (A i).eval 1) := by
  have s : reg d n p (fun i => ∑ j ∈ range (D+1), (A i).coeff j) :=
    reg.sum fun j _ => h j
  apply s.congr
  intro i l
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (b i l))]
  simp

#print axioms regP.cut
#print axioms regP.shift
#print axioms regP.add
#print axioms regP.sub
#print axioms regP.mul
#print axioms regP.two
#print axioms regP.var
#print axioms regP.err
#print axioms regP.adj
#print axioms regP.value
end
end SigmaWing

/- Ascending the order of regularity simultaneously in every coefficient. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaOar (whole Fine Row diff)
variable {d n p k i j m l r D N : ℕ} {f g e : Row} {a : ℚ} {A B U V : ℕ → ℚ[X]}

structure Chart (D n : ℕ) (A U : ℕ → ℚ[X]) : Prop where
  deg : ∀ i < n, (A i).natDegree ≤ D
  units : ∀ i < n, ∀ j, whole ((A i).coeff j) ∧ whole ((U i).coeff j)
  rule : ∀ i < n-1, Move (A i) (U i) (A (i+1)) (U (i+1))

def err (A U : ℕ → ℚ[X]) (i : ℕ) := remainder (A i) (U i) (A (i+1)) (U (i+1))

lemma Chart.cut (h : Chart D n A U) (l : m ≤ n) : Chart D m A U :=
  ⟨fun i a => h.deg i (a.trans_le l),fun i a => h.units i (a.trans_le l),
    fun i a => h.rule i (a.trans_le (Nat.sub_le_sub_right l 1))⟩

lemma Chart.higher (h : Chart D n A U) (g : regP d n p A)
    (e : regP d (n-1) p (err A U)) (z : D < k+j) :
    reg d (n-2^j) p (jump (2^j) (fun i => (A i).coeff k)) := by
  induction j generalizing k with
  | zero =>
    apply reg.zero.congr
    intro i l
    dsimp only [jump]
    have a := h.deg i (by omega)
    have b := h.deg (i+2^0) (by omega)
    rw [coeff_eq_zero_of_natDegree_lt (a.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (b.trans_lt (by omega))]
    norm_num
  | succ j ih =>
    rw [pow_succ']
    let L : Row := fun i => if k = 0 then 0 else (A i).coeff (k+1)
    have v : reg d (n-1-2^j) p (jump (2^j) L) := by
      by_cases a : k = 0
      · exact reg.zero.congr fun i _ => by simp [jump,L,a]
      · simp only [L,a,ite_false]
        exact (ih (k:=k+1) (by omega)).cut (by omega)
    have u := (ih (k:=k+2) (by omega)).cut (show n-1-2^j ≤ n-2^j by omega)
    exact double (g k) (jump_add u v) (e.adj k) (fun i hi => (h.rule i hi).high k)

def stepSize (D : ℕ) := 2^(D+1)

lemma Chart.improve (h : Chart D n A U) (g : regP d n (stepSize D) A)
    (e : regP d (n-1) (stepSize D) (err A U)) : regP (d+1) n (stepSize D) A :=
  fun k => (g k).lift (h.higher g e (by omega : D < k+(D+1)))

lemma Chart.recover (h : Chart D n A U) (g : regP (d+1) n p A)
    (e : regP d (n-1) p (err A U)) : regP (d+1) (n-1) p U := by
  intro k
  have z := g.cut (Nat.sub_le n 1)
  match k with
  | 0 => exact ((z 0).neg.sub (e 0).twice).congr fun i a => (h.rule i a).low.1.symm
  | 1 => exact ((z 1).neg.add ((e 0).sub (e 1)).twice).congr fun i a => (h.rule i a).low.2.symm
  | k+2 =>
    exact reg.zero.congr fun i a => (coeff_eq_zero_of_natDegree_lt
      (show (U i).natDegree < k+2 by have := (h.rule i a).1; omega)).symm

theorem Chart.smooth (h : Chart D n A U) (l : m+d ≤ n) :
    regP d m (stepSize D) A ∧ regP d m (stepSize D) U := by
  induction d generalizing m with
  | zero =>
    exact ⟨fun k => reg.start fun i a => (h.units i (by omega) k).1,
      fun k => reg.start fun i a => (h.units i (by omega) k).2⟩
  | succ d ih =>
    obtain ⟨a,u⟩ := ih (m:=m+1) (by omega)
    have r := h.cut (show m+1 ≤ n by omega)
    have e := (a.cut (Nat.sub_le _ 1)).err (u.cut (Nat.sub_le _ 1)) (a.shift 1) (u.shift 1)
    have s := r.improve a e
    exact ⟨s.cut (by omega),r.recover s e⟩

#print axioms Chart.cut
#print axioms Chart.higher
#print axioms Chart.improve
#print axioms Chart.recover
#print axioms Chart.smooth
end
end SigmaWing

/- Recovering a finite table at twice the stride and excluding the resulting translated prime cycle. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset
open scoped Classical
open SigmaOar (whole Fine Row diff)
variable {d n p k i j m l r D N : ℕ} {f g e : Row} {a : ℚ} {A B U V : ℕ → ℚ[X]}
open SigmaRecurrencePure (Table horizon expand_degree)
open SigmaOar (Solid fit co fit_eval)
variable {a₀ q₀ : ℕ → ℕ}

lemma reg.table (h : reg (2*d) n p (fun i => (a₀ i:ℚ)))
    (t : ∀ i < n, a₀ i < 2^d) (e : horizon 0 d (2*p) < n) :
    ∃ G, Table d (2*p) 0 a₀ G := by
  let f (r i : ℕ) : ℚ := (a₀ (r+p*i):ℚ)
  let z := 2*(2*p)+3*d+1
  refine ⟨fun r => fit (f r) d 0,fun r => expand_degree d (co (f r) 0),?_⟩
  intro r hr j hj
  have g : ∀ i < 2*z+1, r+p*i < n := by
    intro i l
    have v : p*i ≤ 2*p*z := by
      rw [mul_comm 2 p,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have m : 2*p+2*p*z < n := by simpa only [horizon,Nat.zero_add,z] using e
    omega
  have u : Solid (f r) := fun i => ⟨a₀ (r+p*i),by simp [f]⟩
  have v : ∀ i < 2*z+1, |f r i| < 2^d := by
    intro i l
    unfold f
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast t _ (g i l)
  have w : Fine (2*d) (2*z+1) (f r) := h r _ g
  have y := fit_eval (d:=d) (i:=0) (j:=j) (f:=f r) (n:=2*z+1)
    (fun _ l => SigmaOar.zero w u v l) (by unfold z; omega)
  simpa only [f,Nat.zero_add, mul_left_comm p 2 j,mul_assoc] using y

theorem exclude (hp : 0 < p) (a : reg (2*d) n p (fun i => (a₀ i:ℚ)))
    (q : reg (2*d) n p (fun i => (q₀ i:ℚ)))
    (t : ∀ i < n, a₀ i < 2^d ∧ q₀ i < 2^d)
    (w : ∀ i < n, (a₀ i).Prime ∧ (q₀ i).Prime)
    (s : ∀ i < n-1, a₀ (i+1)*q₀ (i+1)^2+1=(a₀ i+1)*(q₀ i^2+q₀ i+1)) :
    n ≤ horizon 0 d (2*p) := by
  by_contra! l
  obtain ⟨R,h⟩ := a.table (fun i k => (t i k).1) l
  obtain ⟨S,y⟩ := q.table (fun i k => (t i k).2) l
  have c (i : ℕ) (v : i < 2*p) :
      SigmaTranslatedPrimePure.Large (2*p) (R i) ∧ SigmaTranslatedPrimePure.Large (2*p) (S i) :=
    ⟨h.big (fun j r => ⟨(w j (r.trans_lt l)).1,(w j (r.trans_lt l)).1.one_lt⟩) v.le,
      y.big (fun j r => ⟨(w j (r.trans_lt l)).2,(w j (r.trans_lt l)).2.one_lt⟩) v.le⟩
  have u := fun j r => h.rule y (fun i b => s i (by omega)) (i:=j) r
  have e : 0 < 2*p := by omega
  exact SigmaTranslatedPrimePure.impossible
    ⟨e,c,u,h.back y,SigmaRecurrencePure.active e c u (h.back y)⟩

#print axioms reg.table
#print axioms exclude
end
end SigmaWing

/- Prime pairs and their rational polynomial lifts along an actual interval. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset SigmaGlide
open scoped Classical
open SigmaOar (whole Fine Row)
open SigmaRecurrencePure (horizon)
local notation "ν" => padicNorm 2
variable {d n p k i j m l r D N : ℕ} {q a : ℕ → ℕ} {b : Row} {t : ℚ} {P A : ℕ → ℚ[X]}

structure Path (D d n : ℕ) (A P : ℕ → ℚ[X]) (b : Row) (a q : ℕ → ℕ) : Prop where
  deg : (P 0).natDegree ≤ D
  real : ∀ i < n, (A i).coeff 0 = (a i:ℚ)
  primes : ∀ i < n, (a i).Prime ∧ (q i).Prime
  size : ∀ i < n, a i < 2^d ∧ q i < 2^d
  nz : ∀ i < n, b i ≠ 0
  loc : ∀ i < n, ν (q i) = 1 ∧ ν ((A i).coeff 0) = 1 ∧ ν ((A i).coeff 0+1) = 1/2
  at_i : ∀ i < n, P i = A i * line (q i) (b i)^2
  succ : ∀ i < n, P (i+1)+1 = (A i+1)*phi (line (q i) (b i))

lemma Path.rule (h : Path D d n A P b a q) (u : i < n-1) :
    a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1) := by
  have e := congrArg (Polynomial.eval 0) (h.succ i (by omega))
  rw [h.at_i _ (by omega)] at e
  have g (j : ℕ) : (line (q j) (b j)).eval 0 = (q j:ℚ) := by simp [line]
  simp only [phi,eval_mul,eval_pow,eval_add,eval_one,g,← coeff_zero_eq_eval_zero,
    h.real i (by omega),h.real (i+1) (by omega)] at e
  exact_mod_cast e

lemma Path.step (h : Path D d n A P b a q) (u : i < n) : Step (b i) (P i) (P (i+1)) :=
  ⟨h.nz i u,q i,A i,(h.loc i u).1,(h.loc i u).2.1,(h.loc i u).2.2,h.at_i i u,h.succ i u⟩

lemma Path.degree (h : Path D d n A P b a q) (u : i ≤ n) : (P i).natDegree ≤ D := by
  induction i with
  | zero => exact h.deg
  | succ j ih => exact (h.step (i:=j) (by omega)).degree.1.trans (ih (by omega))

lemma Path.reduce (h : Path D d n A P b a q) (u : i < n) : (A i).natDegree ≤ D := by
  apply le_trans _ (h.degree u.le)
  apply natDegree_le_of_dvd
  · rw [h.at_i _ u]; exact dvd_mul_right _ _
  · intro e
    have g := (h.step u).odd
    rw [e,coeff_zero,padicNorm.zero] at g
    exact zero_ne_one g

lemma Path.window (h : Path D d n A P b a q) (u : r+m ≤ n) :
    Path D d m (fun i => A (r+i)) (fun i => P (r+i))
      (fun i => b (r+i)) (fun i => a (r+i)) (fun i => q (r+i)) :=
  ⟨h.degree (by omega), fun i hi => h.real _ (by omega), fun i hi => h.primes _ (by omega),
    fun i hi => h.size _ (by omega),fun i hi => h.nz _ (by omega),
    fun i hi => h.loc _ (by omega),fun i hi => h.at_i _ (by omega),
    fun i hi => h.succ (r+i) (by omega)⟩

lemma Path.run (h : Path D d n A P b a q) (u : r+m ≤ n) :
    Run ((List.range' r m).map b) (P r) (P (r+m)) := by
  induction m generalizing r with
  | zero => simpa using Run.nil (P r)
  | succ m ih =>
    rw [List.range'_succ,List.map_cons,show r+(m+1) = r+1+m by omega]
    exact Run.cons (h.step (by omega)) (ih (by omega))

#print axioms Path.rule
#print axioms Path.step
#print axioms Path.degree
#print axioms Path.reduce
#print axioms Path.window
#print axioms Path.run
end
end SigmaWing

/- Every long interval of equal-norm slopes admits the regular centered coordinates. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset SigmaGlide
open scoped Classical
open SigmaOar (whole Fine Row)
open SigmaRecurrencePure (horizon)
local notation "ν" => padicNorm 2
variable {d n p k i j m l r D N : ℕ} {q a : ℕ → ℕ} {b : Row} {t : ℚ} {P A : ℕ → ℚ[X]}

def body (t : ℚ) (A : ℕ → ℚ[X]) (i : ℕ) := base t (A i)
def direction (t : ℚ) (q : ℕ → ℕ) (b : Row) (i : ℕ) := offset t (line (q i) (b i))

lemma Path.first (h : Path D d n A P b a q) (ht : t ≠ 0) (v : ∀ i < n, ν (b i) * ν t = 1)
    (l : max 3 D < 2*n) : Top t 1 (P 0) (T^3) := by
  have c := h.run (r:=0) (m:=n) (by omega)
  apply locked c ht
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact v _ (by have := List.mem_range'_1.mp hj; omega)
  · rw [List.length_map,List.length_range']
    have := h.deg
    omega

lemma Path.cubic (h : Path D d n A P b a q) (ht : t ≠ 0) (v : ∀ i < n, ν (b i) * ν t = 1)
    (l : max 3 D < 2*n) (hi : i < n) :
    Top t 1 (A i) T ∧ Top t 1 (P (i+1)) (T^3) := by
  induction i with
  | zero =>
    have e := h.first ht v l
    rw [h.at_i _ hi] at e
    exact propagate ht (h.loc _ hi).1 (h.nz _ hi) (v _ hi) (h.loc _ hi).2.1 e (h.succ _ hi)
  | succ i ih =>
    have e := (ih (by omega)).2
    rw [h.at_i _ hi] at e
    exact propagate ht (h.loc _ hi).1 (h.nz _ hi) (v _ hi) (h.loc _ hi).2.1 e (h.succ _ hi)

lemma Path.chart (h : Path D d n A P b a q) (ht : t ≠ 0) (v : ∀ i < n, ν (b i) * ν t = 1)
    (l : max 3 D < 2*n) (z : 1 ≤ D) :
    Chart D n (body t A) (direction t q b) := by
  refine ⟨fun i hi => base_deg ht (h.reduce hi) z, ?_, ?_⟩
  · intro i hi k
    exact ⟨base_ok (h.cubic ht v l hi).1 k,
      offset_ok (equal_line ht (h.loc _ hi).1 (h.nz _ hi) (v _ hi)) k⟩
  · intro i hi
    have u := h.succ i (by omega)
    rw [h.at_i _ (by omega)] at u
    exact centered u (h.nz _ (by omega)) ht

lemma at_body (h : Path D d n A P b a q) (hi : i < n) :
    2 * (body t A i).eval 1 - 1 = a i := by
  have z := at_prime (A i) t
  rw [h.real _ hi,base_eq,eval_sub,eval_mul,eval_ofNat,eval_X] at z
  exact z

lemma at_direction (q : ℕ → ℕ) (b : Row) (t : ℚ) (i : ℕ) :
    1 + 2 * (direction t q b i).eval 1 = q i := by
  have z := at_prime (line (q i) (b i)) t
  rw [offset_eq,eval_add,eval_mul,eval_ofNat,eval_X] at z
  simpa only [direction,line,coeff_add,coeff_C_zero,coeff_mul_X_zero,add_zero] using z

#print axioms Path.first
#print axioms Path.cubic
#print axioms Path.chart
#print axioms at_body
#print axioms at_direction
end
end SigmaWing

/- A uniform bound, linear in the bit length, on any constant-norm interval. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset SigmaGlide
open scoped Classical
open SigmaOar (whole Fine Row)
open SigmaRecurrencePure (horizon)
local notation "ν" => padicNorm 2
variable {d n p k i j m l r D N : ℕ} {q a : ℕ → ℕ} {b : Row} {t : ℚ} {P A : ℕ → ℚ[X]}

def limit (D d : ℕ) := max 3 D + 2*d + horizon 0 d (2 * stepSize D)

theorem Path.flat (h : Path D d n A P b a q) (ht : t ≠ 0)
    (v : ∀ i < n, ν (b i) * ν t = 1) : n ≤ limit D d := by
  by_contra! u
  unfold limit at u
  have n0 : 0 < n := by omega
  have z : 1 ≤ D := by have := (h.step n0).degree.2.trans h.deg; omega
  have c := h.chart ht v (by omega) z
  let m := n - 2*d
  have r : m ≤ n := Nat.sub_le _ _
  obtain ⟨s,w⟩ := c.smooth (d:=2*d) (m:=m) (by unfold m; omega)
  have e := s.value (fun i hi => c.deg i (hi.trans_le r))
  have f := w.value (D:=1) (fun i hi => offset_deg ht (h.nz i (hi.trans_le r)))
  have a0 : reg (2*d) m (stepSize D) (fun i => (a i:ℚ)) :=
    (((reg.const (whole.num 2)).mul e).sub (reg.const whole.one)).congr
      (fun _ y => at_body h (y.trans_le r))
  have q0 : reg (2*d) m (stepSize D) (fun i => (q i:ℚ)) :=
    ((reg.const whole.one).add ((reg.const (whole.num 2)).mul f)).congr
      (fun i _ => at_direction q b t i)
  have g := exclude (by unfold stepSize; positivity : 0 < stepSize D) a0 q0
    (fun i hi => h.size _ (hi.trans_le r)) (fun i hi => h.primes _ (hi.trans_le r))
    (fun i hi => h.rule (by omega))
  unfold m at g
  omega

def toll (b : Row) (x : ℚ) (r m : ℕ) :=
  (fewer (ν x) ((List.range' r m).map b)).length

lemma toll_add (b : Row) (x : ℚ) (r m k : ℕ) :
    toll b x r (m+k) = toll b x r m + toll b x (r+m) k := by
  unfold toll fewer
  rw [← List.range'_append_1,List.map_append,List.filter_append,List.length_append]

lemma Path.pay (h : Path D d n A P b a q) (x : ℚ) (nx : x ≠ 0)
    (hi : ∀ i < n, ν (b i) ≤ ν x) (w : r + (limit D d + 1) ≤ n) :
    0 < toll b x r (limit D d + 1) := by
  by_contra! e
  have u := h.window w
  have v : ∀ i < limit D d+1, ν (b (r+i)) * ν (rad x) = 1 := by
    intro i l
    rcases (hi (r+i) (by omega)).eq_or_lt with a|a
    · rw [a,rad_eq nx]
    · have m : b (r+i) ∈ fewer (ν x) ((List.range' r (limit D d+1)).map b) :=
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨r+i,List.mem_range'_1.mpr (by omega),rfl⟩,
          decide_eq_true a⟩
      exact False.elim ((List.ne_nil_of_mem m) (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)))
  have d0 := u.flat (rad_ne nx) v
  omega

#print axioms Path.flat
#print axioms toll_add
#print axioms Path.pay
end
end SigmaWing

/- Every block longer than the flat limit must spend one of the D minus two exceptions. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset SigmaGlide
open scoped Classical
open SigmaOar (whole Fine Row)
open SigmaRecurrencePure (horizon)
local notation "ν" => padicNorm 2
variable {d n p k i j m l r D N : ℕ} {q a : ℕ → ℕ} {b : Row} {t : ℚ} {P A : ℕ → ℚ[X]}

lemma Path.many (h : Path D d n A P b a q) (x : ℚ) (nx : x ≠ 0)
    (hi : ∀ i < n, ν (b i) ≤ ν x) (w : r + k*(limit D d+1) ≤ n) :
    k ≤ toll b x r (n-r) := by
  induction k generalizing r with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have z : r+(limit D d+1) ≤ n := by rw [Nat.succ_mul] at w; omega
    have e := h.pay x nx hi z
    have v := ih (r:=r+(limit D d+1)) (by rw [Nat.succ_mul] at w; omega)
    rw [show n-r=(limit D d+1)+(n-(r+(limit D d+1))) by omega,toll_add]
    omega

def budget (D d : ℕ) := (D-1)*(limit D d+1)

theorem Path.length (h : Path D d n A P b a q) (hn : 0 < n) : n < budget D d := by
  have u := h.run (r:=0) (m:=n) (by omega)
  obtain ⟨x,hx,v,g⟩ := u.slopes (by
    intro y
    have z := congrArg List.length y
    rw [List.length_map,List.length_range',List.length_nil] at z
    omega)
  have w : ∀ i < n, ν (b i) ≤ ν x := fun i hi =>
    v _ (List.mem_map.mpr ⟨i,List.mem_range'_1.mpr (by omega),rfl⟩)
  by_contra! z
  unfold budget at z
  have c := h.many x (u.nonzero _ hx) w (r:=0) (k:=D-1) (by omega)
  rw [Nat.sub_zero] at c
  change toll b x 0 n + 2 ≤ (P 0).natDegree at g
  have := h.deg
  omega

def rate (D : ℕ) := budget D 1

lemma budget_linear (D d : ℕ) : budget D d ≤ rate D * (d+1) := by
  unfold rate budget
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  unfold limit horizon
  nlinarith [Nat.zero_le ((2 * stepSize D) * (2 * stepSize D) * d),
    Nat.zero_le (max 3 D * d), Nat.zero_le (stepSize D * d)]

theorem Path.logarithmic (h : Path D d n A P b a q) : n ≤ rate D * (d+1) := by
  by_cases u : 0 < n
  · exact (h.length u).le.trans (budget_linear _ _)
  · exact (Nat.eq_zero_of_not_pos u).le.trans (Nat.zero_le _)

#print axioms Path.many
#print axioms Path.length
#print axioms budget_linear
#print axioms Path.logarithmic
end
end SigmaWing

/- A direct logarithmic length theorem for polynomial prime-square trajectories over the rationals. -/

namespace SigmaWing
noncomputable section
open Polynomial Finset SigmaGlide
open scoped Classical
open SigmaOar (whole Fine Row)
open SigmaRecurrencePure (horizon)
local notation "ν" => padicNorm 2
variable {d n p k i j m l r D N : ℕ} {q a : ℕ → ℕ} {b : Row} {t : ℚ} {P A : ℕ → ℚ[X]}

lemma odd_val (h : i % 2 = 1) : ν i = 1 :=
  (padicNorm.nat_eq_one_iff _).mpr (by omega)

lemma one_mod_four (h : i % 4 = 1) : ν (i:ℚ) = 1 ∧ ν ((i:ℚ)+1) = 1/2 := by
  have e : i+1 = 2*(2*(i/4)+1) := by omega
  have k : ν 2 = 1/2 := by simpa using padicNorm.padicNorm_p (p:=2) (by decide)
  refine ⟨odd_val (by omega),?_⟩
  rw [← Nat.cast_succ,Nat.succ_eq_add_one,e,Nat.cast_mul,padicNorm.mul,odd_val (by omega : (2*(i/4)+1)%2=1),
    mul_one,Nat.cast_ofNat,k]

lemma realize
    (deg : (A 0).natDegree + 2 ≤ D)
    (data : ∀ i < n, (A i).coeff 0 = a i ∧ (a i).Prime ∧ (q i).Prime ∧
      a i % 4 = 1 ∧ q i ≠ 2 ∧ b i ≠ 0 ∧ a i < 2^d ∧ q i < 2^d)
    (eqn : ∀ i < n-1, A (i+1) * line (q (i+1)) (b (i+1)) ^ 2 + 1 =
      (A i+1)*phi (line (q i) (b i))) (hn : 0 < n) :
    ∃ P, Path D d n A P b a q := by
  have nz (i : ℕ) (hi : i < n) := (data i hi).2.2.2.2.2.1
  let P (i : ℕ) := if i < n then A i * line (q i) (b i)^2 else
    (A (i-1)+1)*phi (line (q (i-1)) (b (i-1)))-1
  have s (i : ℕ) (hi : i < n) : P i = A i * line (q i) (b i)^2 := by simp [P,hi]
  refine ⟨P,?_,fun i hi => (data i hi).1,
    fun i hi => ⟨(data i hi).2.1,(data i hi).2.2.1⟩,
    fun i hi => (data i hi).2.2.2.2.2.2,nz,?_,s,?_⟩
  · rw [s _ hn]
    apply natDegree_mul_le.trans
    rw [natDegree_pow,line_deg _ (nz 0 hn),mul_one]
    exact deg
  · intro i hi
    obtain ⟨e,_,g,h,w,_⟩ := data i hi
    rw [e]
    exact ⟨odd_val (g.eq_two_or_odd.resolve_left w),one_mod_four h⟩
  · intro i hi
    by_cases v : i+1 < n
    · rw [s _ v]
      exact eqn _ (by omega)
    · simp [P,v]

theorem logarithmic
    (deg : (A 0).natDegree + 2 ≤ D)
    (data : ∀ i < n, (A i).coeff 0 = a i ∧ (a i).Prime ∧ (q i).Prime ∧
      a i % 4 = 1 ∧ q i ≠ 2 ∧ b i ≠ 0 ∧ a i ≤ N ∧ q i ≤ N)
    (eqn : ∀ i < n-1, A (i+1) * line (q (i+1)) (b (i+1)) ^ 2 + 1 =
      (A i+1)*phi (line (q i) (b i))) :
    n ≤ rate D * (Nat.log 2 N + 2) := by
  by_cases z : 0 < n
  · have u := Nat.lt_pow_succ_log_self (b:=2) (by decide) N
    obtain ⟨P,h⟩ := realize (d:=Nat.log 2 N + 1) (n:=n) (a:=a) (q:=q) (b:=b)
      deg (fun i hi => by
        obtain ⟨r,s,w,v,x,y,l,k⟩ := data i hi
        exact ⟨r,s,w,v,x,y,l.trans_lt u,k.trans_lt u⟩) eqn z
    exact h.logarithmic
  · omega

#print axioms odd_val
#print axioms one_mod_four
#print axioms realize
#print axioms logarithmic
end
end SigmaWing
