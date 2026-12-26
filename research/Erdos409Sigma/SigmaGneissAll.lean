import Mathlib

/-! An integer lift under any prescribed sequence of rational contractions is determined by its carries on a logarithmic interval. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

structure Path (a b : ℕ → ℕ) (p n B : ℕ) (s z : ℕ → ℤ) : Prop where
  small : ∀ i ≤ n, (s i).natAbs ≤ p
  rule : ∀ i < n, 0 < b i ∧ b i < a i ∧ a i ≤ B
  step : ∀ i < n, (a i:ℤ) * s (i+1) = (b i:ℤ) * s i + p * z i

lemma decay (h : Path a b p n B s z) (g : Path a b p n B t u)
    (v : ∀ i<n,z i=u i) (j : ℕ) (w : j≤n) :
    B^j * (s j-t j).natAbs ≤ (B-1)^j * (s 0-t 0).natAbs ∧
    (s j=t j → s 0=t 0) := by
  induction j with
  | zero => exact ⟨le_rfl,id⟩
  | succ i ih =>
    obtain ⟨d,f⟩ := ih (by omega)
    obtain ⟨c,e,q⟩ := h.rule i w
    have m : (a i:ℤ)*(s (i+1)-t (i+1)) = (b i:ℤ)*(s i-t i) := by
      rw [mul_sub,h.step i w,g.step i w,v i w,mul_sub]
      ring
    have l : a i * (s (i+1)-t (i+1)).natAbs = b i * (s i-t i).natAbs := by
      simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs m
    have r : B * b i ≤ (B-1) * a i := by
      have h₁ := Nat.mul_le_mul_left B (show b i + 1 ≤ a i from e)
      have h₂ : B * a i = (B-1)*a i+a i := by
        conv => lhs; lhs; rw [show B = B-1+1 by omega]
        ring
      rw [Nat.mul_add,mul_one] at h₁
      omega
    have k : B*(s (i+1)-t (i+1)).natAbs ≤ (B-1)*(s i-t i).natAbs := by
      apply le_of_mul_le_mul_left _ (show 0<a i by omega)
      rw [mul_left_comm,l,←mul_assoc,←mul_assoc]
      rw [mul_comm (a i)]
      exact Nat.mul_le_mul_right _ r
    constructor
    · rw [pow_succ, mul_assoc]
      apply (Nat.mul_le_mul_left _ k).trans
      rw [mul_left_comm]
      exact (Nat.mul_le_mul_left _ d).trans_eq (by rw [←mul_assoc,pow_succ'])
    intro e
    apply f
    rw [e,sub_self,mul_zero] at m
    exact sub_eq_zero.mp ((mul_eq_zero.mp m.symm).resolve_left (by positivity))

theorem unique (h : Path a b p n B s z) (g : Path a b p n B t u)
    (v : ∀ i<n,z i=u i) (enough : (B-1)^n * (p+p) < B^n) : s 0 = t 0 := by
  obtain ⟨d,f⟩ := decay h g v n le_rfl
  apply f
  by_contra e
  have b := (Int.natAbs_sub_le (s 0) (t 0)).trans
    (Nat.add_le_add (h.small _ (by omega)) (g.small _ (by omega)))
  have t₀ := Nat.le_mul_of_pos_right (B^n) (Nat.pos_of_ne_zero
    (show (s n-t n).natAbs ≠ 0 from fun w => e (sub_eq_zero.mp (Int.natAbs_eq_zero.mp w))))
  exact enough.not_ge (t₀.trans (d.trans (Nat.mul_le_mul_left _ b)))

#print axioms Path
#print axioms decay
#print axioms unique

end
end SigmaGneiss

/-! A nonzero carry requires at least one adjacent lift out of a fixed central arc. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

def outside (s : ℕ → ℤ) (p n B : ℕ) : Finset ℕ :=
  (range (n+1)).filter fun i => p ≤ 2*B*(s i).natAbs

lemma Path.bound (h : Path a b p n B s z) (e : i<n) :
    p*(z i).natAbs ≤ B*(s (i+1)).natAbs + B*(s i).natAbs := by
  have m : (p:ℤ)*z i = a i*s (i+1)-b i*s i := by rw [h.step i e];ring
  obtain ⟨_,r,t⟩ := h.rule i e
  have k := Int.natAbs_sub_le ((a i:ℤ)*s (i+1)) ((b i:ℤ)*s i)
  rw [←m, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul,Int.natAbs_natCast,
    Int.natAbs_natCast, Int.natAbs_natCast] at k
  exact k.trans (Nat.add_le_add (Nat.mul_le_mul_right _ t) (Nat.mul_le_mul_right _ (r.le.trans t)))

lemma Path.size (h : Path a b p n B s z) (pos : 0<p) (e : i<n) : (z i).natAbs ≤ 2*B := by
  apply le_of_mul_le_mul_left _ pos
  exact (h.bound e).trans ((Nat.add_le_add (Nat.mul_le_mul_left B (h.small _ e))
    (Nat.mul_le_mul_left B (h.small _ e.le))).trans_eq (by ring))

lemma Path.flag (h : Path a b p n B s z) (e : i<n) (v : z i ≠ 0) :
    i ∈ outside s p n B ∨ i+1 ∈ outside s p n B := by
  have l := Nat.le_mul_of_pos_right p
    (Nat.pos_of_ne_zero (show (z i).natAbs ≠ 0 by simpa using v))
  have m := l.trans (h.bound e)
  by_cases q : p ≤ 2*B*(s i).natAbs
  · exact .inl (mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩)
  exact .inr (mem_filter.mpr ⟨mem_range.mpr (by omega),by linarith only [m,q]⟩)

lemma Path.few (h : Path a b p n B s z) :
    ((range n).filter (fun i => z i ≠ 0)).card ≤ 2 * (outside s p n B).card := by
  let X := outside s p n B
  have u : ((range n).filter (fun i => z i ≠ 0)) ⊆ X ∪ (X.image Nat.pred) := by
    intro i v
    obtain ⟨c,w⟩ := mem_filter.mp v
    rcases h.flag (mem_range.mp c) w with a|a
    · exact mem_union.mpr (.inl a)
    exact mem_union.mpr (.inr (mem_image.mpr ⟨i+1,a,rfl⟩))
  rw [two_mul]
  exact (card_le_card u).trans ((card_union_le _ _).trans (Nat.add_le_add (le_refl _) card_image_le))

#print axioms outside
#print axioms Path.bound
#print axioms Path.size
#print axioms Path.flag
#print axioms Path.few

end
end SigmaGneiss

/-! Count finitely many carry words with few noncentral symbols by a weighted product. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

def center (B : ℕ) : Fin (4*B+1) := ⟨2*B,by omega⟩

def score {m : ℕ} (w : ℕ) (v : Fin m) (f : Fin n → Fin m) : ℕ :=
  ∏ i, if f i=v then w else 1

lemma total (n B w : ℕ) :
    (∑ f : Fin n → Fin (4*B+1), score w (center B) f) = (w+4*B)^n := by
  unfold score
  rw [←Fintype.prod_sum (κ:=fun _ : Fin n => Fin (4*B+1)) (fun _ i => if i = center B then w else 1)]
  have z : (∑ i : Fin (4*B+1), if i = center B then w else 1) = w+4*B := by
    rw [←add_sum_erase _ _ (mem_univ (center B))]
    simp only [↓reduceIte]
    have t : ∀ i ∈ univ.erase (center B), i ≠ center B := fun _ h => (mem_erase.mp h).1
    rw [sum_ite_of_false t, sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),
      card_univ,Fintype.card_fin]
    simp
  simp only [z,prod_const,card_univ,Fintype.card_fin]

lemma heavy {m : ℕ} (wp : 0 < w) (v : Fin m) (f : Fin n → Fin m)
    (g : (univ.filter fun i => f i ≠ v).card ≤ r) :
    w^n ≤ w^r * score w v f := by
  have h := card_filter_add_card_filter_not (s:=(univ:Finset (Fin n))) (fun i => f i = v)
  rw [card_univ,Fintype.card_fin] at h
  unfold score
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,←pow_add]
  exact Nat.pow_le_pow_right wp (h.symm.le.trans ((Nat.add_le_add_left g _).trans_eq (Nat.add_comm _ _)))

theorem codes {α : Type} (S : Finset α) (f : α → Fin n → Fin (4*B+1)) (v : Set.InjOn f ↑S)
    (wp : 0 < w) (g : ∀ a ∈ S,(univ.filter fun i => f a i ≠ center B).card ≤ r) :
    S.card*w^n ≤ w^r*(w+4*B)^n := by
  rw [←card_image_iff.mpr v,←total n B w,mul_sum]
  have h (t) (e : t ∈ S.image f) : w^n ≤ w^r * score w (center B) t := by
    obtain ⟨a,u,rfl⟩ := mem_image.mp e
    exact heavy wp _ _ (g a u)
  have a := sum_le_sum h
  rw [sum_const,smul_eq_mul] at a
  exact a.trans (sum_le_sum_of_subset (subset_univ _))

#print axioms center
#print axioms score
#print axioms total
#print axioms heavy
#print axioms codes

end
end SigmaGneiss

/-! An explicit finite counting bound for all lifts with limited time outside the central arc. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

def Path.code (h : Path a b p n B s z) (v : 0 < p) (i : Fin n) : Fin (4*B+1) :=
  ⟨(z i + 2*(B:ℤ)).toNat,by have := h.size v i.isLt;omega⟩

lemma Path.recover (h : Path a b p n B s z) (v : 0 < p) (i : Fin n) :
    ((h.code v i).val:ℤ) = z i + 2*(B:ℤ) := by
  have := h.size v i.isLt
  unfold code
  simp only
  omega

lemma Path.avoid (h : Path a b p n B s z) (v : 0 < p) :
    (univ.filter (fun i => h.code v i ≠ center B)).card ≤ 2*(outside s p n B).card := by
  apply le_trans _ h.few
  apply card_le_card_of_injOn (fun i => i.val)
  · intro i e
    have c := (mem_filter.mp e).2
    refine mem_filter.mpr ⟨mem_range.mpr i.isLt,?_⟩
    intro r
    apply c
    apply Fin.ext
    have k := h.recover v i
    rw [r] at k
    unfold center
    simp only
    omega
  intro i _ j _ e
  exact Fin.ext e

theorem few {α : Type} (S : Finset α) (X Z : α → ℕ → ℤ)
    (paths : ∀ i ∈ S, Path a b p n B (X i) (Z i))
    (sep : Set.InjOn (fun i => X i 0) ↑S)
    (exits : ∀ i ∈ S, (outside (X i) p n B).card ≤ r)
    (v : 0 < p) (enough : (B-1)^n * (p+p) < B^n) (wp : 0 < w) :
    S.card*w^n ≤ w^(2*r)*(w+4*B)^n := by
  let f (i : α) : Fin n → Fin (4*B+1) :=
    if e : i ∈ S then (paths i e).code v else fun _ => center B
  have q (i : α) (u : i ∈ S) : f i = (paths i u).code v := by simp [f,u]
  refine codes S f ?_ wp ?_
  · intro i e j g d
    rw [q i e,q j g] at d
    refine sep e g (unique (paths i e) (paths j g) ?_ enough)
    intro l h
    have r₁ := (paths i e).recover v ⟨l,h⟩
    have r₂ := (paths j g).recover v ⟨l,h⟩
    rw [d] at r₁
    exact add_right_cancel (r₁.symm.trans r₂)
  intro i e
  rw [q i e]
  exact ((paths i e).avoid v).trans (Nat.mul_le_mul_left _ (exits i e))

#print axioms Path.code
#print axioms Path.recover
#print axioms Path.avoid
#print axioms few

end
end SigmaGneiss

/-! Explicit power comparisons for logarithmic lengths and a counting parameter chosen independently of the modulus. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

def span (B p : ℕ) := (B-1)*(3*Nat.log 2 p)

lemma lower (x y k : ℕ) : x*x^k + k*y*x^k ≤ x*(x+y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := Nat.mul_le_mul_right (x+y) ih
    rw [pow_succ x, pow_succ (x+y)]
    nlinarith only [s, Nat.zero_le (k*y*y*x^k)]

lemma upper (x y k : ℕ) : (x+y)*(x+y)^k ≤ (x+y)*x^k + k*y*(x+y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have s := Nat.mul_le_mul_right x ih
    rw [pow_succ x,pow_succ (x+y)]
    nlinarith only [s,Nat.zero_le (k*y*y*(x+y)^k)]

lemma doubles (g : 0 < i) : 2*i^i ≤ (i+1)^i := by
  apply le_of_mul_le_mul_left _ g
  simpa only [mul_one, two_mul, mul_add] using lower i 1 i

lemma mild {y : ℕ} (h : 2*k*y ≤ w) (g : 0<w) : (w+y)^k ≤ 2*w^k := by
  have a := upper w y k
  have s := Nat.mul_le_mul_right ((w+y)^k) h
  apply le_of_mul_le_mul_left _ (show 0<w+y by omega)
  nlinarith only [a,s,Nat.zero_le (y*(w+y)^k)]

lemma long (g : 1<B) (u : 1<p) : (B-1)^span B p * (p+p) < B^span B p := by
  let L := Nat.log 2 p
  have l : 0<L := Nat.log_pos (by decide) u
  have z := Nat.lt_pow_succ_log_self (by decide : 1<2) p
  have a : p+p < 2^(3*L) := by
    have d : p < 2^(L+1) := z
    have t : p+p < 2^(L+1+1) := by rw [pow_succ _ (L+1)];omega
    exact t.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have r : 0 < B-1 := by omega
  have f : 2*(B-1)^(B-1) ≤ B^(B-1) := by
    simpa only [Nat.sub_add_cancel g.le] using doubles r
  apply (Nat.mul_lt_mul_of_pos_left a (pow_pos r (span B p))).trans_le
  have y := Nat.pow_le_pow_left f (3*L)
  rw [mul_pow,←pow_mul,←pow_mul,mul_comm] at y
  exact y

#print axioms span
#print axioms lower
#print axioms upper
#print axioms doubles
#print axioms mild
#print axioms long

end
end SigmaGneiss

/-! A power-saving bound for every predetermined sequence of bounded numerator and denominator pairs. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

variable {d : ℕ}

def length (B d : ℕ) := 6*(B-1)*d
def base (B d : ℕ) := 2*length B d*(4*B)+1
def cost (B d : ℕ) := 4*d*base B d

lemma improve (p B d r m : ℕ) (u : 1<p)
    (e : cost B d*r ≤ Nat.log 2 p)
    (f : m*base B d^span B p ≤ base B d^(2*r)*(base B d+4*B)^span B p) :
    m^d ≤ p := by
  let R := base B d
  let L := Nat.log 2 p
  let k := length B d
  have w : 0<R := Nat.succ_pos _
  have t : (R+4*B)^k ≤ 2*R^k := mild (Nat.le_succ _) w
  have c : span B p * (d*2) = k*L := by unfold span k length L;ring
  have j : R*(2*r*(d*2)) ≤ L := by
    rw [show R*(2*r*(d*2))=cost B d*r by unfold cost R; ring]
    exact e
  have s : R^(2*r*(d*2)) ≤ 2^L := by
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=R)).le _).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) j
  have h : m*R^span B p ≤ R^(2*r)*(R+4*B)^span B p := f
  have a := Nat.pow_le_pow_left h (d*2)
  rw [mul_pow,mul_pow,←pow_mul _ (span B p),←pow_mul _ (2*r),←pow_mul _ (span B p),c] at a
  have b := Nat.pow_le_pow_left t L
  rw [mul_pow,←pow_mul,←pow_mul] at b
  have o := a.trans (Nat.mul_le_mul s b)
  rw [←mul_assoc,←pow_two] at o
  have y : (m^d)^2 ≤ (2^L)^2 := by
    rw [←pow_mul]
    exact le_of_mul_le_mul_right o (pow_pos w _)
  exact ((Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp y).trans
    (Nat.pow_log_le_self 2 (Nat.zero_lt_of_lt u).ne')

theorem save {α : Type} (S : Finset α) (X Z : α → ℕ → ℤ)
    (paths : ∀ i ∈ S, Path a b p (span B p) B (X i) (Z i))
    (sep : Set.InjOn (fun i => X i 0) ↑S)
    (exits : ∀ i ∈ S, cost B d * (outside (X i) p (span B p) B).card ≤ Nat.log 2 p)
    (v : 1 < p) (g : 1 < B) (l : 0 < d) :
    S.card^d ≤ p := by
  have c : 0 < cost B d := by unfold cost base;positivity
  refine improve p B d (Nat.log 2 p / cost B d) S.card v (Nat.mul_div_le _ _) ?_
  refine few S X Z paths sep (fun i h => ?_) (Nat.zero_lt_of_lt v) (long g v) (Nat.succ_pos _)
  exact (Nat.le_div_iff_mul_le c).mpr (by rw [mul_comm];exact exits i h)

#print axioms length
#print axioms base
#print axioms cost
#print axioms improve
#print axioms save

end
end SigmaGneiss

/-! Along any admissible rational slope sequence, few residues stay close to zero most of the time. No distribution assumptions. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

variable {d : ℕ}

def away (B : ℕ) (T : ℕ → ZMod p) (h : ZMod p) :=
  outside (fun i => (T i * h).valMinAbs) p (span B p) B

structure Ratios (p B : ℕ) (a b : ℕ → ℕ) (T : ℕ → ZMod p) : Prop where
  hi : 1 < B
  start : T 0 = 1
  rule : ∀ i < span B p, 0 < b i ∧ b i < a i ∧ a i ≤ B
  step : ∀ i < span B p, (a i:ZMod p) * T (i+1) = (b i:ZMod p) * T i

variable {T : ℕ → ZMod p}

lemma Ratios.path (h : Ratios p B a b T) (v : 1 < p) (x : ZMod p) :
    ∃ z, Path a b p (span B p) B (fun i => (T i*x).valMinAbs) z := by
  have : NeZero p := ⟨(Nat.zero_lt_of_lt v).ne'⟩
  have u : ∀ i, ∃ z : ℤ, i < span B p →
      (a i:ℤ)*(T (i+1)*x).valMinAbs = (b i:ℤ)*(T i*x).valMinAbs + p*z := by
    intro i
    by_cases g : i < span B p
    · have q : (p:ℤ) ∣ (a i:ℤ)*(T (i+1)*x).valMinAbs - (b i:ℤ)*(T i*x).valMinAbs := by
        rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_mul,Int.cast_mul,
          Int.cast_natCast,Int.cast_natCast,ZMod.coe_valMinAbs,ZMod.coe_valMinAbs,
          ←mul_assoc,←mul_assoc,h.step i g,sub_self]
      obtain ⟨z,r⟩ := q
      exact ⟨z,fun _ => by linarith only [r]⟩
    exact ⟨0,fun l => (g l).elim⟩
  choose z f using u
  exact ⟨z,(fun i _ => (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _)),h.rule,f⟩

theorem Ratios.count [NeZero p] (h : Ratios p B a b T) (v : 1 < p) (l : 0 < d) :
    (univ.filter (fun x : ZMod p => cost B d * (away B T x).card ≤ Nat.log 2 p)).card^d ≤ p := by
  choose z r using h.path v
  refine save _ (fun x i => (T i*x).valMinAbs) z (fun x _ => r x) ?_
    (fun _ t => (mem_filter.mp t).2) v h.hi l
  intro x _ y _ t
  have q := congrArg (Int.cast : ℤ → ZMod p) t
  simpa only [ZMod.coe_valMinAbs,h.start,one_mul] using q

#print axioms away
#print axioms Ratios
#print axioms Ratios.path
#print axioms Ratios.count

end
end SigmaGneiss

/-! A uniform loss in the real part of a nontrivial additive character on the complement of the central arc. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

open Real
variable [NeZero p]

def loss (B : ℕ) := 1 - Real.cos (π / B)

theorem loss_pos (h : 1 < B) : 0 < loss B := by
  have j : (1:ℝ) ≤ B := by exact_mod_cast h.le
  have a : π/B ≤ π := div_le_self pi_pos.le j
  have f := cos_lt_cos_of_nonneg_of_le_pi le_rfl a (by positivity)
  rw [cos_zero] at f
  exact sub_pos.mpr f

lemma character (v : ZMod p) :
    (ZMod.stdAddChar v).re = Real.cos (2*π*(v.valMinAbs.natAbs:ℝ)/p) := by
  let a : ℝ := 2*π*(v.valMinAbs:ℝ)/p
  have b : ZMod.stdAddChar v = Complex.exp ((a:ℂ)*Complex.I) := by
    have t := ZMod.stdAddChar_coe (N:=p) v.valMinAbs
    rw [ZMod.coe_valMinAbs] at t
    apply t.trans
    congr 1
    unfold a
    push_cast
    ring
  rw [b,Complex.exp_ofReal_mul_I_re]
  have m : |(v.valMinAbs:ℝ)| = (v.valMinAbs.natAbs:ℝ) := by simp
  have q : |a| = 2*π*(v.valMinAbs.natAbs:ℝ)/p := by
    unfold a
    rw [abs_div,abs_mul,m,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*π),
      abs_of_nonneg (by positivity)]
  rw [←q,cos_abs]

lemma lower_loss (h : 1 < B) (v : ZMod p) (m : p ≤ 2*B*v.valMinAbs.natAbs) :
    loss B ≤ 1 - (ZMod.stdAddChar v).re := by
  have y : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have t : 0 < (B:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have e : (p:ℝ) ≤ 2*B*(v.valMinAbs.natAbs:ℝ) := by exact_mod_cast m
  have j : 2*(v.valMinAbs.natAbs:ℝ) ≤ p := by
    exact_mod_cast (show 2*v.valMinAbs.natAbs ≤ p by have := ZMod.natAbs_valMinAbs_le v;omega)
  rw [character,loss]
  apply sub_le_sub_left
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
  · rw [div_le_iff₀ y]
    linarith only [mul_le_mul_of_nonneg_left j pi_pos.le]
  rw [div_le_div_iff₀ t y]
  linarith only [mul_le_mul_of_nonneg_left e pi_pos.le]

#print axioms loss
#print axioms loss_pos
#print axioms character
#print axioms lower_loss

end
end SigmaGneiss

/-! Uniform positive cost for any frequency outside a power-saving exceptional set. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

variable {T : ℕ → ZMod p} {d : ℕ} [NeZero p]

def defect (x : ZMod p) := 1 - (ZMod.stdAddChar x).re
def action (p B : ℕ) [NeZero p] (T : ℕ → ZMod p) (x : ZMod p) :=
  ∑ i ∈ range (span B p+1), defect (T i*x)

def rate (B d : ℕ) := loss B / ((3*B:ℝ)*cost B d)

lemma rate_pos (g : 1 < B) (l : 0 < d) : 0 < rate B d := by
  have z : 0<cost B d := by unfold cost base;positivity
  exact div_pos (loss_pos g) (by positivity)

lemma defect_nonneg (x : ZMod p) : 0 ≤ defect x := by
  unfold defect
  rw [character]
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma action_nonneg (T : ℕ → ZMod p) (x : ZMod p) : 0 ≤ action p B T x :=
  sum_nonneg fun _ _ => defect_nonneg _

lemma action_lower (v : 1 < p) (g : 1 < B) (l : 0 < d) (x : ZMod p)
    (w : Nat.log 2 p < cost B d*(away B T x).card) :
    rate B d * ((span B p:ℝ)+1) ≤ action p B T x := by
  have z : 0 < cost B d := by unfold cost base;positivity
  have a : ∑ _i ∈ away B T x, loss B ≤ action p B T x := by
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (f:=fun i => defect (T i*x)) (show away B T x ⊆ range (span B p + 1) from filter_subset _ _)
        (fun _ _ _ => defect_nonneg _))
    intro i e
    exact lower_loss g _ (mem_filter.mp e).2
  rw [sum_const,nsmul_eq_mul] at a
  have k : span B p + 1 ≤ 3*B*(cost B d * (away B T x).card) := by
    have m : 0 < Nat.log 2 p := Nat.log_pos (by decide) v
    have h : B-1+1=B := Nat.sub_add_cancel g.le
    unfold span
    nlinarith only [congrArg (· * (3*Nat.log 2 p)) h,m,Nat.mul_le_mul_left (3*B) w.le]
  have e : (span B p:ℝ) + 1 ≤ (3*B:ℝ)*(cost B d * ((away B T x).card:ℝ)) := by exact_mod_cast k
  apply le_trans _ a
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left e (loss_pos g).le]

theorem Ratios.exception (h : Ratios p B a b T) (v : 1 < p) (l : 0 < d) :
    (univ.filter (fun x => action p B T x < rate B d * ((span B p:ℝ)+1))).card^d ≤ p := by
  refine (Nat.pow_le_pow_left (card_le_card ?_) d).trans (h.count v l)
  intro x e
  exact mem_filter.mpr ⟨mem_univ _,le_of_not_gt fun w =>
    (mem_filter.mp e).2.not_ge (action_lower v h.hi l _ w)⟩

#print axioms defect
#print axioms action
#print axioms rate
#print axioms rate_pos
#print axioms defect_nonneg
#print axioms action_nonneg
#print axioms action_lower
#print axioms Ratios.exception

end
end SigmaGneiss

/-! If a residue distribution puts at most half its mass on any small set, every nontrivial frequency has a uniform gap on the same block. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

variable {T : ℕ → ZMod p} {d : ℕ}

structure Spread (p d : ℕ) [NeZero p] (μ : ZMod p → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ μ j
  total : ∑ j, μ j = 1
  small : ∀ U : Finset (ZMod p), U.card^d ≤ p → ∑ j ∈ U, μ j ≤ 1 / 2

variable [Fact p.Prime] {μ : ZMod p → ℝ}

theorem Ratios.gap (h : Ratios p B a b T) (s : Spread p d μ) (l : 0 < d)
    (k : ZMod p) (r : k ≠ 0) :
    rate B d * ((span B p:ℝ)+1) / 2 ≤ ∑ z, μ z * action p B T (k*z) := by
  let w := rate B d * ((span B p:ℝ)+1)
  let V := univ.filter fun z => action p B T (k*z) < w
  have b : V.card^d ≤ p := by
    apply le_trans _ (h.exception (Fact.out : p.Prime).one_lt l)
    apply Nat.pow_le_pow_left
    refine card_le_card_of_injOn (fun z => k*z) ?_ ?_
    · intro z t
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2⟩
    exact fun _ _ _ _ e => mul_left_cancel₀ r e
  have y := s.small _ b
  have u : (1:ℝ)/2 ≤ ∑ z ∈ univ \ V, μ z := by
    have x := sum_sdiff (f:=μ) (subset_univ V)
    rw [s.total] at x
    linarith only [x,y]
  have g : 0 < w := mul_pos (rate_pos h.hi l) (by positivity)
  change w/2 ≤ _
  calc
    _ = (1:ℝ)/2*w := by ring
    _ ≤ (∑ z ∈ univ \ V, μ z)*w := mul_le_mul_of_nonneg_right u g.le
    _ ≤ ∑ z ∈ univ \ V, μ z*action p B T (k*z) := by
      rw [sum_mul]
      refine sum_le_sum fun z v => mul_le_mul_of_nonneg_left (le_of_not_gt ?_) (s.nonneg z)
      exact fun q => (mem_sdiff.mp v).2 (mem_filter.mpr ⟨mem_univ _,q⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      mul_nonneg (s.nonneg z) (action_nonneg _ _)

#print axioms Spread
#print axioms Ratios.gap

end
end SigmaGneiss

/-! Parseval and the difference of translates, with the unnormalized cyclic Fourier transform. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

open Complex ZMod
open scoped ComplexConjugate
variable [NeZero p]

lemma inverse (f : ZMod p → ℂ) (j : ZMod p) :
    ∑ k, stdAddChar (j*k) * (dft f k) = (p:ℂ) * f j := by
  have h := congrFun (dft_dft f) (-j)
  rw [dft_apply] at h
  simpa only [mul_neg,neg_neg,smul_eq_mul,mul_comm j] using h

lemma parseval (f : ZMod p → ℂ) :
    ∑ k, normSq (dft f k) = (p:ℝ)* ∑ j, normSq (f j) := by
  apply ofReal_injective
  rw [ofReal_sum,ofReal_mul,ofReal_natCast,ofReal_sum,mul_sum]
  calc
    _ = ∑ k, ∑ j, (stdAddChar (j*k) * dft f k) * conj (f j) := by
      refine sum_congr rfl fun k _ => ?_
      rw [←mul_conj]
      conv => lhs; rhs; arg 2; rw [dft_apply]
      rw [map_sum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul,map_mul,←AddChar.map_neg_eq_conj,neg_neg]
      ring
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [←sum_mul,inverse,←mul_conj,mul_assoc]

def changeBy (f : ZMod p → ℂ) (u j : ZMod p) := f (j+u) - f j

lemma shifted (f : ZMod p → ℂ) (u k : ZMod p) :
    dft (changeBy f u) k = (stdAddChar (k*u)-1)*dft f k := by
  have h : ∑ j, stdAddChar (-(j*k)) * f (j+u) =
      stdAddChar (k*u) * ∑ j, stdAddChar (-(j*k)) * f j := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight u) _ _ fun j => ?_
    rw [show Equiv.addRight u j = j+u by rfl,←mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [dft_apply,dft_apply]
  simp only [smul_eq_mul,changeBy,mul_sub,sum_sub_distrib,h,sub_mul,one_mul]

lemma moved (f : ZMod p → ℂ) (u k : ZMod p) :
    normSq (dft (changeBy f u) k) = 2 * defect (k*u) * normSq (dft f k) := by
  rw [shifted,map_mul,normSq_sub,normSq_eq_norm_sq,AddChar.norm_apply,normSq_one,map_one,mul_one]
  unfold defect
  ring

#print axioms inverse
#print axioms parseval
#print axioms changeBy
#print axioms shifted
#print axioms moved

end
end SigmaGneiss

/-! An explicit inequality for the average squared translation distance under scaled shifts. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

open Complex ZMod
variable {T : ℕ → ZMod p} {d : ℕ} [Fact p.Prime] {μ : ZMod p → ℝ}

def variation (f : ZMod p → ℂ) (u : ZMod p) := ∑ j, normSq (changeBy f u j)

lemma averaged (f : ZMod p → ℂ) (T : ℕ → ZMod p) (B : ℕ) (μ : ZMod p → ℝ) :
    (p:ℝ) * ∑ z, μ z * ∑ i ∈ range (span B p+1), variation f (T i*z) =
      ∑ k, 2 * (∑ z, μ z * action p B T (k*z)) * normSq (dft f k) := by
  rw [mul_sum]
  simp only [mul_sum,sum_mul,action]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,variation,←parseval,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [moved,show k * (T i*z) = T i * (k*z) by ring]
  ring

lemma Ratios.poincare (h : Ratios p B a b T) (s : Spread p d μ) (l : 0 < d) (f : ZMod p → ℂ) :
    rate B d * ((span B p:ℝ)+1) * ((p:ℝ) * ∑ j, normSq (f j) - normSq (dft f 0)) ≤
      (p:ℝ) * ∑ z, μ z * ∑ i ∈ range (span B p+1), variation f (T i*z) := by
  let g (k : ZMod p) := 2 * (∑ z, μ z * action p B T (k*z)) * normSq (dft f k)
  rw [averaged,←parseval, ←sum_erase_eq_sub (mem_univ (0:ZMod p)),mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (f:=g) (erase_subset _ _) ?_)
  · intro k t
    have a := h.gap s l k (mem_erase.mp t).1
    exact mul_le_mul_of_nonneg_right (by linarith only [a]) (normSq_nonneg _)
  intro k _ _
  unfold g
  exact mul_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ =>
    mul_nonneg (s.nonneg z) (action_nonneg _ _))) (normSq_nonneg _)

#print axioms variation
#print axioms averaged
#print axioms Ratios.poincare

end
end SigmaGneiss

/-! A small mass on a specified set forces variance of the square root of a density, without a support restriction. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

open Real
variable [NeZero p]

def root (ν : ZMod p → ℝ) (j : ZMod p) := Real.sqrt (ν j)

def deficit (ν : ZMod p → ℝ) := (p:ℝ) - (∑ j, root ν j)^2

lemma variance (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (m : ∑ j, ν j = 1) :
    ∑ j, ((p:ℝ)*root ν j - ∑ j, root ν j)^2 = (p:ℝ)*deficit ν := by
  have a (j) : (root ν j)^2 = ν j := Real.sq_sqrt (q j)
  simp only [sub_sq,mul_pow,a,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,
    m,sum_const,card_univ,ZMod.card,nsmul_eq_mul,deficit]
  ring

lemma obstruction (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (m : ∑ j, ν j = 1)
    (R : Finset (ZMod p)) :
    ((R.card:ℝ)-2*p*∑ j ∈ R, ν j)/3 ≤ deficit ν := by
  let M := ∑ j, root ν j
  have v : ∑ j, ((p:ℝ)*root ν j-M)^2 = (p:ℝ)*deficit ν := variance ν q m
  have h : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have d : 0 ≤ deficit ν := by
    apply nonneg_of_mul_nonneg_right _ h
    rw [←v]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have r : (R.card:ℝ) ≤ p := by
    exact_mod_cast (show R.card ≤ p by simpa only [card_univ,ZMod.card] using card_le_univ R)
  have k (j : ZMod p) (_ : j ∈ R) : M^2 ≤ 2*((p:ℝ)*root ν j-M)^2 + 2*(p:ℝ)^2*ν j := by
    rw [←show (root ν j)^2=ν j from Real.sq_sqrt (q j)]
    nlinarith only [sq_nonneg (2*(p:ℝ)*root ν j-M)]
  have b := sum_le_sum k
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,←mul_sum,←mul_sum] at b
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun j => ((p:ℝ)*root ν j-M)^2)
    (subset_univ R) (fun _ _ _ => sq_nonneg _)
  rw [v] at a
  apply le_of_mul_le_mul_left _ h
  have g := mul_le_mul_of_nonneg_right r d
  have e : (R.card:ℝ)*p = (R.card:ℝ)*M^2+(R.card:ℝ)*deficit ν := by unfold deficit M;ring
  linarith only [a,b,g,e]

#print axioms root
#print axioms deficit
#print axioms variance
#print axioms obstruction

end
end SigmaGneiss

/-! Use a square root in the Fourier inequality to control total variation distance from below. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

open Complex ZMod
variable [Fact p.Prime]

def amplitude (ν : ZMod p → ℝ) (j : ZMod p) : ℂ := root ν j
def distance (ν : ZMod p → ℝ) (u : ZMod p) := ∑ j, |ν (j+u) - ν j|

lemma normalized (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (m : ∑ j, ν j = 1) :
    (p:ℝ) * ∑ j, normSq (amplitude ν j) - normSq (dft (amplitude ν) 0) = deficit ν := by
  have h : ∑ j, normSq (amplitude ν j) = 1 := by
    rw [←m]
    refine sum_congr rfl fun j _ => ?_
    simp only [amplitude,normSq_apply,ofReal_re,ofReal_im,add_zero,←pow_two,show (0:ℝ)^2 = 0 by norm_num]
    exact Real.sq_sqrt (q j)
  have f : dft (amplitude ν) 0 = ((∑ j,root ν j : ℝ):ℂ) := by
    rw [dft_apply,ofReal_sum]
    simp only [amplitude,mul_zero,neg_zero,AddChar.map_zero_eq_one,one_smul]
  rw [h,f,mul_one,normSq_apply,ofReal_re,ofReal_im,mul_zero,add_zero,←pow_two]
  rfl

lemma basic {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) :
    (Real.sqrt x-Real.sqrt y)^2 ≤ |x-y| := by
  rcases le_total x y with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]
    nlinarith only [Real.sq_sqrt a, Real.sq_sqrt b,
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e) (Real.sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr e)]
  nlinarith only [Real.sq_sqrt a, Real.sq_sqrt b,
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt e) (Real.sqrt_nonneg y)]

lemma dominated (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (u : ZMod p) :
    variation (amplitude ν) u ≤ distance ν u := by
  refine sum_le_sum fun j _ => ?_
  simp only [changeBy,amplitude,←ofReal_sub,normSq_apply,ofReal_re,ofReal_im,
    add_zero,←pow_two,show (0:ℝ)^2 = 0 by norm_num]
  exact basic (q _) (q _)

#print axioms amplitude
#print axioms distance
#print axioms normalized
#print axioms basic
#print axioms dominated

end
end SigmaGneiss

/-! Forcing the uniform law: a distribution avoiding many residues cannot be almost invariant under the same diffuse shifts transported through all the inverse slopes. -/

namespace SigmaGneiss
noncomputable section
open Finset
open scoped Classical
variable {a b : ℕ → ℕ} {p n B i j r w k : ℕ} {s t z u : ℕ → ℤ}

variable {T : ℕ → ZMod p} {d : ℕ} [Fact p.Prime] {μ : ZMod p → ℝ}

theorem Ratios.barrier (h : Ratios p B a b T) (s : Spread p d μ) (l : 0 < d)
    (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (m : ∑ j, ν j = 1) (R : Finset (ZMod p)) :
    rate B d * ((span B p:ℝ)+1) * (((R.card:ℝ) / p - 2*∑ j ∈ R, ν j)/3) ≤
      ∑ z, μ z * ∑ i ∈ range (span B p+1), distance ν (T i*z) := by
  have v : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have a := h.poincare s l (amplitude ν)
  rw [normalized ν q m] at a
  apply le_of_mul_le_mul_left _ v
  refine le_trans ?_ (a.trans (mul_le_mul_of_nonneg_left ?_ v.le))
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (rate_pos h.hi l).le (by positivity))
    have e : (p:ℝ)*(((R.card:ℝ)/p-2*∑ j ∈ R,ν j)/3) =
        ((R.card:ℝ)-2*p*∑ j∈R,ν j)/3 := by field_simp
    rw [e]
    exact obstruction ν q m R
  refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (s.nonneg z)
  exact sum_le_sum fun _ _ => dominated ν q _

theorem Ratios.missing (h : Ratios p B a b T) (s : Spread p d μ) (l : 0 < d)
    (ν : ZMod p → ℝ) (q : ∀ j, 0 ≤ ν j) (m : ∑ j, ν j = 1) (R : Finset (ZMod p))
    (miss : ∀ z ∈ R, ν z = 0) :
    rate B d * ((span B p:ℝ)+1) * ((R.card:ℝ)/p/3) ≤
      ∑ z, μ z * ∑ i ∈ range (span B p+1), distance ν (T i*z) := by
  simpa only [sum_eq_zero miss,mul_zero,sub_zero] using h.barrier s l ν q m R

#print axioms Ratios.barrier
#print axioms Ratios.missing

end
end SigmaGneiss
