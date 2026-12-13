import Mathlib

/-! Record the two gcds of a split congruence. Equal labels give a divisibility for the product of two linear combinations. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def label (M : ℕ) (X Y : ℤ) := (M.gcd X.natAbs,M.gcd Y.natAbs)

lemma label_mem (p : 0 < M) (X Y : ℤ) : label M X Y ∈ M.divisors ×ˢ M.divisors :=
  mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,p.ne'⟩,
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,p.ne'⟩⟩

lemma split_rem {X Y U V : ℤ} (h : (M:ℤ) ∣ X*Y) (e : label M X Y=label M U V)
    (α β : ℤ) : (M:ℤ) ∣ (α*X-β*U)*(α*Y-β*V) := by
  have l : M ∣ (label M X Y).1*(label M X Y).2 :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (by rw [←Int.natAbs_mul,←Int.natCast_dvd];exact h)
  have d := Int.natCast_dvd_natCast.mpr l
  rw [Nat.cast_mul] at d
  apply dvd_trans d
  apply Int.mul_dvd_mul
  · apply Int.dvd_sub
    · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
    rw [e]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
  apply Int.dvd_sub
  · exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _
  rw [e]
  exact dvd_mul_of_dvd_right (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _

lemma drop_nat {X : ℤ} (p : M.Coprime q) (h : (M:ℤ) ∣ (q:ℤ)*X) : (M:ℤ) ∣ X := by
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast] at h
  exact Int.natCast_dvd.mpr (p.dvd_of_dvd_mul_left h)

#print axioms label_mem
#print axioms split_rem
#print axioms drop_nat
end
end SigmaThreeMin

/-! For unit square roots modulo an odd integer the pair of gcds fixes the residue. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def rootLabel (M v x : ℕ) := label M ((x:ℤ)-v) ((x:ℤ)+v)

lemma root_unique (p : M.Coprime (2*x)) (h : (M:ℤ) ∣ (x:ℤ)^2-(v:ℤ)^2)
    (g : (M:ℤ) ∣ (y:ℤ)^2-(v:ℤ)^2) (e : rootLabel M v x=rootLabel M v y) :
    (M:ℤ) ∣ (x:ℤ)-y := by
  have r : (M:ℤ) ∣ ((x:ℤ)-v)*((x:ℤ)+v) := by
    convert! h using 1
    ring
  have s := split_rem r (U:=(y:ℤ)-v) (V:=(y:ℤ)+v) e 1 1
  apply drop_nat p
  convert! Int.dvd_add (Int.dvd_sub h g) s using 1
  push_cast
  ring

lemma tiny_diff (p : x < M) (q : y < M) (h : (M:ℤ) ∣ (x:ℤ)-y) : x=y := by
  rcases lt_trichotomy x y with u|u|u
  · have w := Int.le_of_dvd (show 0 < -((x:ℤ)-y) by omega) (dvd_neg.mpr h)
    omega
  · exact u
  have w := Int.le_of_dvd (show 0 < (x:ℤ)-y by omega) h
  omega

lemma unit_root {T : Finset ℕ} (v : ℕ) (m : 0 < M) (f : ℕ → ℕ)
    (h : ∀ x ∈ T, M.Coprime (2*f x) ∧ (M:ℤ) ∣ (f x:ℤ)^2-(v:ℤ)^2)
    (r : ∀ x ∈ T, ∀ y ∈ T, (M:ℤ) ∣ (f x:ℤ)-f y → x=y) :
    T.card ≤ M.divisors.card^2 := by
  rw [sq,←card_product]
  refine card_le_card_of_injOn (fun x => rootLabel M v (f x)) (fun _ _ => label_mem m _ _) ?_
  intro x l y t e
  exact r x l y t (root_unique (h x l).1 (h x l).2 (h y t).2 e)

#print axioms root_unique
#print axioms tiny_diff
#print axioms unit_root
end
end SigmaThreeMin

/-! A shared pair of gcds forces a large determinant on a positive binary quadratic equation. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def sol (A M b u t : ℕ) := A*u^2+M=4*b*t^2

def minor (u t v w : ℕ) := (u:ℤ)*w-(v:ℤ)*t

def plus (u t v w : ℕ) := (u:ℤ)*w+(v:ℤ)*t

def tag (M v w u t : ℕ) := label M (minor u t v w) (4*plus u t v w)

lemma sol.cast (h : sol A M b u t) :
    (A:ℤ)*(u:ℤ)^2+M=4*(b:ℤ)*(t:ℤ)^2 := by
  unfold sol at h
  exact_mod_cast h

lemma sol.identity (h : sol A M b u t) (g : sol A M b v w) :
    (A:ℤ)*minor u t v w*plus u t v w=(M:ℤ)*((t:ℤ)^2-(w:ℤ)^2) := by
  unfold minor plus
  linear_combination (w:ℤ)^2*h.cast-(t:ℤ)^2*g.cast

lemma sol.divides (e : M+4=3*A) (h : sol A M b u t) (g : sol A M b v w) :
    (M:ℤ) ∣ minor u t v w*(4*plus u t v w) := by
  have r : (M:ℤ)+4=3*(A:ℤ) := by exact_mod_cast e
  refine ⟨3*((t:ℤ)^2-(w:ℤ)^2)-minor u t v w*plus u t v w,?_⟩
  linear_combination minor u t v w*plus u t v w*r+3*h.identity g

lemma sol.same_tag (e : M+4=3*A) (p : M.Coprime w)
    (h : sol A M b u t) (g : sol A M b v w)
    (eq : tag M v w u t=tag M v w x y) :
    (M:ℤ) ∣ 4*(minor u t x y)^2 := by
  have r := split_rem (h.divides e g) (U:=minor x y v w) (V:=4*plus x y v w) eq y t
  apply drop_nat (p.pow_right 2)
  convert! r using 1
  unfold minor plus
  push_cast
  ring

#print axioms sol.cast
#print axioms sol.identity
#print axioms sol.divides
#print axioms sol.same_tag
end
end SigmaThreeMin

/-! Equal labels force a multiplicative gap. No Pell unit or square-free discriminant is needed. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

lemma sol.distance (m : 0 < M) (p : w < t)
    (h : sol A M b u t) (g : sol A M b v w)
    (d : (M:ℤ) ∣ 4*(minor u t v w)^2) :
    A^2*v^2 ≤ 4*M*t^2 := by
  have y : (0:ℤ) < M := by omega
  have z : (0:ℤ) < t := by omega
  have l : (w:ℤ)^2 < (t:ℤ)^2 := by gcongr
  have n : minor u t v w ≠ 0 := by
    intro f
    have e := h.identity g
    rw [f,mul_zero,zero_mul] at e
    exact (mul_pos y (sub_pos.mpr l)).ne e
  have r := Int.le_of_dvd (show 0 < 4*(minor u t v w)^2 by positivity) d
  have c : ((v:ℤ)*t)^2 ≤ (plus u t v w)^2 := by
    unfold plus
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have j : (A:ℤ)^2*(v:ℤ)^2 ≤ 4*M*(t:ℤ)^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℤ)*(t:ℤ)^2 by positivity)
    calc
      _ = (A:ℤ)^2*((v:ℤ)*t)^2*M := by ring
      _ ≤ (A:ℤ)^2*(plus u t v w)^2*(4*(minor u t v w)^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left c (sq_nonneg _)) r y.le
          (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = 4*((A:ℤ)*minor u t v w*plus u t v w)^2 := by ring
      _ = 4*((M:ℤ)*((t:ℤ)^2-(w:ℤ)^2))^2 := by rw [h.identity g]
      _ ≤ 4*((M:ℤ)*(t:ℤ)^2)^2 := by
        have := sub_nonneg.mpr l.le
        gcongr
        exact sub_le_self _ (sq_nonneg _)
      _ = _ := by ring
  exact_mod_cast j

lemma sol.gap (m : 0 < M) (p : w < t) (l : 2 ≤ v) (e : M+4=3*A)
    (h : sol A M b u t) (g : sol A M b v w)
    (d : (M:ℤ) ∣ 4*(minor u t v w)^2) :
    b*w^2 ≤ 6*t^2 := by
  have r := h.distance m p g d
  have a : 0 < A := by omega
  have c : 2*b*w^2 ≤ A*v^2 := by
    have r' : 4*A ≤ A*v^2 := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2)
    unfold sol at g
    rw [mul_assoc 2]
    rw [mul_assoc 4] at g
    omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*A by positivity)
  calc
    _ = A*(2*b*w^2) := by ring
    _ ≤ A*(A*v^2) := Nat.mul_le_mul_left _ c
    _ = A^2*v^2 := by ring
    _ ≤ 4*M*t^2 := r
    _ ≤ 4*(3*A)*t^2 := by gcongr; omega
    _ = _ := by ring

#print axioms sol.distance
#print axioms sol.gap
end
end SigmaThreeMin

/-! Recording the base-N logarithm of the fourth power separates the remaining choices of the next square base. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def bucket (N t : ℕ) := Nat.log N (t^4)

lemma bucket_bound (n : 1 < N) (l : t ≤ N^2) : bucket N t < 9 := by
  have h : t^4 ≤ N^8 := by simpa only [←pow_mul] using Nat.pow_le_pow_left l 4
  have g := Nat.log_mono_right (b:=N) h
  rw [Nat.log_pow n] at g
  exact Nat.lt_succ_of_le g

lemma separate (n : 36 < N) (r : N < b) (p : 0 < w) (l : b*w^2 ≤ 6*t^2) :
    bucket N t ≠ bucket N w := by
  intro e
  have h := Nat.lt_pow_succ_log_self (show 1 < N by omega) (t^4)
  unfold bucket at e
  rw [e,pow_succ' N] at h
  have u := h.trans_le (Nat.mul_le_mul_left N (Nat.pow_log_le_self N (by positivity : w^4≠0)))
  have i : b^2*w^4 ≤ 36*t^4 := by
    simpa only [mul_pow,←pow_mul] using! Nat.pow_le_pow_left l 2
  have j : 36*N < b^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) r.le (by omega)
  exact (Nat.mul_lt_mul_of_pos_right j (pow_pos p 4)).not_ge
    (i.trans ((Nat.mul_le_mul_left _ u.le).trans_eq (mul_assoc _ _ _).symm))

lemma distinguish (n : 36 < N) (r : N < b) (e : M+4=3*A) (m : 0 < M)
    (p : M.Coprime w) (g : sol A M b v w)
    (h : sol A M b u t) (k : sol A M b x y)
    (ut : 2 ≤ u) (xt : 2 ≤ x) (tp : 0 < t) (yp : 0 < y)
    (eq : tag M v w u t=tag M v w x y)
    (l : bucket N t=bucket N y) : t=y := by
  rcases lt_trichotomy t y with z|z|z
  · exact (separate n r tp (k.gap m z ut e h (k.same_tag e p g eq.symm)) l.symm).elim
  · exact z
  exact (separate n r yp (h.gap m z xt e k (h.same_tag e p g eq)) l).elim

#print axioms bucket_bound
#print axioms separate
#print axioms distinguish
end
end SigmaThreeMin

/-! A divisor bound for prime coordinates on all the relevant Pell conics, including squares of the discriminant. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

theorem pell (n : 36 < N) (r : N < b) (e : M+4=3*A) (m : 0 < M)
    (T : Finset ℕ) (h : ∀ t ∈ T, t.Prime ∧ t ≤ N^2 ∧ ∃ u, 2 ≤ u ∧ sol A M b u t) :
    T.card ≤ 9*M.divisors.card^2 := by
  choose! f lf sf using fun t ht => (h t ht).2.2
  by_cases z : ∃ w ∈ T, M.Coprime w
  · obtain ⟨w,hw,p⟩ := z
    let j (t) := (bucket N t,tag M (f w) w (f t) t)
    have l : T.card ≤ ((range 9) ×ˢ (M.divisors ×ˢ M.divisors)).card := by
      refine card_le_card_of_injOn j ?_ ?_
      · intro t b'
        exact mem_product.mpr ⟨mem_range.mpr (bucket_bound (by omega) (h t b').2.1),
          label_mem m _ _⟩
      intro t ht y hy u
      exact distinguish n r e m p (sf w hw) (sf t ht) (sf y hy)
        (lf t ht) (lf y hy) (h t ht).1.pos (h y hy).1.pos
        (congrArg Prod.snd u) (congrArg Prod.fst u)
    simpa only [card_product,card_range,sq] using l
  have v : T ⊆ M.divisors := by
    intro t ht
    have s : t ∣ M := by
      by_contra no
      exact z ⟨t,ht,((h t ht).1.coprime_iff_not_dvd.mpr no).symm⟩
    exact Nat.mem_divisors.mpr ⟨s,m.ne'⟩
  exact (card_le_card v).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 9)))

#print axioms pell
end
end SigmaThreeMin

/-! Prime pairs in a quintic box and their exact transition. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def phi (x : ℕ) := x^2+x+1
def disc (a : ℕ) := 3*a-1

structure Row (N q a : ℕ) : Prop where
  qp : q.Prime
  ap : a.Prime
  lq : N < q
  la : N < a
  cap : a*q^2 ≤ N^5

structure Step (N q a r b : ℕ) : Prop where
  src : Row N q a
  dst : Row N r b
  eq : b*r^2+1=(a+1)*phi q

lemma Row.scale (h : Row N q a) : 0 < N := by
  have p := Nat.mul_pos h.ap.pos (pow_pos h.qp.pos 2)
  have v := h.cap
  by_contra! t
  rw [show N=0 by omega] at v
  rw [Nat.zero_pow (by decide : 0 < 5)] at v
  exact p.not_ge v

lemma Row.base (h : Row N q a) : q ≤ N^2 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  apply Nat.le_of_mul_le_mul_left _ h.scale
  rw [show N*(N^2)^2=N^5 by ring]
  exact (Nat.mul_le_mul_right _ h.la.le).trans h.cap

lemma Row.other (h : Row N q a) : a ≤ N^3 := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h.scale 2)
  rw [←pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.lq.le 2)).trans h.cap

lemma Row.bound (h : Row N q a) (l : a ≤ q) (n : 36 < N) : disc a < N^2 := by
  have e : a^3 ≤ N^5 :=
    (show a^3=a*a^2 by ring).le.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 2)).trans h.cap)
  have r : (3*a)^3 < (N^2)^3 := by
    rw [mul_pow,show (N^2)^3=N*N^5 by ring]
    exact Nat.mul_lt_mul_of_lt_of_le (by omega) e (pow_pos h.scale 5)
  have := (Nat.pow_lt_pow_iff_left (by decide : 3≠0)).mp r
  unfold disc
  omega

lemma Step.conic (h : Step N q a r b) : sol (a+1) (disc a) b (2*q+1) r := by
  have u := h.src.ap.pos
  have e := h.eq
  unfold phi at e
  unfold sol disc
  have v := Nat.sub_add_cancel (by omega : 1 ≤ 3*a)
  nlinarith

lemma good_disc (p : 0 < a) : 0 < disc a ∧ disc a+4=3*(a+1) := by
  unfold disc
  omega

lemma Step.coprime (h : Step N q a r b) : ((a+1)*phi q).Coprime (b*r^2) := by
  rw [←h.eq,Nat.coprime_self_add_left]
  exact Nat.coprime_one_left _

#print axioms Row.scale
#print axioms Row.base
#print axioms Row.other
#print axioms Row.bound
#print axioms Step.conic
#print axioms good_disc
#print axioms Step.coprime
end
end SigmaThreeMin

/-! Knowing the first base and second multiplier leaves a unit square-root congruence. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

lemma phi_odd (q : ℕ) : (phi q).Coprime 2 := by
  rw [Nat.coprime_two_right,Nat.odd_iff]
  have h : q%2=0 ∨ q%2=1 := by omega
  unfold phi
  rw [Nat.add_mod,Nat.add_mod (q^2),Nat.pow_mod]
  rcases h with h|h <;> rw [h]

lemma Step.unit_b (h : Step N q a r b) : (phi q).Coprime b ∧ (phi q).Coprime r := by
  have l := h.coprime.of_dvd_left (Nat.dvd_mul_left _ _)
  exact ⟨l.of_dvd_right (Nat.dvd_mul_right _ _),
    l.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)⟩

lemma Step.cast (h : Step N q a r b) :
    (b:ℤ)*(r:ℤ)^2+1=((a:ℤ)+1)*phi q := by exact_mod_cast h.eq

lemma Step.room (h : Step N q a r b) : r < phi q := by
  have t := h.dst.base.trans_lt (Nat.pow_lt_pow_left h.src.lq (by decide : 2≠0))
  unfold phi
  omega

lemma mixed_right (T : Finset ℕ) (h : ∀ r ∈ T, ∃ a, Step N q a r b) :
    T.card ≤ (phi q).divisors.card^2 := by
  rcases T.eq_empty_or_nonempty with g|⟨w,l⟩
  · simp [g]
  obtain ⟨c,p⟩ := h w l
  apply unit_root w (Nat.zero_lt_of_lt p.room) id
  · intro r t
    obtain ⟨a,u⟩ := h r t
    refine ⟨(phi_odd q).mul_right u.unit_b.2,drop_nat u.unit_b.1 ?_⟩
    refine ⟨(a:ℤ)-c,?_⟩
    dsimp
    linear_combination u.cast-p.cast
  intro x l y d
  obtain ⟨_,i⟩ := h x l
  obtain ⟨_,j⟩ := h y d
  exact tiny_diff i.room j.room

#print axioms phi_odd
#print axioms Step.unit_b
#print axioms Step.cast
#print axioms Step.room
#print axioms mixed_right
end
end SigmaThreeMin

/-! The discriminant at a smaller multiplier lies below the square modulus. This rules out all singular roots. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

lemma Step.square_unit (h : Step N q a r b) : (r^2).Coprime (a+1) :=
  ((h.coprime.of_dvd_left (Nat.dvd_mul_right _ _)).of_dvd_right (Nat.dvd_mul_left _ _)).symm

lemma Step.odd_unit (h : Step N q a r b) (n : 36 < N) : (r^2).Coprime 2 := by
  apply Nat.Coprime.pow_left
  apply h.dst.qp.coprime_iff_not_dvd.mpr
  have l := h.dst.lq
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma Step.linear_unit (h : Step N q a r b) (d : disc a < r^2) : (r^2).Coprime (2*q+1) := by
  apply Nat.Coprime.pow_left
  apply h.dst.qp.coprime_iff_not_dvd.mpr
  intro l
  have z : r^2 ∣ (a+1)*(2*q+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd l 2) _
  have e : r^2 ∣ disc a := by
    rw [←Nat.dvd_add_right z,h.conic]
    exact Nat.dvd_mul_left _ _
  exact d.not_ge (Nat.le_of_dvd (good_disc h.src.ap.pos).1 e)

lemma Step.base_lt (h : Step N q a r b) : q < r^2 :=
  h.src.base.trans_lt (Nat.pow_lt_pow_left h.dst.lq (by decide))

lemma mixed_left (n : 36 < N) (T : Finset ℕ)
    (h : ∀ q ∈ T, ∃ b, Step N q a r b ∧ a ≤ q) :
    T.card ≤ (r^2).divisors.card^2 := by
  rcases T.eq_empty_or_nonempty with g|⟨w,l⟩
  · simp [g]
  obtain ⟨c,p,_⟩ := h w l
  apply unit_root (2*w+1) (pow_pos p.dst.qp.pos 2) (fun q => 2*q+1)
  · intro q t
    obtain ⟨b,u,v⟩ := h q t
    have d := (u.src.bound v n).trans (Nat.pow_lt_pow_left u.dst.lq (by decide : 2≠0))
    refine ⟨(u.odd_unit n).mul_right (u.linear_unit d),drop_nat u.square_unit ?_⟩
    refine ⟨4*((b:ℤ)-c),?_⟩
    have u' := u.conic.cast
    have p' := p.conic.cast
    push_cast at u' p' ⊢
    linear_combination u'-p'
  intro x l y d z
  obtain ⟨_,i,_⟩ := h x l
  obtain ⟨_,j,_⟩ := h y d
  apply tiny_diff i.base_lt j.base_lt
  apply drop_nat (p.odd_unit n)
  convert! z using 1
  push_cast
  ring

#print axioms Step.square_unit
#print axioms Step.odd_unit
#print axioms Step.linear_unit
#print axioms Step.base_lt
#print axioms mixed_left
end
end SigmaThreeMin

/-! When all three bases are known, propagate two square moduli backwards. Adapted from our SigmaShape (same prime box). -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

variable {n d e f : ℕ}

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*phi x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (phi x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (phi x) y).mpr d
  simp only [phi,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (phi x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

lemma Step.left_a (h : Step N q a r b) (g : Step N q x r b) : a=x := by
  have u : 0 < phi q := by unfold phi; omega
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right u (h.eq.symm.trans g.eq))

lemma Step.left_q (h : Step N q a r b) (g : Step N x a r b) : q=x := by
  have e := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos a) (h.eq.symm.trans g.eq)
  unfold phi at e
  rcases lt_trichotomy q x with z|z|z
  · have := Nat.pow_le_pow_left z.le 2
    omega
  · exact z
  have := Nat.pow_le_pow_left z.le 2
  omega

#print axioms disjoint
#print axioms Link.back
#print axioms recover
#print axioms recover_unique
#print axioms Step.left_a
#print axioms Step.left_q
end
end SigmaThreeMin

/-! An absolute divisor envelope for all moduli in the prime box. Each base or pair of bases plus one multiplier decodes a unique first pair. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

def env (N : ℕ) := (range (N^5+1)).sup fun m => m.divisors.card

lemma small {m : ℕ} (h : m ≤ N^5) : m.divisors.card^2 ≤ env N^2 :=
  Nat.pow_le_pow_left (le_sup (f:=fun x => x.divisors.card) (mem_range.mpr (by omega : m < N^5+1))) _

lemma env_one (h : 0 < N) : 1 ≤ env N^2 := by
  simpa using small (pow_pos h _ : 1 ≤ N^5)

lemma Row.square (h : Row N q a) : q^2 ≤ N^5 :=
  (Nat.le_mul_of_pos_left _ h.ap.pos).trans h.cap

lemma Row.phi (h : Row N q a) : phi q ≤ N^5 := by
  have u : 3 ≤ a := by
    have s := h.la
    have t := h.ap.two_le
    have v := h.scale
    by_contra! l
    have g := h.square
    have w := h.qp.two_le
    rw [show N=1 by omega,one_pow] at g
    have := Nat.le_self_pow (by decide : 2≠0) q
    omega
  have v := Nat.le_self_pow (by decide : 2≠0) q
  have w := h.qp.pos
  apply le_trans _ ((Nat.mul_le_mul_right _ u).trans h.cap)
  unfold SigmaThreeMin.phi
  omega

lemma Row.disc (h : Row N q a) : disc a ≤ N^5 := by
  have l : 3 ≤ q^2 := le_trans (by decide : 3 ≤ 2^2) (Nat.pow_le_pow_left h.qp.two_le _)
  apply le_trans _ ((Nat.mul_le_mul_left _ l).trans h.cap)
  unfold SigmaThreeMin.disc
  omega

lemma code (R : ℕ → ℕ × ℕ → Prop) (B C : ℕ)
    (u : ∀ i p p', R i p → R i p' → p=p') (b : ∀ i p, R i p → i ≤ B)
    (c : ∀ T : Finset ℕ, (∀ i ∈ T, ∃ p, R i p) → T.card ≤ C) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ C ∧ ∀ i p, R i p → p ∈ S := by
  let T := (range (B+1)).filter (fun i => ∃ p, R i p)
  have h (i) (l : i ∈ T) : ∃ p, R i p := (mem_filter.mp l).2
  have size := c T h
  choose! f g using h
  refine ⟨T.image f,card_image_le.trans size,?_⟩
  intro i p e
  have l : i ∈ T := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (b i p e)),p,e⟩
  exact mem_image.mpr ⟨i,l,u i _ _ (g i l) e⟩

#print axioms small
#print axioms env_one
#print axioms Row.square
#print axioms Row.phi
#print axioms Row.disc
#print axioms code
end
end SigmaThreeMin

/-! Three short lists suffice for all pairs of observations except two bases. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

theorem aa (n : 36 < N) (a b : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 9*env N^2 ∧
      ∀ q r, Step N q a r b → (q,a) ∈ S := by
  let R (i : ℕ) (p : ℕ × ℕ) := ∃ q, Step N q a i b ∧ p=(q,a)
  suffices h : ∃ S : Finset (ℕ × ℕ), S.card ≤ 9*env N^2 ∧ ∀ i p, R i p → p ∈ S by
    obtain ⟨S,g,w⟩ := h
    exact ⟨S,g,fun q r e => w r _ ⟨q,e,rfl⟩⟩
  apply code R (N^2)
  · rintro i _ _ ⟨q,h,rfl⟩ ⟨v,g,rfl⟩
    rw [h.left_q g]
  · rintro i _ ⟨_,h,_⟩
    exact h.dst.base
  intro T h
  rcases T.eq_empty_or_nonempty with z|⟨w,l⟩
  · simp [z]
  obtain ⟨_,_,p,_⟩ := h w l
  have d := good_disc p.src.ap.pos
  apply le_trans _ (Nat.mul_le_mul_left 9 (small p.src.disc))
  apply pell n p.dst.la d.2 d.1
  intro t u
  obtain ⟨_,q,g,_⟩ := h t u
  have := g.src.qp.pos
  exact ⟨g.dst.qp,g.dst.base,2*q+1,by omega,g.conic⟩

theorem aq (n : 36 < N) (a r : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧
      ∀ q b, Step N q a r b → a ≤ q → (q,a) ∈ S := by
  let T := (range (N^2+1)).filter (fun q => ∃ b, Step N q a r b ∧ a ≤ q)
  refine ⟨T.image (fun q => (q,a)),card_image_le.trans ?_,?_⟩
  · rcases T.eq_empty_or_nonempty with z|⟨w,l⟩
    · simp [z]
    obtain ⟨_,p,_⟩ := (mem_filter.mp l).2
    exact (mixed_left n T (fun _ h => (mem_filter.mp h).2)).trans (small p.dst.square)
  intro q b h z
  exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.src.base),b,h,z⟩,rfl⟩

theorem qa (N q b : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧
      ∀ a r, Step N q a r b → (q,a) ∈ S := by
  let R (i : ℕ) (p : ℕ × ℕ) := ∃ a, Step N q a i b ∧ p=(q,a)
  suffices h : ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧ ∀ i p, R i p → p ∈ S by
    obtain ⟨S,g,w⟩ := h
    exact ⟨S,g,fun a r e => w r _ ⟨a,e,rfl⟩⟩
  apply code R (N^2)
  · rintro i _ _ ⟨a,h,rfl⟩ ⟨v,g,rfl⟩
    rw [h.left_a g]
  · rintro i _ ⟨_,h,_⟩
    exact h.dst.base
  intro T h
  rcases T.eq_empty_or_nonempty with z|⟨w,l⟩
  · simp [z]
  obtain ⟨_,_,p,_⟩ := h w l
  apply le_trans _ (small p.src.phi)
  apply mixed_right (N:=N) (b:=b)
  intro t u
  obtain ⟨_,a,g,_⟩ := h t u
  exact ⟨a,g⟩

#print axioms aa
#print axioms aq
#print axioms qa
end
end SigmaThreeMin

/-! With two observed bases, either use the last multiplier and one more square root or decode all three bases. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

theorem qqa (N q r c : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧
      ∀ a b s, Step N q a r b → Step N r b s c → (q,a) ∈ S := by
  let R (i : ℕ) (p : ℕ × ℕ) := ∃ a b, Step N q a r b ∧ Step N r b i c ∧ p=(q,a)
  suffices h : ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧ ∀ i p, R i p → p ∈ S by
    obtain ⟨S,g,w⟩ := h
    exact ⟨S,g,fun a b s e l => w s _ ⟨a,b,e,l,rfl⟩⟩
  apply code R (N^2)
  · rintro i _ _ ⟨a,b,h,g,rfl⟩ ⟨v,z,h',g',rfl⟩
    obtain rfl := g.left_a g'
    rw [h.left_a h']
  · rintro i _ ⟨_,_,_,h,_⟩
    exact h.dst.base
  intro T h
  rcases T.eq_empty_or_nonempty with z|⟨w,l⟩
  · simp [z]
  obtain ⟨_,_,_,_,p,_⟩ := h w l
  apply le_trans _ (small p.src.phi)
  apply mixed_right (N:=N) (b:=c)
  intro t u
  obtain ⟨_,_,b,_,g,_⟩ := h t u
  exact ⟨b,g⟩

theorem qqq (n : 36 < N) (q r s : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ env N^2 ∧
      ∀ a b c, Step N q a r b → Step N r b s c → r%3=2 → s%3=2 → (q,a) ∈ S := by
  by_cases w : ∃ a b c, Step N q a r b ∧ Step N r b s c
  · obtain ⟨x,y,z,h,g⟩ := w
    refine ⟨{(q,x)},by rw [card_singleton]; exact env_one (by omega),?_⟩
    intro a b c h' g' u v
    have e : a=x := recover_unique h.src.lq h.dst.lq g.dst.lq h.dst.qp u g.dst.qp v
      h'.src.cap h.src.cap (b:=b) (c:=c) (e:=y) (f:=z) h'.eq g'.eq h.eq g.eq
    rw [e]
    exact mem_singleton_self _
  exact ⟨∅,Nat.zero_le _,fun a b c h g => (w ⟨a,b,c,h,g⟩).elim⟩

#print axioms qqa
#print axioms qqq
end
end SigmaThreeMin

/-! A uniform bound from three consecutive minima. The third observation is only needed when the first two observations are both bases. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

theorem three (n : 36 < N) (x y z : ℕ) :
    ∃ S : Finset (ℕ × ℕ), S.card ≤ 13*env N^2 ∧
      ∀ q a r b s c, Step N q a r b → Step N r b s c → r%3=2 → s%3=2 →
        min q a=x → min r b=y → min s c=z → (q,a) ∈ S := by
  obtain ⟨U,hU,f⟩ := aa n x y
  obtain ⟨V,hV,g⟩ := aq n x y
  obtain ⟨W,hW,h⟩ := qa N x y
  obtain ⟨X,hX,i⟩ := qqa N x y z
  obtain ⟨Y,hY,j⟩ := qqq n x y z
  refine ⟨U ∪ V ∪ W ∪ X ∪ Y,?_,?_⟩
  · have h1 := card_union_le U V
    have h2 := card_union_le (U ∪ V) W
    have h3 := card_union_le (U ∪ V ∪ W) X
    have h4 := card_union_le (U ∪ V ∪ W ∪ X) Y
    omega
  intro q a r b s c e l u v e1 e2 e3
  subst x y z
  -- The five lists were chosen before the orientations were known.
  simp only [mem_union]
  rcases le_total a q with m|m <;> rcases le_total b r with k|k
  · simp only [min_eq_right m,min_eq_right k] at f g h i j
    exact .inl (.inl (.inl (.inl (f q r e))))
  · simp only [min_eq_right m,min_eq_left k] at f g h i j
    exact .inl (.inl (.inl (.inr (g q b e m))))
  · simp only [min_eq_left m,min_eq_right k] at f g h i j
    exact .inl (.inl (.inr (h a r e)))
  simp only [min_eq_left m,min_eq_left k] at f g h i j
  rcases le_total c s with w|w
  · simp only [min_eq_right w] at f g h i j
    exact .inl (.inr (i a b s e l))
  simp only [min_eq_left w] at f g h i j
  exact .inr (j a b c e l u v)

#print axioms three
end
end SigmaThreeMin

/-! The elementary divisor estimate used in the parent reduction, from the LTS Wiki, followed by its uniform form. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton,hsmall,ite_true,card_singleton,pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton,hsmall,ite_false,card_empty,pow_zero,one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

lemma slow (h : ℕ) (l : 0 < h) :
    ∃ T : ℕ, ∀ N ≥ T, (13*env N^2)^h ≤ N := by
  obtain ⟨C,_,g⟩ := exists_card_divisors_pow_le (k:=2*(h*6)) (by omega)
  refine ⟨13^(h*6)*C,?_⟩
  intro N n
  obtain ⟨m,b,u⟩ := exists_mem_eq_sup (range (N^5+1))
    ⟨0,mem_range.mpr (Nat.succ_pos _)⟩ (fun z => z.divisors.card)
  have e : m ≤ N^5 := Nat.le_of_lt_succ (mem_range.mp b)
  apply (Nat.pow_le_pow_iff_left (by decide : 6≠0)).mp
  rw [←pow_mul,mul_pow,←pow_mul,env,u]
  calc
    _ ≤ 13^(h*6)*(C*N^5) := Nat.mul_le_mul_left _ ((g m).trans (Nat.mul_le_mul_left _ e))
    _ = 13^(h*6)*C*N^5 := by rw [mul_assoc]
    _ ≤ N*N^5 := Nat.mul_le_mul_right _ n
    _ = N^6 := by ring

#print axioms succ_pow_le
#print axioms card_divisors_pow_le
#print axioms card_divisors_pow_le'
#print axioms exists_card_divisors_pow_le
#print axioms slow
end
end SigmaThreeMin

/-! Three observed minima leave a subpolynomial number of starting pairs, uniformly in the observations and without a prescribed orientation. -/

namespace SigmaThreeMin
noncomputable section
open Finset
open scoped Classical

variable {N q a r b s c x y z i j D A M u v t w : ℕ}

theorem list_bound :
    ∀ h : ℕ, 0 < h → ∃ T : ℕ, ∀ N ≥ T, ∀ x y z : ℕ,
    ∃ S : Finset (ℕ × ℕ), S.card^h ≤ N ∧
    ∀ q a r b s c : ℕ,
      q.Prime → a.Prime → r.Prime → b.Prime → s.Prime → c.Prime →
      N < q → N < a → N < r → N < b → N < s → N < c →
      a*q^2 ≤ N^5 → b*r^2 ≤ N^5 → c*s^2 ≤ N^5 →
      r%3=2 → s%3=2 →
      b*r^2+1=(a+1)*(q^2+q+1) → c*s^2+1=(b+1)*(r^2+r+1) →
      min q a=x → min r b=y → min s c=z → (q,a) ∈ S := by
  intro h p
  obtain ⟨T,v⟩ := slow h p
  refine ⟨max 37 T,?_⟩
  intro N n x y z
  obtain ⟨S,l,w⟩ := three (N:=N) (by omega) x y z
  refine ⟨S,(Nat.pow_le_pow_left l h).trans (v N (by omega)),?_⟩
  intro q a r b s c pq pa pr pb ps pc nq na nr nb ns nc a1 a2 a3 m m' e e'
  have u : Row N r b := ⟨pr,pb,nr,nb,a2⟩
  exact w q a r b s c ⟨⟨pq,pa,nq,na,a1⟩,u,e⟩ ⟨u,⟨ps,pc,ns,nc,a3⟩,e'⟩ m m'

#print axioms list_bound
end
end SigmaThreeMin
