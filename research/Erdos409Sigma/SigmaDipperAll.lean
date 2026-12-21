import Mathlib

/-! A descent for the cubic of two squared primes. The affine rational zero is unique. -/

/- The rational and primitive models of the curve. -/

/- Square parts of a rational fraction. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma cancel_sq (ha : 0< a) (h : IsSquare (a^2*b)) : IsSquare b := by
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp h
  rw [← Rat.isSquare_natCast_iff, isSquare_iff_exists_sq]
  refine ⟨(s : ℚ) / a, ?_⟩
  have ht : (a:ℚ)^2 * b = (s:ℚ)^2 := by exact_mod_cast hs
  rw [div_pow, ← ht, mul_div_cancel_left₀ _ (by positivity)]

lemma gcd_square (ha : 0< a) (h : IsSquare (a*b)) :
    IsSquare (Nat.gcd a b * a) := by
  let g := Nat.gcd a b
  have hg : 0< g := Nat.gcd_pos_of_pos_left _ ha
  have hc := Nat.coprime_div_gcd_div_gcd hg
  have hl : g * (a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hr : g * (b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hh : IsSquare (g^2 * (a/g*(b/g))) := by
    rwa [show g^2 * (a/g*(b/g)) = (g*(a/g))*(g*(b/g)) by ring, hl, hr]
  obtain ⟨s,hs⟩ := (isSquare_iff_exists_sq _).mp (cancel_sq hg hh)
  have hu : IsUnit (GCDMonoid.gcd (a/g) (b/g)) := by
    change IsUnit (Nat.gcd _ _)
    rw [hc.gcd_eq_one]
    exact isUnit_one
  obtain ⟨f,hf⟩ := exists_eq_pow_of_mul_eq_pow hu hs
  refine (isSquare_iff_exists_sq _).mpr ⟨g*f, ?_⟩
  change g*a = _
  rw [mul_pow, ← hf, sq, mul_assoc, hl]

lemma sq_from_coprime (ha : 0< a) (hc : a.Coprime b) (h : IsSquare (a*b)) :
    IsSquare a := by
  simpa [hc.gcd_eq_one] using gcd_square ha h

lemma cast_sq {m : ℕ} (h : IsSquare m) (j : ℕ) :
    IsSquare (m : ZMod j) := h.map (Nat.castRingHom _)

#print axioms cancel_sq
#print axioms gcd_square
#print axioms sq_from_coprime
#print axioms cast_sq
end
end SigmaDipper

/- Two-adic conditions for the first descent. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

def form (a b : ℕ) := 4*a^2+a*b+4*b^2

lemma four_of_even (h : IsSquare (a*b*form a b)) (he : 2 ∣ a) (ho : ¬2 ∣ b) :
    4 ∣ a := by
  have hsmall : ∀ i j l : ZMod 16, i.val%2 = 0 → j.val%2 ≠ 0 →
      i*j*(4*i^2+i*j+4*j^2) = l^2 → i.val%4 = 0 := by decide +kernel
  obtain ⟨c,hc⟩ := (isSquare_iff_exists_sq _).mp h
  have hh := hsmall a b c
  simp only [ZMod.val_natCast] at hh
  have ht : (a : ZMod 16)*b*(4*(a:ZMod 16)^2+a*b+4*(b:ZMod 16)^2) =
      (c:ZMod 16)^2 := by
    simpa [form] using congrArg (fun m : ℕ => (m:ZMod 16)) hc
  specialize hh (by omega) (by omega) ht
  omega

lemma form_sq_left (ha : 0< a) (hc : a.Coprime b) (h : IsSquare (a*b*form a b)) :
    IsSquare a := by
  rw [mul_assoc] at h
  let d := Nat.gcd a (b*form a b)
  have hd : d ∣ a := Nat.gcd_dvd_left _ _
  have he : d ∣ form a b :=
    (hc.of_dvd_left hd).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
  have hf : d ∣ 4 := by
    have hl : d ∣ 4*a^2+a*b := by
      rw [show 4*a^2+a*b = a*(4*a+b) by ring]
      exact dvd_mul_of_dvd_left hd _
    exact ((hc.of_dvd_left hd).pow_right 2).dvd_of_dvd_mul_right
      ((Nat.dvd_add_right hl).mp he)
  have hs : IsSquare (d*a) := gcd_square ha h
  have : d=1 ∨ d=2 ∨ d=4 := by
    have hit : ∀ j ≤ 4, j ∣ 4 → j=1 ∨ j=2 ∨ j=4 := by decide
    exact hit _ (Nat.le_of_dvd (by decide) hf) hf
  rcases this with h1 | h2 | h4
  · simpa [h1] using hs
  · have he2 : 2 ∣ a := h2 ▸ hd
    have ho : ¬2 ∣ b := fun e => by
      have w : 2 ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd he2 e
      omega
    have h4a := four_of_even (by rwa [mul_assoc]) he2 ho
    have hw : 4 ∣ form a b :=
      dvd_add (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h4a _)) (dvd_mul_right _ _)
    have hn : 4 ∣ d := Nat.dvd_gcd h4a (dvd_mul_of_dvd_right hw _)
    omega
  · apply cancel_sq (a:=2) (by decide)
    simpa [h4] using hs

#print axioms four_of_even
#print axioms form_sq_left
end
end SigmaDipper

/- Primitive integral model of the rational cubic. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

structure Point (a b w : ℕ) : Prop where
  ap : 0< a
  bp : 0< b
  cp : a.Coprime b
  eqn : w^2 = 4*a^4+a^2*b^2+4*b^4

lemma Point.wp (h : Point a b w) : 0< w := by
  have := h.ap
  by_contra! e
  have hw := h.eqn
  rw [Nat.eq_zero_of_le_zero e] at hw
  have : 0<4*a^4+a^2*b^2+4*b^4 := by positivity
  omega

lemma Point.swap (h : Point a b w) : Point b a w :=
  ⟨h.bp,h.ap,h.cp.symm, by rw [h.eqn]; ring⟩

def cubic (t : ℚ) := t*(4*t^2+t+4)

lemma of_values (hu : 0< u) (hv : 0< v) (hc : u.Coprime v)
    (hs : IsSquare (u*v*form u v)) :
    ∃ a b w : ℕ, Point a b w ∧ u=a^2 ∧ v=b^2 := by
  obtain ⟨a,rfl⟩ := (isSquare_iff_exists_sq _).mp (form_sq_left hu hc hs)
  have hs' : IsSquare (v*a^2*form v (a^2)) := by
    rwa [show v*a^2*form v (a^2) = a^2*v*form (a^2) v by unfold form; ring]
  obtain ⟨b,rfl⟩ := (isSquare_iff_exists_sq _).mp (form_sq_left hv hc.symm hs')
  have ha : 0< a := Nat.pos_of_ne_zero fun e => by simp [e] at hu
  have hb : 0< b := Nat.pos_of_ne_zero fun e => by simp [e] at hv
  have ht : IsSquare (form (a^2) (b^2)) :=
    cancel_sq (a:=a*b) (by positivity) (by rwa [mul_pow])
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp ht
  refine ⟨a,b,w,⟨ha,hb,?_,?_⟩,rfl,rfl⟩
  · exact (hc.of_dvd_left (dvd_pow_self a (by decide : 2 ≠ 0))).of_dvd_right
      (dvd_pow_self b (by decide : 2 ≠ 0))
  · rw [← hw]; unfold form; ring

lemma model (hq : 0< q) (hs : IsSquare (cubic q)) :
    ∃ a b w : ℕ, Point a b w ∧ q = (a:ℚ)^2/b^2 := by
  let u := q.num.natAbs
  let v := q.den
  have hn : 0< q.num := Rat.num_pos.mpr hq
  have hu : 0< u := Int.natAbs_pos.mpr hn.ne'
  have hv : 0< v := q.den_pos
  have hq' : q = (u:ℚ)/v := by
    have ht : (u:ℚ) = q.num := by
      have eq : (u:ℤ) = q.num := by unfold u; omega
      exact_mod_cast eq
    rw [ht]
    exact (Rat.num_div_den _).symm
  have ht : IsSquare (u*v*form u v) := by
    rw [← Rat.isSquare_natCast_iff]
    have he : ((u*v*form u v:ℕ):ℚ) = cubic q * ((v:ℚ)^2 * (v:ℚ)^2) := by
      rw [hq']
      unfold cubic form
      push_cast
      field_simp
    rw [he]
    exact hs.mul (IsSquare.mul_self _)
  obtain ⟨a,b,w,h,hu',hv'⟩ := of_values hu hv q.reduced ht
  exact ⟨a,b,w,h,by rw [hq',hu',hv']; push_cast; rfl⟩

#print axioms Point.wp
#print axioms Point.swap
#print axioms of_values
#print axioms model
end
end SigmaDipper

/- Translate by the rational point over t = 1. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma Point.lower (h : Point a b w) (hne : a≠b) : 3*a*b< w := by
  have hu : a^2≠b^2 := fun he => hne ((Nat.pow_left_injective (by decide : 2≠0)) he)
  have hp : 0<((a:ℤ)^2-(b:ℤ)^2)^2 := by
    have ht : (a:ℤ)^2-(b:ℤ)^2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hu)
    exact sq_pos_of_ne_zero ht
  have hh : (3*a*b)^2< w^2 := by
    rw [h.eqn]
    zify
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hh

lemma Point.large (h : Point a b w) : a^2+b^2 ≤ w := by
  apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
  rw [h.eqn]
  zify
  nlinarith [sq_nonneg ((a:ℤ)^2-(b:ℤ)^2)]

lemma rotate_rat {p s m : ℚ} (hw : m^2=4*p^4+p^2*s^2+4*s^4)
    (hp : m+3*p*s≠0) :
    IsSquare (cubic ((m-3*p*s)/(m+3*p*s))) := by
  have hr : (m-3*p*s)*(m+3*p*s) = 4*(p^2-s^2)^2 := by linear_combination hw
  have ht : 4*(m-3*p*s)^2+(m-3*p*s)*(m+3*p*s)+4*(m+3*p*s)^2 =
      36*(p^2+s^2)^2 := by linear_combination 9*hw
  rw [isSquare_iff_exists_sq]
  refine ⟨12*(p^2-s^2)*(p^2+s^2)/(m+3*p*s)^2, ?_⟩
  unfold cubic
  field_simp
  linear_combination (4*(m-3*p*s)^2+(m-3*p*s)*(m+3*p*s)+4*(m+3*p*s)^2)*hr +
    4*(p^2-s^2)^2*ht

lemma Point.rotate (h : Point a b w) (hne : a≠b) :
    ∃ x y z, Point x y z ∧ x< y ∧
      (w-3*a*b)*y^2=(w+3*a*b)*x^2 := by
  have hp := h.lower hne
  have ha := h.ap
  have hb := h.bp
  have hn : 0<(w:ℚ)-3*a*b := sub_pos.mpr (by exact_mod_cast hp)
  have hx := rotate_rat (p:=a) (s:=b) (m:=w) (by exact_mod_cast h.eqn) (by positivity)
  obtain ⟨x,y,z,hh,he⟩ := model (by positivity) hx
  have hy := hh.bp
  have hm : (w-3*a*b)*y^2=(w+3*a*b)*x^2 := by
    have hi := (div_eq_div_iff (by positivity) (by positivity)).mp he
    rw [mul_comm ((x:ℚ)^2)] at hi
    have ht : ((w-3*a*b:ℕ):ℚ)*y^2=((w:ℚ)+3*a*b)*x^2 := by
      rw [Nat.cast_sub hp.le]
      push_cast
      exact hi
    exact_mod_cast ht
  refine ⟨x,y,z,hh,?_,hm⟩
  by_contra! hv
  have hs := Nat.pow_le_pow_left hv 2
  have hi := Nat.mul_le_mul_left (w+3*a*b) hs
  have hl : w-3*a*b< w+3*a*b := by
    have : 0<3*a*b := by positivity
    omega
  have : (w-3*a*b)*y^2 < (w+3*a*b)*y^2 := Nat.mul_lt_mul_of_pos_right hl (by positivity)
  omega

#print axioms Point.lower
#print axioms Point.large
#print axioms rotate_rat
#print axioms Point.rotate
end
end SigmaDipper

/- Reduce the parity choice with controlled height. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

structure Ready (a b w : ℕ)  : Prop extends Point a b w where
  ev : 2 ∣ a
  od : ¬2 ∣ b

lemma odd_restrict (ht : ¬2 ∣ t) (htw : t< w)
    (h : (w-t)*y^2=(w+t)*x^2) (hx : ¬2 ∣ x) (hy : ¬2 ∣ y) : False := by
  have h4 : ∀ j : ℕ, ¬2 ∣ j → ∃ k, j^2 = 4*k+1 := by
    intro j hj
    obtain ⟨l,hl⟩ : Odd j := by rw [Nat.odd_iff]; omega
    exact ⟨l^2+l,by rw [hl]; ring⟩
  obtain ⟨s,hs⟩ := h4 x hx
  obtain ⟨r,hr⟩ := h4 y hy
  rw [hs,hr] at h
  have hh : w-t+4*((w-t)*r) = w+t+4*((w+t)*s) := by
    linear_combination h
  omega

lemma Point.not_both (h : Point a b w) (ha : 2 ∣ a) : ¬2 ∣ b := by
  intro hb
  have : 2 ∣ 1 := h.cp.gcd_eq_one ▸ Nat.dvd_gcd ha hb
  omega

lemma Point.prepare (h : Point a b w) (hne : a≠b) :
    ∃ x y z, Ready x y z ∧ x^2+y^2 ≤ 2*w := by
  by_cases ha : 2 ∣ a
  · exact ⟨a,b,w,⟨h,ha,h.not_both ha⟩,by have := h.large; omega⟩
  by_cases hb : 2 ∣ b
  · exact ⟨b,a,w,⟨h.swap,hb,ha⟩,by have := h.large; omega⟩
  obtain ⟨x,y,z,hh,_,he⟩ := h.rotate hne
  have hdx : x^2 ∣ w-3*a*b :=
    (hh.cp.pow 2 2).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_left (x^2) (w+3*a*b))
  have hdy : y^2 ∣ w+3*a*b :=
    (hh.cp.symm.pow 2 2).dvd_of_dvd_mul_right (he ▸ dvd_mul_left (y^2) (w-3*a*b))
  have hl := h.lower hne
  have hs := Nat.le_of_dvd (by omega) hdx
  have hr := Nat.le_of_dvd (by omega) hdy
  by_cases hx : 2 ∣ x
  · exact ⟨x,y,z,⟨hh,hx,hh.not_both hx⟩,by omega⟩
  have hin : ¬2 ∣ 3*a*b := by
    simp [Nat.prime_two.dvd_mul,ha,hb]
  have hy : 2 ∣ y := Classical.byContradiction fun e => odd_restrict hin hl he hx e
  exact ⟨y,x,z,⟨hh.swap,hy,hx⟩,by omega⟩

#print axioms odd_restrict
#print axioms Point.not_both
#print axioms Point.prepare
end
end SigmaDipper

/- The second descent requires only the possible divisors of 441. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

def plus (a b w : ℕ) := 8*a^2+b^2+4*w
def minus (a b w : ℕ) := 4*w-(8*a^2+b^2)

lemma Ready.prod (h : Ready a b w) :
    plus a b w * minus a b w = 63*b^4 ∧
    plus a b w = minus a b w + 2*(8*a^2+b^2) := by
  have hh : (4*w)^2=(8*a^2+b^2)^2+63*b^4 := by
    rw [mul_pow,h.eqn]; ring
  have hl : 8*a^2+b^2 ≤ 4*w :=
    le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) (by omega)
  unfold plus minus
  constructor
  · zify [hl] at hh ⊢
    linarith
  · omega

lemma Ready.gcd_bound (h : Ready a b w) :
    Nat.gcd (plus a b w) (7*minus a b w) ∣ 441 := by
  let d := Nat.gcd (plus a b w) (minus a b w)
  have hl : d ∣ plus a b w := Nat.gcd_dvd_left _ _
  have hr : d ∣ minus a b w := Nat.gcd_dvd_right _ _
  have hd : d ∣ 2*(8*a^2+b^2) := (Nat.dvd_add_right hr).mp (h.prod.2 ▸ hl)
  have hb : Nat.Coprime 2 b := Nat.coprime_two_left.mpr (by
    rw [Nat.odd_iff]
    have := h.od
    omega)
  have hc : (8*a^2+b^2).Coprime b := by
    rw [show 8*a^2+b^2=2^3*a^2+b*b by ring, Nat.coprime_add_mul_left_left]
    exact (hb.pow_left 3).mul_left (h.cp.pow_left 2)
  have he : d.Coprime b := (hb.mul_left hc).of_dvd_left hd
  have hf : d ∣ 63 := (he.pow_right 4).dvd_of_dvd_mul_right
    (h.prod.1 ▸ dvd_mul_of_dvd_left hl (minus a b w))
  have ht : Nat.gcd (plus a b w) (7*minus a b w) ∣ 7*d := by
    unfold d
    rw [← Nat.gcd_mul_left]
    exact Nat.dvd_gcd
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
  exact ht.trans (Nat.mul_dvd_mul_left 7 hf)

lemma square_test (hd : d ∣ 441) (hu : u%8=1) (hs : IsSquare (d*u)) :
    IsSquare u := by
  obtain ⟨x,hx⟩ := (isSquare_iff_exists_sq _).mp hs
  have he : d%8=(x%8)*(x%8)%8 := by
    rw [← Nat.mul_mod, ← sq, ← hx, Nat.mul_mod d u, hu, mul_one, Nat.mod_mod]
  have hd' : d=1 ∨ d=9 ∨ d=49 ∨ d=441 := by
    have hk : ∀ j : Fin 442, j.val ∣ 441 → ∀ i : Fin 8,
        j.val%8=i.val*i.val%8 → j.val=1 ∨ j.val=9 ∨ j.val=49 ∨ j.val=441 :=
      by decide +kernel
    have hl := Nat.le_of_dvd (by decide : 0 < 441) hd
    exact hk ⟨d,by omega⟩ hd ⟨x%8,by omega⟩ he
  have hh : ∃ r : ℕ, 0< r ∧ d=r^2 := by
    rcases hd' with h|h|h|h
    · exact ⟨1,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨7,by decide,h⟩
    · exact ⟨21,by decide,h⟩
  obtain ⟨r,hr,rfl⟩ := hh
  exact cancel_sq hr ((isSquare_iff_exists_sq _).mpr ⟨x,hx⟩)

#print axioms Ready.prod
#print axioms Ready.gcd_bound
#print axioms square_test
end
end SigmaDipper

/- A lift to the positive square class on the isogenous curve. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma Ready.sq (h : Ready a b w) : IsSquare (plus a b w) := by
  have ha := h.ev
  have hb := h.od
  have hw : 2 ∣ w := by
    have ht : 2 ∣ w^2 := by
      rw [h.eqn]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (by decide) _)
        (dvd_mul_of_dvd_left (ha.trans (dvd_pow_self a (by decide : 2≠0))) _))
        (dvd_mul_of_dvd_left (by decide) _)
    exact Nat.prime_two.dvd_of_dvd_pow ht
  have hu : plus a b w%8=1 := by
    have ht : b^2%8=1 := by
      rw [_root_.sq,Nat.mul_mod]
      have e : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
      rcases e with e|e|e|e <;> rw [e]
    unfold plus
    omega
  apply square_test h.gcd_bound hu
  apply gcd_square (by omega)
  exact (isSquare_iff_exists_sq _).mpr ⟨21*b^2,by
    rw [mul_left_comm, h.prod.1]
    ring⟩

lemma Ready.lift (h : Ready a b w) :
    ∃ z : ℕ, 0< z ∧ z^2 = 8*a^2+b^2+4*w := by
  obtain ⟨z,hz⟩ := (isSquare_iff_exists_sq _).mp h.sq
  refine ⟨z,?_,hz.symm⟩
  have := h.bp
  have hp : 0< plus a b w := by unfold plus; positivity
  rw [hz] at hp
  exact Nat.pos_of_ne_zero fun e => by simp [e] at hp

#print axioms Ready.sq
#print axioms Ready.lift
end
end SigmaDipper

/- The halving identities, with positive square roots. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma halve_rat {p b w z : ℚ} (hp : 0< p) (hb : 0< b) (hw : 0< w) (hz : 0< z)
    (hc : w^2=4*p^4+p^2*b^2+4*b^4) (hd : z^2=8*p^2+b^2+4*w) :
    ∃ t : ℚ, 0< t ∧ IsSquare (cubic t) ∧
      (4*t^2+t+4)*b^2=z^2*t ∧ b^2*(t^2-1)=z*p*t := by
  let t := (2*p^2+w+z*p)/(2*b^2)
  have ht : 0< t := by unfold t; positivity
  have h1 : 2*b^2*t=2*p^2+w+z*p := mul_div_cancel₀ _ (by positivity)
  have h2 : b^2*(t^2-1)=z*p*t := by
    apply mul_left_cancel₀ (show (4:ℚ)*b^2≠0 by positivity)
    linear_combination (2*b^2*t+2*p^2+w-z*p)*h1 + hc - p^2*hd
  have h3 : (4*t^2+t+4)*b^2=z^2*t := by
    linear_combination 4*t*h1 - 4*h2 - t*hd
  refine ⟨t,ht,?_,h3,h2⟩
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨t*z/b, ?_⟩
  unfold cubic
  rw [div_pow (t*z) b,eq_div_iff (by positivity)]
  linear_combination t*h3

lemma halve_clear {a b x y z k : ℚ}
    (hb : 0< b) (hx : 0< x) (hy : 0< y) (hz : 0< z) (hk : 0< k)
    (hc : k^2 = 4*x^4+x^2*y^2+4*y^4)
    (h1 : (4*(x^2/y^2)^2+x^2/y^2+4)*b^2=z^2*(x^2/y^2))
    (h2 : b^2*((x^2/y^2)^2-1)=z*a*(x^2/y^2)) :
    b*x^4=b*y^4+k*a*x*y := by
  have h3 : k*b=z*x*y := by
    have he : (k*b)^2=(z*x*y)^2 := by
      field_simp at h1
      linear_combination h1 + b^2*hc
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp he
  apply mul_left_cancel₀ hb.ne'
  field_simp at h2
  linear_combination h2 - a*x*y*h3

#print axioms halve_rat
#print axioms halve_clear
end
end SigmaDipper

/- An integral relation between the new and old coordinates. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma Ready.halve (h : Ready a b w) :
    ∃ x y k, Point x y k ∧ y< x ∧ b*x^4=b*y^4+k*a*x*y := by
  obtain ⟨z,hz,he⟩ := h.lift
  obtain ⟨t,ht,hs,h1,h2⟩ := halve_rat (p:=a) (b:=b) (w:=w) (z:=z)
    (by exact_mod_cast h.ap) (by exact_mod_cast h.bp)
    (by exact_mod_cast h.toPoint.wp) (by exact_mod_cast hz) (by exact_mod_cast h.eqn)
    (by exact_mod_cast he)
  obtain ⟨x,y,k,hk,rfl⟩ := model ht hs
  have hh : b*x^4=b*y^4+k*a*x*y := by
    have hn := halve_clear (k:=k) (by exact_mod_cast h.bp)
      (by exact_mod_cast hk.ap) (by exact_mod_cast hk.bp)
      (by exact_mod_cast hz) (by exact_mod_cast hk.wp) (by exact_mod_cast hk.eqn) h1 h2
    exact_mod_cast hn
  refine ⟨x,y,k,hk,?_,hh⟩
  have ha := h.ap
  have hx := hk.ap
  have hy := hk.bp
  have hw := hk.wp
  have hl : 0< k*a*x*y := by positivity
  by_contra! hle
  have := Nat.mul_le_mul_left b (Nat.pow_le_pow_left hle 4)
  omega

lemma halves_dvd (h : Point x y k) (he : b*x^4=b*y^4+k*a*x*y) : x*y ∣ b := by
  apply h.cp.mul_dvd_of_dvd_of_dvd
  · apply (h.cp.pow_right 4).dvd_of_dvd_mul_right
    have ht : x ∣ k*a*x*y := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    exact (Nat.dvd_add_left ht).mp (he ▸
      dvd_mul_of_dvd_right (dvd_pow_self x (by decide : 4≠0)) b)
  · apply (h.cp.symm.pow_right 4).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 4≠0)) _)
      (dvd_mul_left _ _)

lemma eliminant {R : Type*} [CommRing R] (x y k b : R)
    (h1 : b*x^4=b*y^4) (h2 : b*k^2=0) (h3 : k^2=4*x^4+x^2*y^2+4*y^4) :
    63*b*y^8=0 := by
  linear_combination (8*y^4-x^2*y^2)*h2 - b*(8*y^4-x^2*y^2)*h3 +
    (4*x^2*y^2-31*y^4)*h1

#print axioms Ready.halve
#print axioms halves_dvd
#print axioms eliminant
end
end SigmaDipper

/- A denominator estimate for the halving map. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma denominator (h : Point x y k) (he : b*x^4=b*y^4+k*a*x*y) :
    k*(x*y) ∣ 63*b := by
  let d := k*(x*y)
  have h1 : (b:ZMod d)*x^4=(b:ZMod d)*y^4 := by
    have ht : ((k*a*x*y:ℕ):ZMod d)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr
      ⟨a,by unfold d; ring⟩
    have hs := congrArg (fun x : ℕ => (x:ZMod d)) he
    rw [Nat.cast_add, ht, add_zero] at hs
    simpa using hs
  have h2 : (b:ZMod d)*k^2=0 := by
    have hn : d ∣ b*k^2 := by
      obtain ⟨m,hm⟩ := halves_dvd h he
      exact ⟨m*k,by rw [hm]; unfold d; ring⟩
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hn
  have h3 : (k:ZMod d)^2=4*(x:ZMod d)^4+(x:ZMod d)^2*(y:ZMod d)^2+4*(y:ZMod d)^4 := by
    simpa using congrArg (fun x : ℕ => (x:ZMod d)) h.eqn
  have hl : d ∣ 63*b*y^8 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact eliminant _ _ _ _ h1 h2 h3
  have hr : d ∣ 63*b*x^8 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    exact eliminant _ _ _ _ h1.symm h2 (by rw [h3]; ring)
  have hg := Nat.dvd_gcd hr hl
  rwa [Nat.gcd_mul_left,(h.cp.pow 8 8).gcd_eq_one,mul_one] at hg

lemma small_check (h : Point x y k) (hy : y< x) : 8≤ x := by
  by_contra! hx
  have hl : k^2≤4*7^4+7^2*7^2+4*7^4 := by
    rw [h.eqn]
    have h1 : x≤7 := by omega
    have h2 : y≤7 := by omega
    gcongr
  have hk : k<148 := lt_of_pow_lt_pow_left₀ 2 (by positivity) (by omega)
  have ht : ∀ i j : Fin 8, 0< j.val → j.val< i.val → ∀ m : Fin 148,
      m.val^2≠4*i.val^4+i.val^2*j.val^2+4*j.val^4 := by decide +kernel
  exact ht ⟨x,hx⟩ ⟨y,by omega⟩ h.bp hy ⟨k,hk⟩ h.eqn

#print axioms denominator
#print axioms small_check
end
end SigmaDipper

/- A strict descent in a square norm. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma drop (h : Point x y k) (hy : y< x) (hb : 0< b)
    (he : b*x^4=b*y^4+k*a*x*y) : 2*k< b^2 := by
  have hd := Nat.le_of_dvd (show 0<63*b by positivity) (denominator h he)
  have hk : 2*x^2 ≤ k := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity)
    rw [h.eqn]
    nlinarith
  have hx := small_check h hy
  have hr : 1≤ y := h.bp
  have ht : 7938< k * (x*y)^2 := by
    calc
      7938 < (2*8^2)*(8*1)^2 := by decide
      _ ≤ (2*x^2)*(x*y)^2 := by gcongr
      _ ≤ k*(x*y)^2 := Nat.mul_le_mul_right _ hk
  have hu := Nat.mul_lt_mul_of_pos_left ht h.wp
  have hv := Nat.pow_le_pow_left hd 2
  nlinarith only [hu,hv]

lemma Ready.descent (h : Ready a b w) :
    ∃ x y z, Ready x y z ∧ x^2+y^2< a^2+b^2 := by
  obtain ⟨u,v,k,hu,hv,he⟩ := h.halve
  obtain ⟨x,y,z,hh,hl⟩ := hu.prepare hv.ne'
  have := drop hu hv h.bp he
  exact ⟨x,y,z,hh,by omega⟩

theorem no_ready (h : Ready a b w) : False := by
  suffices ht : ∀ n : ℕ, ∀ i j l : ℕ, Ready i j l → i^2+j^2=n → False from
    ht _ a b w h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j l hi hn
    obtain ⟨x,y,z,hz,hl⟩ := hi.descent
    exact ih _ (hn ▸ hl) x y z hz rfl

theorem quartic (h : Point a b w) : a=b := by
  by_contra e
  obtain ⟨_,_,_,hz,_⟩ := h.prepare e
  exact no_ready hz

theorem cubic_one (hp : 0< q) (h : IsSquare (cubic q)) : q=1 := by
  obtain ⟨a,b,w,hw,rfl⟩ := model hp h
  have := hw.bp
  rw [quartic hw, div_self (by positivity)]

#print axioms drop
#print axioms Ready.descent
#print axioms no_ready
#print axioms quartic
#print axioms cubic_one
end
end SigmaDipper

/- Classification of all rational affine zeros. -/

namespace SigmaDipper
noncomputable section
open Finset
open scoped Classical
variable {a b u v w t x y z d n k : ℕ} {q r : ℚ}

lemma slope_zero {s m : ℚ} (hs : s≠1)
    (h : (s-1)*m^2=(s+2)*(s^2+s+2)) : s = -2 ∧ m=0 := by
  have hd := sub_ne_zero.mpr hs
  let t := (s+2)/(s-1)
  have he : cubic t = (3*m/(s-1))^2 := by
    unfold cubic t
    field_simp
    linear_combination -9*h
  have hq : 0≤ t := by
    have hp : 0<4*t^2+t+4 := by nlinarith [sq_nonneg (8*t+1)]
    have ht : 0≤ cubic t := he.symm ▸ sq_nonneg _
    exact nonneg_of_mul_nonneg_left (show 0≤ t*(4*t^2+t+4) from ht) hp
  have ht : t=0 := by
    by_contra e
    have hu := cubic_one (lt_of_le_of_ne hq (Ne.symm e)) ((isSquare_iff_exists_sq _).mpr ⟨_,he⟩)
    have := (div_eq_one_iff_eq hd).mp hu
    linarith
  have hh : s = -2 := by
    have := (div_eq_zero_iff.mp ht).resolve_right hd
    linarith
  rw [hh] at h
  exact ⟨hh,by nlinarith⟩

/-- The symmetric cubic governing a pair of repeated prime squares
has exactly one rational affine point. -/
theorem rational_zero (q r : ℚ) :
    (q+1)*r^2+(q^2+q+1)*(r+1)=0 ↔ q = -1 ∧ r = -1 := by
  constructor
  · intro h
    have hs : q+r≠1 := by
      intro he
      have hh : (3:ℚ)=0 := by linear_combination h - (q*r+q+r+2)*he
      norm_num at hh
    have hh := slope_zero (m:=q-r) hs (by linear_combination -4*h)
    constructor <;> linarith [hh.1,hh.2]
  · rintro ⟨rfl,rfl⟩
    norm_num

#print axioms slope_zero
#print axioms rational_zero
end
end SigmaDipper
