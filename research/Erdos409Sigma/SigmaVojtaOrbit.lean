import SigmaVojtaContinuation

/- Source: OpenAI Math (OAI modules at 0a7d702ba75db81ba09de7600adeefcd637588c1), Lean 4.34.1. -/

/-! The equation pX² - (p-1)Y² = 1 with X a power of p. -/
namespace SigmaPrimePell

variable {p : ℤ} {X Y : ℕ → ℤ}

theorem descent (hp : 5 ≤ p) (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (x y : ℤ) (xp : 0 < x) (yp : 0 < y)
    (eq : p*x^2 - (p-1)*y^2 = 1) : ∃ i, X i = x ∧ Y i = y := by
  induction hx : x.toNat using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases small : x = 1
    · subst x
      refine ⟨0, x0, y0.trans ?_⟩
      by_contra ne
      have ht : 1 < y := by omega
      nlinarith only [eq, mul_pos (show 0 < p-1 by omega)
        (show 0 < y^2-1 by nlinarith)]
    have xg : 1 < x := by omega
    have xy : x < y := by
      by_contra! le
      have d : 0 ≤ (p-1) * (x^2-y^2) := mul_nonneg (by omega) (by nlinarith)
      nlinarith only [eq, d, show 1 < x^2 by nlinarith]
    let a := (2*p-1)*x - 2*(p-1)*y
    let b := (2*p-1)*y - 2*p*x
    have ap : 0 < a := by
      have q : x*a = 1+(p-1)*(y-x)^2 := by
        dsimp [a]; linear_combination eq
      apply pos_of_mul_pos_right _ xp.le
      rw [q]
      exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by omega) (sq_nonneg _))
    have bp : 0 < b := by
      have q : y*b = p*(y-x)^2-1 := by
        dsimp [b]; linear_combination -eq
      apply pos_of_mul_pos_right _ yp.le
      rw [q]
      have lo : (1 : ℤ) ≤ (y-x)^2 := by nlinarith
      nlinarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ p by omega), hp]
    have alt : a < x := by
      dsimp [a]; nlinarith only [mul_pos (show 0 < p-1 by omega) (sub_pos.mpr xy)]
    have new : p*a^2 - (p-1)*b^2 = 1 := by
      dsimp [a,b]; linear_combination eq
    obtain ⟨i, xi, yi⟩ := ih a.toNat (by omega) a b ap bp new rfl
    refine ⟨i+1, ?_, ?_⟩
    · rw [xs, xi, yi]; dsimp [a,b]; ring
    · rw [ys, xi, yi]; dsimp [a,b]; ring

theorem grows (hp : 5 ≤ p) (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (i : ℕ) : 1 ≤ X i ∧ 1 ≤ Y i ∧ (i ≠ 0 → p < X i) := by
  induction i with
  | zero => simp [x0, y0]
  | succ i ih =>
    have a := mul_nonneg (show 0 ≤ 2*p-1 by omega) (sub_nonneg.mpr ih.1)
    have b := mul_nonneg (show 0 ≤ 2*(p-1) by omega) (sub_nonneg.mpr ih.2.1)
    have c := mul_nonneg (show 0 ≤ 2*p by omega) (sub_nonneg.mpr ih.1)
    have d := mul_nonneg (show 0 ≤ 2*p-1 by omega) (sub_nonneg.mpr ih.2.1)
    rw [xs, ys]
    refine ⟨?_, ?_, fun _ => ?_⟩ <;> nlinarith only [a,b,c,d,hp]

theorem reflection
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (d : ℤ) (i j : ℕ) (center : d ∣ X (i+j)) :
    d ∣ X (i+j+j) + X i ∧ d ∣ Y (i+j+j) - Y i := by
  induction j generalizing i with
  | zero =>
    simp only [Nat.add_zero] at *
    exact ⟨dvd_add center center, by simp⟩
  | succ j ih =>
    rw [show i + (j+1) = i+1+j by omega] at center
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih (i+1) center
    rw [show i+(j+1)+(j+1) = i+1+j+j+1 by omega, xs, ys]
    rw [xs i] at hs
    rw [ys i] at ht
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht

theorem shift (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (k i : ℕ) : X k ∣ X (2*k+1+i) + X i ∧ X k ∣ Y (2*k+1+i) + Y i := by
  induction i with
  | zero =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := reflection xs ys (X k) 0 k (by simp)
    rw [Nat.zero_add, x0] at hs
    rw [Nat.zero_add, y0] at ht
    rw [Nat.add_zero, two_mul, xs, ys, x0, y0]
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht
  | succ i ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    rw [← Nat.add_assoc, xs, ys, xs i, ys i]
    constructor
    · refine ⟨(2*p-1)*s + 2*(p-1)*t, ?_⟩
      linear_combination (2*p-1)*hs + 2*(p-1)*ht
    · refine ⟨2*p*s + (2*p-1)*t, ?_⟩
      linear_combination 2*p*hs + (2*p-1)*ht

theorem sequence_dvd (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (k n : ℕ) (div : 2*k+1 ∣ 2*n+1) : X k ∣ X n := by
  obtain ⟨r, hr⟩ := div
  obtain ⟨j, rfl⟩ : Odd r := (Nat.odd_mul.mp (hr ▸ show Odd (2*n+1) from ⟨n,rfl⟩)).2
  have h : n = (2*k+1)*j+k := by nlinarith only [hr]
  rw [h]
  clear h hr
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Nat.add_right_comm, Nat.add_comm _ (2*k+1)]
    exact (dvd_add_left ih).mp (shift x0 y0 xs ys k _).1

theorem residue (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (n : ℕ) :
    p^2 ∣ 3*(-1:ℤ)^n * X n - (2*(n:ℤ)+1)*(3-2*p*n*(n+1)) ∧
    p^2 ∣ 3*(-1:ℤ)^n * Y n - (3-6*p*n*(n+1)) := by
  induction n with
  | zero => simp [x0, y0]
  | succ n ih =>
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := ih
    rw [xs, ys, pow_succ, Nat.cast_succ]
    constructor
    · refine ⟨(1-2*p)*s + (2-2*p)*t + 8*n*(n+1)*(n+2), ?_⟩
      linear_combination (1-2*p)*hs + (2-2*p)*ht
    · refine ⟨-2*p*s + (1-2*p)*t + 8*n*(n+1)*(n+2), ?_⟩
      linear_combination -2*p*hs + (1-2*p)*ht

theorem index_divisible (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (pr : Prime p) (large : 5 ≤ p) (n : ℕ) (div : p ∣ X n) : p ∣ 2*(n:ℤ)+1 := by
  obtain ⟨s, hs⟩ := (residue x0 y0 xs ys n).1
  obtain ⟨t, ht⟩ := div
  have mul : p ∣ (2*(n:ℤ)+1)*3 := by
    refine ⟨3*(-1:ℤ)^n*t + 2*n*(n+1)*(2*(n:ℤ)+1) - p*s, ?_⟩
    linear_combination -hs + 3*(-1:ℤ)^n*ht
  exact (pr.dvd_or_dvd mul).resolve_right
    (fun h => (Int.le_of_dvd (by decide : (0 : ℤ) < 3) h).not_gt (by omega))

theorem first_exact (x0 : X 0 = 1) (y0 : Y 0 = 1)
    (xs : ∀ i, X (i+1) = (2*p-1)*X i + 2*(p-1)*Y i)
    (ys : ∀ i, Y (i+1) = 2*p*X i + (2*p-1)*Y i)
    (large : 5 ≤ p) (k : ℕ) (base : 2*(k:ℤ)+1=p) : ¬ p^2 ∣ X k := by
  rintro ⟨t, ht⟩
  obtain ⟨s, hs⟩ := (residue x0 y0 xs ys k).1
  rw [base, ht] at hs
  have mul : p ∣ 3 := by
    refine ⟨3*(-1:ℤ)^k*t + 2*k*(k+1) - s, ?_⟩
    apply mul_left_cancel₀ (show p ≠ 0 by omega)
    linear_combination -hs
  exact (Int.le_of_dvd (by decide : (0 : ℤ) < 3) mul).not_gt (by omega)

theorem no_power {q h : ℕ} (pr : q.Prime) (large : 5 ≤ q) (hh : 0 < h)
    (y : ℤ) (yp : 0 < y) (eq : (q:ℤ)*((q:ℤ)^h)^2 - (q-1)*y^2 = 1) : False := by
  let z : ℤ := q
  have big : (5:ℤ) ≤ z := by dsimp only [z]; exact_mod_cast large
  have pp : Prime z := Nat.prime_iff_prime_int.mp pr
  let S : ℕ → ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ) (1,1)
    (fun _ t => ((2*z-1)*t.1 + 2*(z-1)*t.2, 2*z*t.1 + (2*z-1)*t.2))
  let A : ℕ → ℤ := fun i => (S i).1
  let B : ℕ → ℤ := fun i => (S i).2
  have a : A 0 = 1 := rfl
  have b : B 0 = 1 := rfl
  have sa (i : ℕ) : A (i+1) = (2*z-1)*A i + 2*(z-1)*B i := rfl
  have sb (i : ℕ) : B (i+1) = 2*z*A i + (2*z-1)*B i := rfl
  obtain ⟨n, an, _⟩ := descent big a b sa sb (z^h) y (pow_pos (by omega) _) yp eq
  have dn : z ∣ A n := an.symm ▸ dvd_pow_self z hh.ne'
  have index : q ∣ 2*n+1 := by
    have hz := index_divisible a b sa sb pp big n dn
    dsimp only [z] at hz
    exact_mod_cast hz
  let k := q/2
  have odd := pr.eq_two_or_odd.resolve_left (by omega)
  have base : 2*k+1 = q := by dsimp [k]; omega
  have dk : A k ∣ A n := sequence_dvd a b sa sb k n (by rw [base]; exact index)
  have ak := (grows big a b sa sb k).2.2 (by omega)
  let d := (A k).toNat
  have cast : (d:ℤ) = A k := Int.toNat_of_nonneg (by omega)
  have small : q < d := by dsimp [z] at ak; omega
  have factor : d ∣ q^h := by
    rw [an, ← cast] at dk
    dsimp only [z] at dk
    exact_mod_cast dk
  obtain ⟨r, _, Hr⟩ := (Nat.dvd_prime_pow pr).mp factor
  have high : 2 ≤ r := by
    by_contra! low
    interval_cases r <;> simp at Hr <;> omega
  apply first_exact a b sa sb big k (by dsimp only [z]; exact_mod_cast base)
  rw [← cast, Hr, Nat.cast_pow]
  exact pow_dvd_pow z high

theorem odd_repunit {q m : ℕ} (pr : q.Prime) (large : 5 ≤ q) (odd : Odd m)
    (sq : IsSquare (∑ j ∈ Finset.range m, q^j)) : m = 1 := by
  obtain ⟨h, rfl⟩ := odd
  obtain ⟨y, hy⟩ := sq
  have g := geom_sum_mul_add (q-1) (2*h+1)
  rw [Nat.sub_add_cancel pr.one_le, hy, pow_succ', Nat.mul_comm 2 h, pow_mul] at g
  by_contra he
  have hg : 0 < h := by omega
  have yp : 0 < y := by
    by_contra! small
    have gt := Nat.one_lt_pow (by omega : 2*h+1 ≠ 0) pr.one_lt
    rw [pow_succ', Nat.mul_comm 2 h, pow_mul] at gt
    simp [show y=0 by omega] at g
    omega
  apply no_power pr large hg y (by exact_mod_cast yp)
  have v := congrArg (Nat.cast (R := ℤ)) g
  push_cast [Nat.cast_sub pr.one_le] at v
  linarith only [v]

end SigmaPrimePell


/-! Elementary descent for the even lengths of a geometric square. -/

namespace SigmaPrimePell
open Finset

theorem factor_square {a b : ℕ} (cop : a.Coprime b) (sq : IsSquare (a*b)) :
    IsSquare a := by
  obtain ⟨c, hc⟩ := sq
  have uni : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [cop.gcd_eq_one]
    exact isUnit_one
  obtain ⟨d, hd⟩ := exists_eq_pow_of_mul_eq_pow uni (hc.trans (pow_two c).symm)
  exact ⟨d, hd.trans (pow_two d)⟩

theorem coprime_neighbor {u v : ℕ} (odd : Odd u) (diff : 2*u = v+2) :
    v.Coprime u := by
  have div : u.gcd v ∣ 2 := by
    have l : u.gcd v ∣ 2*u := dvd_mul_of_dvd_right (Nat.gcd_dvd_left u v) _
    rw [diff] at l
    exact (Nat.dvd_add_right (Nat.gcd_dvd_right u v)).mp l
  have c := (Nat.coprime_two_left.mpr odd).symm
  have h : (u.gcd v).Coprime 2 := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left u v) c
  exact show v.gcd u = 1 by
    rw [Nat.gcd_comm]
    exact Nat.eq_one_of_dvd_coprimes h (dvd_refl _) div

theorem fourth_impossible {w l : ℕ} (big : 1 < w) (odd : Odd w)
    (he : 2*(w^4 - 1) = l^2) : False := by
  have ls : 2 ∣ l := Nat.prime_two.dvd_of_dvd_pow (he ▸ dvd_mul_right _ _)
  obtain ⟨k, rfl⟩ := ls
  let u := (w^2+1)/2
  let v := w^2-1
  have mod4 : w^2 % 4 = 1 := by
    obtain ⟨m, rfl⟩ := odd
    rw [show (2*m+1)^2 = 1+4*(m^2+m) by ring, Nat.add_mul_mod_self_left]
  have hu : 2*u = w^2+1 := by dsimp [u]; omega
  have hv : v+1 = w^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
  have cop : v.Coprime u := coprime_neighbor (Nat.odd_iff.mpr (by dsimp [u]; omega)) (by omega)
  have hmul : v*u = k^2 := by
    have near : w^4-1+1=w^4 := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))
    nlinarith only [he, near, congrArg (fun x => v*x) hu, congrArg (fun x => x*(w^2+1)) hv]
  obtain ⟨t, ht⟩ := factor_square cop ⟨k, hmul.trans (pow_two k)⟩
  have lt : t < w := by nlinarith
  nlinarith only [hv, ht, Nat.pow_le_pow_left (show t+1 ≤ w by omega) 2, big,
    show (0:ℕ) ≤ t from Nat.zero_le _]

theorem two_halves {p a b : ℕ} (gt : 1 < p) (res : p % 4 = 1)
    (ha : p+1 = 2*a^2) (hb : p^2+1 = 2*b^2) : False := by
  have hi : b < p := by nlinarith
  have lo : p+1 < 2*b := by
    by_contra! small
    nlinarith [Nat.pow_le_pow_left small 2]
  have bmod : b % 2 = 1 := by
    have odd : Odd p := Nat.odd_iff.mpr (by omega)
    have mod4 : p^2 % 4 = 1 := by
      obtain ⟨m, rfl⟩ := odd
      rw [show (2*m+1)^2 = 1+4*(m^2+m) by ring, Nat.add_mul_mod_self_left]
    have sq : b^2 % 2 = 1 := by omega
    exact Nat.odd_iff.mp ((Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp (Nat.odd_iff.mpr sq))
  let c := b - (p-1)/2
  let d := p - b
  have cval : 2*c+p = 2*b+1 := by dsimp [c]; omega
  have dval : d+b=p := by dsimp [d]; omega
  have big : 1 < c := by omega
  have odd : Odd c := Nat.odd_iff.mpr (by omega)
  have cop : c.Coprime (2*(c-1)) := by
    apply Nat.Coprime.mul_right (Nat.coprime_two_left.mpr odd).symm
    exact (Nat.coprime_self_sub_right (by omega : 1 ≤ c)).mpr (by simp)
  have hmul : c*(2*(c-1)) = d^2 := by
    have pred := Nat.sub_add_cancel (show 1 ≤ c by omega)
    linarith only [hb, cval, congrArg (fun x => x^2) cval, congrArg (fun x => x^2) dval,
      congrArg (fun x => c*x) pred, congrArg (fun x => p*x) cval,
      congrArg (fun x => b*x) dval]
  have sq : IsSquare (c*(2*(c-1))) := ⟨d, hmul.trans (pow_two _)⟩
  obtain ⟨t, ht⟩ := factor_square cop sq
  obtain ⟨l, hl⟩ := factor_square cop.symm (by rw [mul_comm]; exact sq)
  have de : d = t*l := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    change d^2 = (t*l)^2
    rw [← hmul, hl, ht, mul_pow, pow_two, pow_two]
  have ct : t.Coprime l :=
    Nat.Coprime.of_dvd_right (show l ∣ 2*(c-1) by rw [hl]; exact dvd_mul_right ..)
      (Nat.Coprime.of_dvd_left (show t ∣ c by rw [ht]; exact dvd_mul_right ..) cop)
  have aeq : c+d = a^2 := by omega
  have eq : t*(t+l) = a^2 := by rw [mul_add, ← ht, ← de, aeq]
  obtain ⟨w, hw⟩ := factor_square (Nat.coprime_self_add_right.mpr ct) ⟨a, eq.trans (pow_two _)⟩
  have cw : c = w^4 := by rw [ht, hw]; ring
  have wo : Odd w := by rw [cw] at odd; exact (Nat.odd_pow_iff (by decide : 4 ≠ 0)).mp odd
  have wg : 1 < w := by
    by_contra! h
    interval_cases w <;> norm_num at cw <;> omega
  apply fourth_impossible (l := l) wg wo
  rw [← cw, hl, pow_two]


theorem split_repunit {p m k : ℕ} (hp : 1 < p) (res : p % 4 = 1)
    (sq : IsSquare (2^k * (∑ j ∈ range (m+m), p^j))) :
    IsSquare (2^(k+1) * (∑ j ∈ range m, p^j)) ∧
    IsSquare ((p^m+1)/2) := by
  let r := ∑ j ∈ range m, p^j
  let a := (p^m+1)/2
  have mod4 : p^m % 4 = 1 := by
    rw [Nat.pow_mod, res, one_pow]; decide
  have val : 2*a = p^m+1 := by dsimp [a]; omega
  have odd : Odd a := Nat.odd_iff.mpr (by dsimp [a]; omega)
  have diff := geom_sum_mul_add (p-1) m
  rw [Nat.sub_add_cancel hp.le] at diff
  change r*(p-1)+1 = p^m at diff
  have cop : r.Coprime a := by
    have h : (r*(p-1)).Coprime a := coprime_neighbor odd (by omega)
    exact Nat.Coprime.of_dvd_left (dvd_mul_right ..) h
  have full : (2^(k+1)*r).Coprime a :=
    Nat.Coprime.mul_left ((Nat.coprime_two_left.mpr odd).pow_left _) cop
  have split : (∑ j ∈ range (m+m), p^j) = r*(2*a) := by
    rw [sum_range_add, val]
    simp only [pow_add, ← mul_sum]
    dsimp only [r]
    ring
  rw [split, show 2^k*(r*(2*a)) = 2^(k+1)*r*a by ring] at sq
  exact ⟨factor_square full sq, factor_square full.symm (by rw [mul_comm]; exact sq)⟩

theorem small_length {p m : ℕ} (pr : p.Prime) (big : 5 ≤ p) (res : p % 4 = 1)
    (pos : 0 < m) (k : ℕ) (sq : IsSquare (2^k * (∑ j ∈ range m, p^j))) :
    m ≤ 2 ∧ (m = 2 → IsSquare ((p+1)/2)) := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    rcases Nat.even_or_odd m with ⟨n, rfl⟩ | odd
    · obtain ⟨sub, half⟩ := split_repunit pr.one_lt res sq
      obtain ⟨le, pair⟩ := ih n (by omega) (by omega) (k+1) sub
      by_cases hn : n = 1
      · subst n
        exact ⟨by decide, fun _ => by simpa only [pow_one] using half⟩
      have two : n = 2 := by omega
      subst n
      obtain ⟨a, ha⟩ := pair rfl
      obtain ⟨b, hb⟩ := half
      have mm : p^2 % 4 = 1 := by rw [Nat.pow_mod, res]
      rw [← pow_two] at ha hb
      exact False.elim (two_halves pr.one_lt res (a:=a) (b:=b) (by omega) (by omega))
    · have h : Odd (∑ j ∈ range m, p^j) := by
        have c : (p:ZMod 2) = 1 := by
          rw [← ZMod.natCast_mod p 2, show p % 2 = 1 by omega]
          rfl
        have o : (m:ZMod 2) = 1 := by rw [← ZMod.natCast_mod m 2, Nat.odd_iff.mp odd]; rfl
        have z : ((∑ j ∈ range m, p^j : ℕ):ZMod 2) = 1 := by
          simp [c, o]
        exact Nat.odd_iff.mpr ((ZMod.natCast_eq_natCast_iff _ 1 2).mp z)
      have cop := ((Nat.coprime_two_left.mpr h).pow_left k).symm
      have one := odd_repunit pr big odd (factor_square cop (by rw [mul_comm]; exact sq))
      omega

theorem repunit {p m : ℕ} (pr : p.Prime) (res : p % 4 = 1) (pos : 0 < m)
    (sq : IsSquare (∑ j ∈ range m, p^j)) : m = 1 := by
  have big : 5 ≤ p := by have := pr.one_lt; omega
  have le := (small_length pr big res pos 0 (by simpa using sq)).1
  by_contra ne
  obtain ⟨a, h⟩ := sq
  rw [show m = 2 by omega] at h
  simp [sum_range_succ] at h
  have v := congrArg (fun z : ℕ => z % 4) h
  change (1+p)%4 = (a*a)%4 at v
  rw [Nat.mul_mod] at v
  have bound := Nat.mod_lt a (show 0 < 4 by decide)
  interval_cases a%4 <;> omega

end SigmaPrimePell


/-! A prime power in the exceptional orbit is already a prime. -/

namespace SigmaPrimePell
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

theorem pure_term {p e : ℕ} (pr : p.Prime) (pos : 0 < e)
    (form : IsSquare (σ 1 (p^e)-1) ∨
       ∃ q v : ℕ, q.Prime ∧ q % 12 = 1 ∧ σ 1 (p^e)-1 = q*v^2) : e = 1 := by
  let r := ∑ j ∈ range e, p^j
  have val : σ 1 (p^e)-1 = p*r := by
    rw [sigma_one_apply_prime_pow pr, geom_sum_succ]
    exact Nat.add_sub_cancel _ _
  have miss : ¬ p ∣ r := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    dsimp only [r]
    rw [geom_sum_succ]
    exact fun d => pr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right ..)).mp d)
  have once : ¬ p^2 ∣ p*r := by rw [pow_two, Nat.mul_dvd_mul_iff_left pr.pos]; exact miss
  have div := dvd_mul_right p r
  rw [val] at form
  rcases form with ⟨u,h⟩ | ⟨q,v,qp,res,h⟩
  · rw [h] at div once
    have d := (pr.dvd_mul.mp div).elim id id
    exact False.elim (once (by simpa [pow_two] using Nat.mul_dvd_mul d d))
  · rw [h] at div once
    rcases pr.dvd_mul.mp div with dv | dv
    · have he := (Nat.prime_dvd_prime_iff_eq pr qp).mp dv
      subst q
      apply repunit pr (by omega) pos
      exact ⟨v, (Nat.eq_of_mul_eq_mul_left pr.pos h).trans (pow_two v)⟩
    · exact False.elim (once (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow dv) 2) _))

theorem prime_at_power {x : ℕ → ℕ}
    (step : ∀ i, x (i+1)+1 = σ 1 (x i))
    (shape : ∀ i, IsSquare (x i) ∨ ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧
      (e % 12 = 1 ∨ e % 12 = 9) ∧ p.Coprime u ∧ x i = p^e * u^2)
    (i : ℕ) (power : IsPrimePow (x i)) : (x i).Prime := by
  obtain ⟨p,e,pr,pos,eq⟩ := (isPrimePow_nat_iff _).mp power
  have atNext : σ 1 (p^e)-1 = x (i+1) := by rw [eq, ← step, Nat.add_sub_cancel]
  have one : e = 1 := by
    apply pure_term pr pos
    rw [atNext]
    rcases shape (i+1) with sq | ⟨q,f,u,hq,res,ex,_,val⟩
    · exact Or.inl sq
    · have odd : Odd f := Nat.odd_iff.mpr (by omega)
      obtain ⟨k,hk⟩ := odd
      refine Or.inr ⟨q,q^k*u,hq,res,?_⟩
      rw [val, hk, pow_succ, pow_mul]
      ring
  rw [← eq, one, pow_one]
  exact pr

end SigmaPrimePell
#print axioms SigmaPrimePell.repunit
#print axioms SigmaPrimePell.pure_term
#print axioms SigmaPrimePell.prime_at_power

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/18dee70e17e6ee753191519246ad9dfc0472e19a/reductions/Erdos409.erdos_409.variants.sigma_termination.R2.H2.R1.lean#L43-L298 (via LTS Wiki)
namespace SigmaVojta.Orbit
open ArithmeticFunction
open scoped ArithmeticFunction.sigma Nat

theorem odd_pow_same {m a e : ℕ} (h : a ^ 2 ≡ 1 [MOD m]) (he : Odd e) :
    a ^ e ≡ a [MOD m] := by
  obtain ⟨t, rfl⟩ := he
  rw [pow_succ, pow_mul]
  simpa using (h.pow t).mul_right a

theorem prime_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hp : p.Prime) (he : Odd (n.factorization p)) : p % 12 = 1 := by
  have hf := ha _ _ (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    ((Nat.coprime_ordCompl hp hn).pow_left (n.factorization p))
  change p ^ (n.factorization p) % 12 ∈ ({0, 1, 4, 9} : Finset ℕ) at hf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hf
  have ht : p % 3 ≠ 2 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 3] := by
      change p ^ 2 % 3 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 3 = p % 3 at hpow
    omega
  have hq : p % 4 ≠ 3 := by
    intro h
    have hs : p ^ 2 ≡ 1 [MOD 4] := by
      change p ^ 2 % 4 = 1
      rw [pow_two, Nat.mul_mod, h]
    have hpow := odd_pow_same hs he
    change p ^ (n.factorization p) % 4 = p % 4 at hpow
    omega
  have hodd := hp.eq_two_or_odd
  by_cases h3 : 3 ∣ p
  · have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3
    omega
  · omega

private theorem sigma_pow_mod {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    σ 1 (p ^ e) ≡ e + 1 [MOD 4] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 4).mp
  rw [sigma_one_apply_prime_pow hp, Nat.cast_sum]
  have hcast : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod p 4, h]; rfl
  simp [hcast]

private theorem sigma_split {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    σ 1 n = σ 1 (p ^ n.factorization p) * σ 1 (ordCompl[p] n) := by
  have hc := (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  exact (congrArg (fun x => σ 1 x) (Nat.ordProj_mul_ordCompl_eq_self n p).symm).trans
    (isMultiplicative_sigma.map_mul_of_coprime hc)

private theorem four_not_dvd {n : ℕ} (hn : n ≠ 0)
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) :
    ¬ 4 ∣ σ 1 n := by
  have h := hnxt (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem exponent_residue {n p : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (he : Odd (n.factorization p)) :
    n.factorization p % 4 = 1 := by
  have h := prime_residue hn ha hp he
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  have hnd : ¬ 4 ∣ σ 1 (p ^ n.factorization p) := by
    intro h4
    apply four_not_dvd hn hnxt
    rw [sigma_split hn hp]
    exact dvd_mul_of_dvd_left h4 _
  obtain ⟨t, ht⟩ := he
  omega

private theorem even_sigma_power {n p : ℕ} (hp : p.Prime) (h : p % 12 = 1)
    (he : Odd (n.factorization p)) : 2 ∣ σ 1 (p ^ n.factorization p) := by
  have hs := sigma_pow_mod hp (by omega) (n.factorization p)
  change σ 1 (p ^ n.factorization p) % 4 = (n.factorization p + 1) % 4 at hs
  rcases he with ⟨t, ht⟩
  omega

theorem unique_odd_exponent {n p q : ℕ} (hn : n ≠ 0)
    (ha : ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (hnxt : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) (hp : p.Prime) (hq : q.Prime)
    (hep : Odd (n.factorization p)) (heq : Odd (n.factorization q)) : p = q := by
  by_contra hpq
  have ep := even_sigma_power hp (prime_residue hn ha hp hep) hep
  have hfac : (ordCompl[p] n).factorization q = n.factorization q := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hpq)]
  have eq := even_sigma_power (n := ordCompl[p] n) hq (prime_residue hn ha hq heq) (hfac ▸ heq)
  have ec : 2 ∣ σ 1 (ordCompl[p] n) := by
    rw [sigma_split (Nat.ordCompl_pos p hn).ne' hq]
    exact dvd_mul_of_dvd_left eq _
  apply four_not_dvd hn hnxt
  rw [sigma_split hn hp]
  exact Nat.mul_dvd_mul ep ec

private theorem square_of_even_factors {m : ℕ} (hm : m ≠ 0)
    (he : ∀ q ∈ m.primeFactors, Even (m.factorization q)) : IsSquare m := by
  use ∏ q ∈ m.primeFactors, q ^ (m.factorization q / 2)
  rw [← pow_two, ← Finset.prod_pow]
  have prod : (∏ q ∈ m.primeFactors, q ^ m.factorization q) = m :=
    Nat.prod_factorization_pow_eq_self hm
  refine prod.symm.trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul]
  obtain ⟨j, hj⟩ := he q hq
  congr 1
  omega

theorem odd_sigma_of_two_power (e : ℕ) : σ 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, pow_succ 2 (e+1)]
    omega

theorem even_step_not_square {n : ℕ} (hn : 0 < n) (he : 2 ∣ n) :
    ¬ IsSquare (σ 1 n - 1) := by
  let k := n.factorization 2
  let M := σ 1 (2 ^ k)
  have hk : 1 ≤ k := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using he)
  have hm : M + 1 = 2 ^ (k+1) := odd_sigma_of_two_power k
  have h4 : 4 ∣ 2 ^ (k+1) := by
    exact (pow_dvd_pow 2 (by omega : 2 ≤ k+1))
  have hr : M % 4 = 3 := by omega
  have hodd : Odd M := Nat.odd_iff.mpr (by omega)
  have hj := ZMod.nonsquare_of_jacobiSym_eq_neg_one (a := -1) (b := M)
    (by rw [jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four hr])
  have hd : M ∣ σ 1 n := by rw [sigma_split hn.ne' Nat.prime_two]; exact dvd_mul_right _ _
  have hpos := sigma_pos 1 n hn.ne'
  rintro ⟨u, hu⟩
  have heq : u * u + 1 = σ 1 n := by omega
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [← heq, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hz
  apply hj
  refine ⟨(u : ZMod M), ?_⟩
  push_cast
  linear_combination -hz

theorem even_step_square {t : ℕ} (ht : 0 < t) : Even (σ 1 (t^2) - 1) := by
  have hn := (pow_pos ht 2).ne'
  have hs : ((σ 1 (t^2) : ℕ) : ZMod 2) = 1 := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      simp only [mul_one, ← sigma_one_apply_prime_pow Nat.prime_two]
      rw [← ZMod.natCast_mod _ 2]
      have h := odd_sigma_of_two_power ((t^2).factorization 2)
      have he : 2 ∣ 2 ^ ((t^2).factorization 2+1) := dvd_pow_self 2 (by omega)
      rw [show σ 1 (2^((t^2).factorization 2)) % 2 = 1 by omega]
      rfl
    · have hodd := hpr.eq_two_or_odd.resolve_left h2
      have hc : (p : ZMod 2) = 1 := by rw [← ZMod.natCast_mod p 2, hodd]; rfl
      simp [hc, Nat.factorization_pow, show (2 : ZMod 2) = 0 by decide]
  have hmod : σ 1 (t^2) % 2 = 1 := (ZMod.natCast_eq_natCast_iff (σ 1 (t^2)) 1 2).mp hs
  exact ⟨(σ 1 (t^2)) / 2, by omega⟩

theorem no_three {n : ℕ} (hn : n ≠ 0)
    (next : ∀ a b : ℕ, σ 1 n - 1 = a * b → a.Coprime b →
      a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)) : ¬ 3 ∣ σ 1 n := by
  have h := next (σ 1 n - 1) 1 (by simp) (by simp)
  have := sigma_pos 1 n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem normal_form {n : ℕ} (hn : n ≠ 0)
    (a : ∀ c d : ℕ, n = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (b : ∀ c d : ℕ, σ 1 n - 1 = c * d → c.Coprime d → c % 12 ∈ ({0, 1, 4, 9} : Finset ℕ))
    (ns : ¬ IsSquare n) :
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ n = p^e * u^2 ∧ n.factorization p = e ∧ Odd e := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ n.primeFactors, Odd (n.factorization p) := by
    by_contra! h
    exact ns (square_of_even_factors hn fun p hp => Nat.not_odd_iff_even.mp (h p hp))
  have pr := Nat.prime_of_mem_primeFactors hp
  have res := prime_residue hn a pr he
  have four := exponent_residue hn a b pr he
  have three : n.factorization p % 3 ≠ 2 := by
    intro bad
    have z : (σ 1 (p^n.factorization p) : ZMod 3) = 0 := by
      have one : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, show p % 3 = 1 by omega]
        rfl
      have div : 3 ∣ n.factorization p + 1 := by omega
      rw [sigma_one_apply_prime_pow pr, Nat.cast_sum]
      simpa [one] using (ZMod.natCast_eq_zero_iff ..).mpr div
    apply no_three hn b
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff ..).mp z) _
  have sq : IsSquare (ordCompl[p] n) := by
    apply square_of_even_factors (Nat.ordCompl_pos p hn).ne'
    intro q hq
    have ne : q ≠ p := by
      rintro rfl
      exact pr.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl pr hn)
        (Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne ne]
    exact Nat.not_odd_iff_even.mp fun h =>
      ne (unique_odd_exponent hn a b (Nat.prime_of_mem_primeFactors hq) pr h he)
  obtain ⟨u, hu⟩ := sq
  have cop := Nat.coprime_ordCompl pr hn
  rw [hu] at cop
  refine ⟨p, n.factorization p, u, pr, res, by omega, Nat.Coprime.of_dvd_right (dvd_mul_right u u) cop, ?_, rfl, he⟩
  rw [pow_two, ← hu]
  exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm

theorem successor_odd {n p : ℕ} (hn : n ≠ 0) (pr : p.Prime) (res : p % 12 = 1)
    (odd : Odd (n.factorization p)) : Odd (σ 1 n - 1) := by
  have div : 2 ∣ σ 1 n := by
    rw [sigma_split hn pr]
    exact dvd_mul_of_dvd_left (even_sigma_power pr res odd) _
  have := sigma_pos 1 _ hn
  exact Nat.odd_iff.mpr (by omega)

theorem strict_step {n : ℕ} (hn : 1 < n) (comp : ¬ n.Prime) : n < σ 1 n - 1 := by
  obtain ⟨d, hd, h1, h2⟩ := Nat.exists_dvd_of_not_prime2 hn comp
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n ≠ 0 by omega]
  have gain := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1 ≠ d by omega, show 1 ≠ n by omega, h2.ne, ← sigma_one_apply] at gain
  omega


#print axioms normal_form
#print axioms strict_step
end SigmaVojta.Orbit

/-! Choosing any odd unitary prime power leaving a proper square cofactor. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit


def Allowed (w : ℕ) : Prop := ∀ a b : ℕ, w=a*b → a.Coprime b →
  a%12 ∈ ({0,1,4,9} : Finset ℕ)

structure Chain (x : ℕ → ℕ) : Prop where
  gt : ∀ i, 1<x i
  edge : ∀ i, x (i+1)+1=σ 1 (x i)
  allowed : ∀ i, Allowed (x i)
  np : ∀ i, ¬(x i).Prime
  inc : StrictMono x

def Row (w c p e : ℕ) : Prop :=
  PowerRow w c p e ∧ IsSquare c ∧ Odd p ∧ 0<e

variable {x : ℕ → ℕ} {w c p e : ℕ}

theorem proper (gt : 1<w) (np : ¬IsPrimePow w) (pr : p.Prime) :
    1<ordCompl[p] w := by
  have cp := Nat.ordCompl_pos p (show w≠0 by omega)
  by_contra! h
  have v : ordCompl[p] w=1 := by omega
  have eq : p^w.factorization p=w := by
    simpa only [v,mul_one] using Nat.ordProj_mul_ordCompl_eq_self w p
  have pos : 0<w.factorization p := by
    by_contra! z
    rw [show w.factorization p=0 by omega,pow_zero] at eq
    omega
  exact np ((isPrimePow_nat_iff _).mpr ⟨_,_,pr,pos,eq⟩)

theorem square_row (gt : 1<w) (np : ¬IsPrimePow w) (sq : IsSquare w) :
    ∃ c p e, Row w c p e := by
  let p := (ordCompl[2] w).minFac
  have nz : w≠0 := by omega
  have pr : p.Prime := Nat.minFac_prime (proper gt np Nat.prime_two).ne'
  have dvd : p ∣ ordCompl[2] w := Nat.minFac_dvd _
  have po : Odd p := by
    apply Nat.odd_iff.mpr
    refine pr.eq_two_or_odd.resolve_left (fun eq => ?_)
    exact Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl Nat.prime_two nz)
      (eq ▸ dvd)
  have dw : p ∣ w := dvd.trans (Nat.div_dvd_of_dvd
    (Nat.ordProj_dvd w 2))
  have co := (Nat.coprime_ordCompl pr nz).symm
  have eq : w=ordCompl[p] w*p^(w.factorization p) := by
    rw [mul_comm]; exact (Nat.ordProj_mul_ordCompl_eq_self w p).symm
  have su := SigmaPrimePell.factor_square (co.pow_right (w.factorization p))
    (eq ▸ sq : IsSquare (ordCompl[p] w*p^(w.factorization p)))
  exact ⟨_,_,_,⟨proper gt np pr,pr,co,eq⟩,su,po,pr.factorization_pos_of_dvd nz dw⟩

theorem Chain.form (s : Chain x) (i : ℕ) : IsSquare (x i) ∨
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ x i = p^e * u^2 := by
  by_cases sq : IsSquare (x i)
  · exact .inl sq
  have b : Allowed (σ 1 (x i)-1) := by rw [←s.edge,Nat.add_sub_cancel]; exact s.allowed _
  obtain ⟨p,e,u,pr,r,h,co,v,_⟩ := normal_form (Nat.zero_lt_of_lt (s.gt i)).ne'
    (s.allowed i) b sq
  exact .inr ⟨p,e,u,pr,r,h,co,v⟩

theorem Chain.row (s : Chain x) (i : ℕ) : ∃ c p e, Row (x i) c p e := by
  have np : ¬IsPrimePow (x i) :=
    fun h => s.np i (SigmaPrimePell.prime_at_power s.edge s.form i h)
  rcases s.form i with sq|⟨p,e,u,pr,r,h,co,v⟩
  · exact square_row (s.gt i) np sq
  have ep : 0<e := by omega
  have m : 1<u^2 := by
    by_contra! l
    rcases Nat.eq_zero_or_pos (u^2) with z|z
    · rw [z,mul_zero] at v; have := s.gt i; omega
    rw [show u^2=1 by omega,mul_one] at v
    exact np ((isPrimePow_nat_iff _).mpr ⟨_,_,pr,ep,v.symm⟩)
  exact ⟨_,_,_,⟨m,pr,co.symm.pow_left 2,v.trans (mul_comm _ _)⟩,⟨u,pow_two u⟩,
    Nat.odd_iff.mpr (by omega),ep⟩

#print axioms Chain.row
end Orbit
end
end SigmaVojta

/-! Powerful positions are precisely the positions with exponent greater than one. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit


variable {w c p e : ℕ}

lemma Row.powerful (h : Row w c p e) : Powerful w ↔ 2≤e := by
  obtain ⟨⟨gt,pr,co,v⟩,sq,_,ep⟩ := h
  have cp := Nat.zero_lt_of_lt gt
  have wp : 0<w := by rw [v]; exact Nat.mul_pos cp (pow_pos pr.pos _)
  have pe : w.factorization p=e := by
    rw [v,Nat.factorization_mul_apply_of_coprime (co.pow_right e),
      Nat.factorization_eq_zero_of_not_dvd (pr.coprime_iff_not_dvd.mp co.symm),
      Nat.factorization_pow_self pr,zero_add]
  constructor
  · intro hp
    have div : p ∣ w := by
      rw [v]
      exact dvd_mul_of_dvd_right (dvd_pow_self p ep.ne') _
    exact pe ▸ hp.2 p (Nat.mem_primeFactors.mpr ⟨pr,div,wp.ne'⟩)
  intro high
  refine ⟨wp,?_⟩
  intro r hr
  by_cases rp : r=p
  · rwa [rp,pe]
  have pos := (Nat.prime_of_mem_primeFactors hr).factorization_pos_of_dvd wp.ne'
    (Nat.dvd_of_mem_primeFactors hr)
  have val : w.factorization r=c.factorization r := by
    rw [v,Nat.factorization_mul_apply_of_coprime (co.pow_right e),
      pr.factorization_pow,Finsupp.single_eq_of_ne rp,add_zero]
  obtain ⟨u,rfl⟩ := sq
  rw [val,←pow_two,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at pos ⊢
  omega

lemma Row.simple (h : Row w c p e) (non : ¬ Powerful w) : SimpleRow w c := by
  have ne := mt h.powerful.mpr non
  have ep := h.2.2.2
  obtain ⟨gt,pr,co,v⟩ := h.1
  rw [show e=1 by omega,pow_one] at v
  exact ⟨gt,p,pr,co,v⟩

lemma Row.square (h : Row w c p e) (he : e=2) : IsSquare w := by
  rw [h.1.2.2.2,he]
  exact h.2.1.mul (IsSquare.sq _)

#print axioms Row.powerful
#print axioms Row.simple
#print axioms Row.square
end Orbit
end
end SigmaVojta

/-! Counting each cofactor at most twice between third consecutive visits. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit


open scoped Classical

def uses (s : Finset ℕ) (i l : ℕ) : Prop :=
  i≤l ∧ ∀ j ∈ s, ∀ k ∈ s, i<j → j<k → l<k

lemma overlap (s : Finset ℕ) (l : ℕ) : #{i ∈ s | uses s i l} ≤ 2 := by
  let t := s.filter (fun i => uses s i l)
  change t.card ≤ 2
  by_cases empty : t.Nonempty
  · let i := t.min' empty
    have hi : i∈t := t.min'_mem empty
    have both := (mem_filter.mp hi).2
    have follow {j} (hj : j∈t.erase i) : i<j ∧ j∈s ∧ j≤l := by
      obtain ⟨ne,mem⟩ := mem_erase.mp hj
      obtain ⟨js,jl,_⟩ := mem_filter.mp mem
      exact ⟨lt_of_le_of_ne (min'_le _ _ mem) ne.symm,js,jl⟩
    have h : (t.erase i).card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro j hj k hk
      obtain ⟨ij,js,jl⟩ := follow hj
      obtain ⟨ik,ks,kl⟩ := follow hk
      rcases lt_trichotomy j k with lt|eq|gt
      · exact absurd (both.2 _ js _ ks ij lt) (not_lt.mpr kl)
      · exact eq
      exact absurd (both.2 _ ks _ js ik gt) (not_lt.mpr jl)
    have := card_erase_add_one hi
    omega
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty]
  omega

theorem combine (s t : Finset ℕ) (X d : ℕ → ℕ) (b : ℕ) (cap : ℕ)
    (pos : ∀ i ∈ t, 0<d i) (cp : 0<cap)
    (h : ∀ i∈s, X i ≤ (if uses s i b then cap else 1) *
      ∏ l ∈ t, if uses s i l then d l else 1) :
    ∏ i ∈ s, X i ≤ cap^2 * (∏ l ∈ t, d l)^2 := by
  apply (prod_le_prod h).trans
  rw [prod_mul_distrib,prod_comm (s:=s) (t:=t),←prod_pow]
  have cb (l v : ℕ) (vp : 0<v) : (∏ i ∈ s, if uses s i l then v else 1)≤v^2 := by
    rw [←prod_filter,prod_const]
    exact Nat.pow_le_pow_right vp (overlap s l)
  exact Nat.mul_le_mul (cb b cap cp) (prod_le_prod fun l hl => cb l _ (pos l hl))

theorem first_pair (s : Finset ℕ) {i b : ℕ} (ib : i≤b) (h : ¬uses s i b) :
    ∃ j ∈ s, ∃ k ∈ s, i<j ∧ j<k ∧ k≤b ∧
      (∀ l ∈ s, i<l → l<k → l=j) ∧
      (∀ l ∈ Ico i k, uses s i l) := by
  unfold uses at h
  push Not at h
  obtain ⟨j,js,k,ks,ij,jk,kb⟩ := h ib
  let u := s.filter (fun l => i<l)
  have un : u.Nonempty := ⟨j,mem_filter.mpr ⟨js,ij⟩⟩
  let a := u.min' un
  obtain ⟨as',ia⟩ := mem_filter.mp (show a∈u from u.min'_mem un)
  have amin : ∀ l∈s, i<l → a≤l := fun l ls hl => min'_le u l (mem_filter.mpr ⟨ls,hl⟩)
  have aj := amin _ js ij
  let v := s.filter (fun l => a<l)
  have vn : v.Nonempty := ⟨k,mem_filter.mpr ⟨ks,by omega⟩⟩
  let z := v.min' vn
  obtain ⟨zs,az⟩ := mem_filter.mp (show z∈v from v.min'_mem vn)
  have zmin : ∀ l∈s, a<l → z≤l := fun l ls hl => min'_le v l (mem_filter.mpr ⟨ls,hl⟩)
  refine ⟨a,as',z,zs,ia,az,(zmin _ ks (by omega)).trans kb,?_,?_⟩
  · intro l ls il lz
    have := amin l ls il
    exact le_antisymm (not_lt.mp fun al => lz.not_ge (zmin l ls al)) this
  intro l hl
  obtain ⟨il,lz⟩ := mem_Ico.mp hl
  exact ⟨il,fun m ms n ns im mn => lz.trans_le (zmin n ns ((amin m ms im).trans_lt mn))⟩

#print axioms combine
#print axioms first_pair
end Orbit
end
end SigmaVojta

/-! The total size of powerful visits, with an arbitrary cutoff on the heights. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit


open scoped Classical

def hits (x : ℕ → ℕ) (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun i => Powerful (x i))

theorem products :
    ∃ C : ℕ, 0<C ∧ ∀ x : ℕ → ℕ, Chain x →
    ∀ a b R : ℕ, 0<R → ∀ c p e : ℕ → ℕ, (∀ i ∈ Ico a b, Row (x i) (c i) (p i) (e i)) →
    (∏ i ∈ hits x a b, min (x i) R) ≤ R^2 * (∏ i ∈ Ico a b, c i)^C := by
  obtain ⟨C,cp,three⟩ := Sparse.three
  refine ⟨2*C*2,by omega,?_⟩
  intro x chain a b R rp c p e rows
  let s := hits x a b
  have gc (l : ℕ) (hl : l∈Ico a b) : 1<c l := (rows l hl).1.1
  let d (l : ℕ) := c l^(2*C)
  have dp (l : ℕ) (hl : l∈Ico a b) : 0<d l := pow_pos (Nat.zero_lt_of_lt (gc _ hl)) _
  rw [pow_mul _ (2*C),←prod_pow]
  apply combine s (Ico a b) (fun i => min (x i) R) d b R dp rp
  intro i hi
  obtain ⟨iab,pi⟩ := mem_filter.mp (show i ∈ hits x a b from hi)
  obtain ⟨ai,ib⟩ := mem_Ico.mp iab
  have ri := rows i iab
  rw [←prod_filter]
  split_ifs with cond
  · apply (min_le_right _ _).trans
    exact Nat.le_mul_of_pos_right _ (prod_pos fun l hl => dp l (mem_filter.mp hl).1)
  rw [one_mul]
  obtain ⟨j,hj,k,hk,ij,jk,_,single,coverage⟩ := first_pair s ib.le cond
  obtain ⟨jab,pj⟩ := mem_filter.mp (show j ∈ hits x a b from hj)
  obtain ⟨kab,pk⟩ := mem_filter.mp (show k ∈ hits x a b from hk)
  have kb := (mem_Ico.mp kab).2
  have rj := rows j jab
  have mid (l : ℕ) (il : i≤l) (lk : l<k) : l ∈ Ico a b :=
    mem_Ico.mpr ⟨ai.trans il,lk.trans kb⟩
  have sr : ∀ l, i<l → l<k → l≠j → SimpleRow (x l) (c l) := by
    intro l il lk ne
    have m := mid l il.le lk
    exact (rows _ m).simple fun h => ne (single l (mem_filter.mpr ⟨m,h⟩) il lk)
  have t := three x c chain.edge i j k _ _ _ _ ij jk (chain.inc.monotone ij.le)
    (ri.powerful.mp pi) (rj.powerful.mp pj) ri.1 rj.1 sr
    (.inr (.inl ⟨ri.2.2.1,fun l il lj => (rows _ (mid l il (lj.trans jk))).2.1⟩)) pk
  let T := ∏ l ∈ Ico i k, c l
  have tp : 2≤T := by
    unfold T
    rw [prod_eq_prod_Ico_succ_bot (ij.trans jk)]
    have ci : 2≤c i := gc i iab
    apply ci.trans
    exact Nat.le_mul_of_pos_right _ (prod_pos fun l hl =>
      Nat.zero_lt_of_lt (gc l (mid l (by have := (mem_Ico.mp hl).1; omega) (mem_Ico.mp hl).2)))
  calc
    _ ≤ x i := min_le_left _ _
    _ ≤ _ := t
    _ ≤ (T^2)^C := Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ tp) _
    _ = (∏ l ∈ Ico i k, d l) := by rw [←pow_mul]; exact (prod_pow _ _ _).symm
    _ ≤ _ := by
      apply prod_le_prod_of_subset_of_one_le _ (fun l hl _ => dp l (mem_filter.mp hl).1)
      intro l hl
      exact mem_filter.mpr ⟨mid l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2,coverage l hl⟩

#print axioms products
end Orbit
end
end SigmaVojta

/-! The change in height along an interval in terms of just the square cofactors. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical


def weight (x c : ℕ) := log (c:ℝ) / log (x:ℝ)

variable {x c p e : ℕ → ℕ} {i k : ℕ}

theorem Row.growth {w m q f Y : ℕ} (h : Row w m q f) (step : Y+1=σ 1 w) :
    Y ≤ w*m^2 := by
  obtain ⟨⟨gt,pr,co,rfl⟩,_⟩ := h
  rw [isMultiplicative_sigma.map_mul_of_coprime (co.pow_right f)] at step
  have geo : σ 1 (q^f)*(q-1)+1=q^(f+1) := by
    rw [sigma_one_apply_prime_pow pr,geom_sum_mul_of_one_le pr.pos,
      Nat.sub_add_cancel (show 1 ≤ q^(f+1) from pow_pos pr.pos _)]
  have gl : σ 1 (q^f) ≤ m*q^f := by
    have qp := pr.two_le
    apply le_of_mul_le_mul_right _ (show 0<q-1 by omega)
    have ub := Nat.mul_le_mul_left (q^f)
      (show q ≤ m*(q-1) by
        have : 2*(q-1) ≤ m*(q-1) := Nat.mul_le_mul_right _ gt
        omega)
    rw [pow_succ] at geo
    linear_combination geo + ub + (by decide : (0:ℕ)≤1)
  calc
    _ ≤ σ 1 m*σ 1 (q^f) := by omega
    _ ≤ m^2*(m*q^f) := Nat.mul_le_mul (sigma_sq_bound _) gl
    _ = _ := mul_comm _ _

theorem population (s : Chain x) (ik : i≤k)
    (rows : ∀ l∈Ico i k, Row (x l) (c l) (p l) (e l)) :
    x k ≤ x i*(∏ l ∈ Ico i k, c l)^2 := by
  induction k, ik using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have prev := ih (fun l hl => rows l (mem_Ico.mpr ⟨(mem_Ico.mp hl).1,
      (mem_Ico.mp hl).2.trans (Nat.lt_succ_self k)⟩))
    apply ((rows k (mem_Ico.mpr ⟨h,Nat.lt_succ_self k⟩)).growth (s.edge k)).trans
    rw [prod_Ico_succ_top h,mul_pow,←mul_assoc]
    exact Nat.mul_le_mul_right _ prev

theorem price (s : Chain x) (ik : i<k)
    (rows : ∀ l∈Ico i k, Row (x l) (c l) (p l) (e l))
    (C : ℕ) (up : x i ≤ (2*(∏ l ∈ Ico i k, c l))^C) :
    1 ≤ (2*(C:ℝ)+2)*∑ l ∈ Ico i k, weight (x l) (c l) := by
  let t := ∏ l ∈ Ico i k, c l
  have cl (l) (hl : l∈Ico i k) : 1<c l := (rows l hl).1.1
  have tl : 2≤t := by
    unfold t
    rw [prod_eq_prod_Ico_succ_bot ik]
    apply (cl i (mem_Ico.mpr ⟨le_rfl,ik⟩)).trans_le
    exact Nat.le_mul_of_pos_right _ (prod_pos fun l hl =>
      Nat.zero_lt_of_lt (cl l (mem_Ico.mpr ⟨by have := (mem_Ico.mp hl).1; omega,(mem_Ico.mp hl).2⟩)))
  have hi : x i≤(t^2)^C :=
    up.trans (Nat.pow_le_pow_left (by rw [pow_two]; exact Nat.mul_le_mul_right _ tl) _)
  have hk : x k≤(t^2)^C*t^2 :=
    (population s ik.le rows).trans (Nat.mul_le_mul_right _ hi)
  have tpos : 0<(t:ℝ) := by exact_mod_cast (by omega : 0<t)
  have lk := Real.log_le_log (show 0<(x k:ℝ) by exact_mod_cast Nat.zero_lt_of_lt (s.gt k))
    (show (x k:ℝ) ≤ ((t:ℝ)^2)^C*t^2 by exact_mod_cast hk)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at lk
  norm_num at lk
  have kp := Real.log_pos (show 1<(x k:ℝ) by exact_mod_cast s.gt k)
  have h : 1 ≤ (2*(C:ℝ)+2)*(log (t:ℝ)/log (x k:ℝ)) := by
    rw [←mul_div_assoc,le_div_iff₀ kp]
    linarith only [lk]
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold t
  rw [Nat.cast_prod,Real.log_prod (by intro l hl; exact_mod_cast
    (Nat.zero_lt_of_lt (cl l hl)).ne'),sum_div]
  exact sum_le_sum fun l hl => div_le_div_of_nonneg_left
    (Real.log_pos (by exact_mod_cast cl l hl)).le (Real.log_pos (by exact_mod_cast s.gt l))
    (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt (s.gt l))
      (by exact_mod_cast s.inc.monotone (mem_Ico.mp hl).2.le))

#print axioms price
end Orbit
end
end SigmaVojta

/-! A bound for every interval with no hypothesis on the growth of the cofactors. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical


theorem count_with (s t : Finset ℕ) (b : ℕ) (W : ℕ → ℝ) (wp : ∀ l∈t, 0≤W l)
    (h : ∀ i∈s, 1 ≤ (if uses s i b then (1:ℝ) else 0) +
       ∑ l ∈ t, if uses s i l then W l else 0) :
    (s.card:ℝ) ≤ 2+2*∑ l ∈ t, W l := by
  have count (l : ℕ) (r : ℝ) (p : 0≤r) :
      (∑ i ∈ s, if uses s i l then r else 0) ≤ 2*r := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast overlap s l) p
  have v := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_comm (s:=s) (t:=t)] at v
  apply v.trans
  rw [mul_sum]
  exact add_le_add (by simpa only [mul_one] using count b 1 zero_le_one)
    (sum_le_sum fun l hl => count _ _ (wp l hl))

theorem weighted :
    ∃ K : ℕ, 0<K ∧ ∀ x : ℕ → ℕ, Chain x →
    ∀ a b : ℕ, ∀ c p e : ℕ → ℕ, (∀ i ∈ Ico a b, Row (x i) (c i) (p i) (e i)) →
    ((hits x a b).card:ℝ) ≤ 2+(K:ℝ)*∑ l ∈ Ico a b, weight (x l) (c l) := by
  obtain ⟨C,_,three⟩ := Sparse.three
  refine ⟨2*(2*C+2),by omega,?_⟩
  intro x chain a b c p e rows
  let s := hits x a b
  let W (l : ℕ) := (2*(C:ℝ)+2)*weight (x l) (c l)
  have wp (l) (hl : l∈Ico a b) : 0≤W l := by
    have c0 : 0<log (c l:ℝ) := Real.log_pos (by exact_mod_cast (rows l hl).1.1)
    have x0 : 0<log (x l:ℝ) := Real.log_pos (by exact_mod_cast chain.gt l)
    unfold W weight
    positivity
  push_cast
  rw [mul_assoc,mul_sum]
  apply count_with s (Ico a b) b W wp
  intro i hi
  obtain ⟨iab,pi⟩ := mem_filter.mp (show i ∈ hits x a b from hi)
  obtain ⟨ai,ib⟩ := mem_Ico.mp iab
  have ri := rows i iab
  rw [←sum_filter]
  split_ifs with cond
  · exact le_add_of_nonneg_right (sum_nonneg fun l hl => wp _ (mem_filter.mp hl).1)
  rw [zero_add]
  obtain ⟨j,hj,k,hk,ij,jk,_,single,coverage⟩ := first_pair s ib.le cond
  obtain ⟨jab,pj⟩ := mem_filter.mp (show j ∈ hits x a b from hj)
  obtain ⟨kab,pk⟩ := mem_filter.mp (show k ∈ hits x a b from hk)
  have kb := (mem_Ico.mp kab).2
  have rj := rows j jab
  have mid (l : ℕ) (il : i≤l) (lk : l<k) : l ∈ Ico a b :=
    mem_Ico.mpr ⟨ai.trans il,lk.trans kb⟩
  have sr : ∀ l, i<l → l<k → l≠j → SimpleRow (x l) (c l) := by
    intro l il lk ne
    have m := mid l il.le lk
    exact (rows _ m).simple fun h => ne (single l (mem_filter.mpr ⟨m,h⟩) il lk)
  have t := three x c chain.edge i j k _ _ _ _ ij jk (chain.inc.monotone ij.le)
    (ri.powerful.mp pi) (rj.powerful.mp pj) ri.1 rj.1 sr
    (.inr (.inl ⟨ri.2.2.1,fun l il lj => (rows _ (mid l il (lj.trans jk))).2.1⟩)) pk
  have pr := price chain (ij.trans jk)
    (fun l hl => rows l (mid l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2)) C t
  rw [mul_sum] at pr
  exact pr.trans (sum_le_sum_of_subset_of_nonneg
    (fun l hl => mem_filter.mpr ⟨mid l (mem_Ico.mp hl).1 (mem_Ico.mp hl).2,coverage l hl⟩)
    (fun l hl _ => wp _ (mem_filter.mp hl).1))

#print axioms weighted
end Orbit
end
end SigmaVojta

/-! Uniform control of the growth of the double logarithm on arbitrary intervals. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical


open Real

lemma sigma_harmonic (n : ℕ) : (σ 1 n:ℝ) ≤ n*(1+log (n:ℝ)) := by
  rw [sigma_eq_sum_div,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
    (Nat.cast_nonneg n))
  rw [harmonic_eq_sum_Icc,Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  rw [mul_sum]
  have sub : n.divisors ⊆ Icc 1 n :=
    fun _ hp => mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hp,Nat.divisor_le hp⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
  apply sum_le_sum
  intro d hd
  rw [pow_one,Nat.cast_div (Nat.dvd_of_mem_divisors hd)
    (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'),div_eq_mul_inv]

lemma half {n : ℕ} (g : 1<n) : (1:ℝ)/2 < log (n:ℝ) := by
  have h := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤n by exact_mod_cast g)
  linarith only [h,log_two_gt_d9]

lemma elementary {a : ℝ} (p : 0<a) : log (1+a) ≤ 2*√a := by
  have h := log_le_sub_one_of_pos (show 0<√(1+a) by positivity)
  rw [log_sqrt (by positivity)] at h
  have b : √(1+a) ≤ 1+√a := (sqrt_le_left (by positivity)).mpr
    (by nlinarith [sq_sqrt p.le,sqrt_nonneg a])
  linarith only [h,b]

variable {x : ℕ → ℕ} (s : Chain x)
include s

lemma one_step (i : ℕ) : √(log (x (i+1):ℝ)) ≤ √(log (x i:ℝ))+1 := by
  have h : x (i+1) ≤ σ 1 (x i) := by have := s.edge i; omega
  have p := log_pos (by exact_mod_cast s.gt i : (1:ℝ)<x i)
  have xp : 0<(x i:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt (s.gt i)
  have z := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt (s.gt (i+1)) : (0:ℝ)<x (i+1))
    ((Nat.cast_le.mpr h).trans (sigma_harmonic _))
  rw [log_mul xp.ne' (by positivity)] at z
  apply (sqrt_le_left (by positivity)).mpr
  nlinarith only [z,elementary p,sq_sqrt p.le]

lemma interval {a b : ℕ} (ab : a≤b) :
    log (log (x b:ℝ)) - log (log (x a:ℝ)) ≤ 2*log (1+2*((b-a:ℕ):ℝ)) := by
  have h : √(log (x b:ℝ)) ≤ √(log (x a:ℝ))+((b-a:ℕ):ℝ) := by
    induction b,ab using Nat.le_induction with
    | base => simp
    | succ b ab ih =>
      apply (one_step s b).trans
      rw [Nat.succ_sub ab,Nat.cast_succ]
      linarith only [ih]
  have pa := log_pos (by exact_mod_cast s.gt a : (1:ℝ)<x a)
  have pb := log_pos (by exact_mod_cast s.gt b : (1:ℝ)<x b)
  have t : 1 ≤ 2*√(log (x a:ℝ)) := by
    nlinarith [sq_sqrt pa.le,sqrt_nonneg (log (x a:ℝ)),half (s.gt a)]
  have up : √(log (x b:ℝ)) ≤ √(log (x a:ℝ))*(1+2*((b-a:ℕ):ℝ)) :=
    h.trans (by nlinarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (b-a): (0:ℝ)≤_)])
  have z := log_le_log (sqrt_pos.mpr pb) up
  rw [log_mul (by positivity) (by positivity),log_sqrt pb.le,log_sqrt pa.le] at z
  linarith only [z]

#print axioms interval
end Orbit
end
end SigmaVojta

/-! Controlling small cofactors by the increase in the double logarithm. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/273659
lemma divisor_gain {n d : ℕ} (hd : d ∣ n) (hd1 : 1 < d) (hlt : d < n) :
    n+d ≤ (σ 1 n - 1) := by
  have hs : ({1,d,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff, Nat.mem_divisors, hd, show n≠0 by omega]
  have h := Finset.sum_le_sum_of_subset (f := id) hs
  simp [show 1≠d by omega, show 1≠n by omega, hlt.ne, ← sigma_one_apply] at h
  omega

theorem Row.gain {x c p e B Y : ℕ} (h : Row x c p e) (cb : c ≤ B^2)
    (step : Y+1=σ 1 x) : x+B*x ≤ B*Y := by
  obtain ⟨⟨cl,pr,_,rfl⟩,sq,_,ep⟩ := h
  have pl := one_lt_pow₀ pr.one_lt ep.ne'
  generalize p^e = q at step pl ⊢
  obtain ⟨u,rfl⟩ := sq
  have ul : 1<u := by nlinarith
  have ub : u ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    (by rwa [pow_two])
  have up := pr.pos
  have dp : 0<u*q := by positivity
  rw [mul_assoc] at step ⊢
  have g := divisor_gain (dvd_mul_left (u*q) u) (pl.trans_le
    (Nat.le_mul_of_pos_left _ (by omega : 0<u)))
    (by simpa using Nat.mul_lt_mul_of_pos_right ul dp)
  rw [←step,Nat.add_sub_cancel] at g
  calc
    _ ≤ B*(u*q)+B*(u*(u*q)) := Nat.add_le_add (Nat.mul_le_mul_right _ ub) le_rfl
    _ = B*(u*(u*q)+u*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ g


lemma log_gain {u v k : ℝ} (up : 0<u) (vp : 0<v) (kp : 0<k)
    (h : v≤k*(v-u)) : 1 ≤ k*(log v-log u) := by
  have r := Real.log_le_sub_one_of_pos (div_pos up vp)
  rw [Real.log_div up.ne' vp.ne'] at r
  have r' := mul_le_mul_of_nonneg_left r kp.le
  have z : 1≤k*(1-u/v) := by
    rw [←div_self vp.ne' (a:=v),←sub_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right h vp.le
  linarith only [r',z]

lemma log_gain2 {u v B : ℝ} (up : 1/2<u) (vp : 0<v) (bp : 0<B)
    (h : 1≤(B+1)*(v-u)) :
    1 ≤ (B+3)*u*(log v-log u) := by
  have p : 0<u := by linarith
  have d : 0<v-u := pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)
  apply log_gain p vp (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_left h p.le,
    mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*u by linarith) d.le]

def delta (x y : ℕ) := log (log (y:ℝ)) - log (log (x:ℝ))

lemma Row.pay {w c p e B Y : ℕ} (h : Row w c p e) (cb : c≤B^2)
    (gt : 1<w) (yl : w<Y) (step : Y+1=σ 1 w) :
    weight w c ≤ 2*log (B:ℝ)*(B+3)*delta w Y := by
  have cl := h.1.1
  have bp : 0<B := Nat.pos_of_ne_zero (by rintro rfl; norm_num at cb; omega)
  have br : 0<(B:ℝ) := by positivity
  have wp : 0<(w:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt gt
  have yp : 0<(Y:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt gt).trans yl
  have le : (w:ℝ)+(B:ℝ)*w≤B*Y := by exact_mod_cast h.gain cb step
  have v := log_gain wp yp (by positivity : (0:ℝ)<B+1) (by linarith only [le])
  have lp := Real.log_pos (by exact_mod_cast gt : 1<(w:ℝ))
  have ylog := Real.log_pos (by exact_mod_cast gt.trans yl : 1<(Y:ℝ))
  have a := log_gain2 (half gt) ylog br v
  have ub := Real.log_le_log (show 0<(c:ℝ) by exact_mod_cast Nat.zero_lt_of_lt cl)
    (show (c:ℝ)≤(B:ℝ)^2 by exact_mod_cast cb)
  rw [Real.log_pow] at ub
  norm_num at ub
  have z : 0<log (c:ℝ) := Real.log_pos (by exact_mod_cast cl)
  rw [weight,div_le_iff₀ lp,delta]
  apply ub.trans
  exact (le_mul_of_one_le_right (z.trans_le ub).le a).trans_eq (by ring)

#print axioms Row.pay
end Orbit
end
end SigmaVojta

/-! Bounding the total normalized weight without any conditions on exceptional positions. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical


def big (w B : ℕ) : Prop := ¬ ∃ c p e, Row w c p e ∧ c≤B^2

def excess (x : ℕ → ℕ) (a b B : ℕ) : Finset ℕ :=
  (Ico a b).filter (fun l => big (x l) B)

def fee (N B : ℕ) := 4 * log (B:ℝ) * (B+3) * log (1+2*(N:ℝ))

lemma Row.low {w c p e : ℕ} (h : Row w c p e) (gt : 1<w) : weight w c ≤ 1 := by
  have p0 : 0<(c:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h.1.1
  have cw : c≤w := by
    rw [h.1.2.2.2]
    exact Nat.le_mul_of_pos_right _ (pow_pos h.1.2.1.pos _)
  rw [weight,div_le_iff₀ (Real.log_pos (by exact_mod_cast gt)),one_mul]
  exact Real.log_le_log p0 (by exact_mod_cast cw)

variable {x : ℕ → ℕ} (s : Chain x)
include s

lemma choose (B i : ℕ) :
    ∃ c p e, Row (x i) c p e ∧ (B^2<c → big (x i) B) := by
  by_cases b : big (x i) B
  · obtain ⟨c,p,e,r⟩ := s.row i
    exact ⟨_,_,_,r,fun _ => b⟩
  obtain ⟨c,p,e,r,h⟩ := not_not.mp b
  exact ⟨c,p,e,r,fun l => absurd l h.not_gt⟩

lemma delta_nonneg (i : ℕ) : 0≤delta (x i) (x (i+1)) := by
  have p := s.gt i
  exact sub_nonneg.mpr (Real.log_le_log (Real.log_pos (by exact_mod_cast p))
    (Real.log_le_log (by exact_mod_cast Nat.zero_lt_of_lt p)
      (by exact_mod_cast s.inc.monotone (Nat.le_succ i))))

lemma weight_sum (a b B : ℕ) (ab : a≤b) (bp : 0<B) {c p e : ℕ → ℕ}
    (spec : ∀ i, Row (x i) (c i) (p i) (e i) ∧ (B^2<c i → big (x i) B)) :
    ∑ l ∈ Ico a b, weight (x l) (c l) ≤
      ((excess x a b B).card:ℝ) + fee (b-a) B := by
  let D := 2*log (B:ℝ)*(B+3)
  have bn := Real.log_nonneg (show 1≤(B:ℝ) by exact_mod_cast bp)
  have dp : 0≤D := by unfold D; positivity
  have each (i : ℕ) :
      weight (x i) (c i) ≤ (if big (x i) B then (1:ℝ) else 0) +
        D*delta (x i) (x (i+1)) := by
    obtain ⟨r,h⟩ := spec i
    rcases le_or_gt (c i) (B^2) with le|lt
    · exact (r.pay le (s.gt i) (s.inc (Nat.lt_succ_self i)) (s.edge i)).trans
        (le_add_of_nonneg_left (by split <;> simp))
    simp only [h lt, ↓reduceIte]
    exact (r.low (s.gt i)).trans (le_add_of_nonneg_right
      (mul_nonneg dp (delta_nonneg s i)))
  have v := sum_le_sum (s:=Ico a b) (fun l _ => each l)
  rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,←mul_sum] at v
  apply v.trans
  apply add_le_add le_rfl
  unfold delta
  rw [sum_Ico_sub (fun i => log (log (x i:ℝ))) ab]
  exact (mul_le_mul_of_nonneg_left (interval s ab) dp).trans_eq (by unfold D fee; ring)

#print axioms weight_sum
end Orbit
end
end SigmaVojta

/-! Uniform visit estimates under exactly the hypotheses of R2.H2. -/

namespace SigmaVojta
noncomputable section
open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma Nat
open SigmaVojta.Sparse

namespace Orbit

open Real (log)
open scoped Classical


theorem direct :
    ∃ K : ℕ, 0<K ∧ ∀ n : ℕ, 1<n →
      (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
        a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
      let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
      (∃ i, Squarefree (x i)) ∨
      (∀ i, ∃ c p e, Row (x i) c p e) ∧
      (∀ a b : ℕ, ∀ c p e : ℕ → ℕ, (∀ i ∈ Ico a b, Row (x i) (c i) (p i) (e i)) →
        ((hits x a b).card:ℝ) ≤ 2+(K:ℝ)*∑ l ∈ Ico a b, log (c l:ℝ) / log (x l:ℝ)) ∧
      (∀ a b B : ℕ, a≤b → 0<B →
        ((hits x a b).card:ℝ) ≤ 2+(K:ℝ)*(((excess x a b B).card:ℝ) +
          4 * log (B:ℝ) * (B+3) * log (1+2*((b-a:ℕ):ℝ)))) := by
  obtain ⟨K,kp,t⟩ := weighted
  refine ⟨K,kp,?_⟩
  intro n hn ok x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have np (i : ℕ) : ¬ (x i).Prime := fun h => done ⟨i,h.squarefree⟩
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1<x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (np i))
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (gt i) (np i)
  have edge (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  have s : Chain x := ⟨gt,edge,ok,np,inc⟩
  refine .inr ⟨s.row,t x s,?_⟩
  intro a b B ab bp
  choose c p e spec using fun i => Orbit.choose s B i
  have w := t x s a b c p e (fun i _ => (spec i).1)
  exact w.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (weight_sum s a b B ab bp spec) (Nat.cast_nonneg K)))

#print axioms products
#print axioms weighted
#print axioms direct
end Orbit
end
end SigmaVojta
