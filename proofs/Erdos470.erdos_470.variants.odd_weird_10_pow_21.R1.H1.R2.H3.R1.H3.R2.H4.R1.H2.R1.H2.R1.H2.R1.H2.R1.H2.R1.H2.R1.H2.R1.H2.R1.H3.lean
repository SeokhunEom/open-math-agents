import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @SeokhunEom

/- Odd weird numbers below 10^21. The eight-prime branch starting 3, 7, 13, 37
with 13-adic valuation two. See Fang, arXiv:2207.12906, Theorem 1.1.
This proof separates the excess into two ranges. Small excesses are excluded by
integer inequalities and a finite calculation, and larger ones are realized by
a subset of divisors. The hypothesis on deficient proper divisors is not needed.
The initial interval and the numerical checks are all verified in the kernel. -/

/- A finite certificate for the remaining eighteen possible excesses. -/

namespace OddBranch

def limit : ℕ := 10 ^ 21

def series (p e : ℕ) : ℕ := (p ^ (e + 1) - 1) / (p - 1)

def seed (a b c : ℕ) : ℕ := 3 ^ a * 7 ^ b * 13 ^ 2 * 37 ^ c

def total (a b c : ℕ) : ℕ := series 3 a * series 7 b * series 13 2 * series 37 c

def sieve : ℕ := 307444891294245705

def far (r : ℕ) : Bool := r == 0 || 18 < r

def lastTest (m u l : ℕ) : Bool :=
  let d := 2*m-u
  let a := 2*m/d
  let b := 2*m%d
  (18 < d) && far b &&
    (a < l || limit ≤ m*a*a || d + 18 < b*(1+a) || far (u%a))

def runWhile (test body : ℕ → Bool) (step : ℕ) : ℕ → ℕ → Bool
  | 0, i => !(test i)
  | fuel + 1, i => !(test i) || (body i && runWhile test body step fuel (i+step))

def gate (m u : ℕ) : Bool := 2*m ≤ u || 18 < m.gcd u

def window (m u k x : ℕ) : Bool :=
  (2*m-u)*x < 2*m*k && m*x^k < limit

def layer (k : ℕ) (child : ℕ → ℕ → ℕ → Bool) (m u l : ℕ) : Bool :=
  gate m u || runWhile (window m u (k+1)) (fun p =>
    p.gcd sieve != 1 || runWhile (fun e => m*p^(e+k) < limit)
      (fun e => child (m*p^e) (u*series p e) (p+2)) 1 24 1) 2 8000 l

def finalLayer (m u l : ℕ) : Bool := gate m u || lastTest m u l

def levels : ℕ → ℕ → ℕ → Bool := layer 3 (layer 2 (layer 1 finalLayer))

def inspect (a : ℕ) : Bool :=
  runWhile (fun b => b < 12) (fun b =>
    runWhile (fun c => c < 7) (fun c =>
      levels (seed a b c) (total a b c) 49) 1 6 1) 1 11 1

end OddBranch

/- The numerical part may be checked one exponent at a time. -/

namespace OddBranch

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert3 : inspect 3 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert4 : inspect 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert5 : inspect 5 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert6 : inspect 6 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert7 : inspect 7 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert8 : inspect 8 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert9 : inspect 9 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert10 : inspect 10 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert11 : inspect 11 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert12 : inspect 12 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert13 : inspect 13 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert14 : inspect 14 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert15 : inspect 15 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert16 : inspect 16 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert17 : inspect 17 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert18 : inspect 18 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert19 : inspect 19 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 100000 in
theorem cert20 : inspect 20 = true := by decide +kernel

theorem cert {a : ℕ} (ha : 3 ≤ a) (ha' : a ≤ 20) : inspect a = true := by
  interval_cases a
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16
  · exact cert17
  · exact cert18
  · exact cert19
  · exact cert20

end OddBranch

/- Soundness of the arithmetic progression scans and the geometric bounds. -/

namespace OddBranch

theorem hit {f g : ℕ → Bool} {step fuel i x : ℕ}
    (h : runWhile f g step fuel i = true) (a : ℕ)
    (he : x = i + step * a)
    (hf : ∀ j, i ≤ j → j ≤ x → f j = true) : g x = true := by
  induction fuel generalizing i a with
  | zero =>
    have hi : i ≤ x := by omega
    simp [runWhile, hf i le_rfl hi] at h
  | succ n ih =>
    have hi : i ≤ x := by omega
    simp [runWhile, hf i le_rfl hi] at h
    cases a with
    | zero =>
      simp at he
      exact he.symm ▸ h.1
    | succ a =>
      rw [Nat.mul_succ] at he
      exact ih h.2 a (by omega) (fun j h1 h2 => hf j (by omega) h2)

theorem hitOne {f g : ℕ → Bool} {fuel x : ℕ}
    (h : runWhile f g 1 fuel 1 = true) (hx : 1 ≤ x)
    (hf : ∀ j, 1 ≤ j → j ≤ x → f j = true) : g x = true :=
  hit h (x-1) (by omega) hf

theorem hitOdd {f g : ℕ → Bool} {fuel i x : ℕ}
    (h : runWhile f g 2 fuel i = true) (hl : i ≤ x) (hi : Odd i) (hx : Odd x)
    (hf : ∀ j, i ≤ j → j ≤ x → f j = true) : g x = true := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hx
  exact hit h (b-a) (by omega) hf

theorem coprime_small {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hl : n < p) :
    p.Coprime n :=
  hp.coprime_iff_not_dvd.mpr (fun h => (Nat.le_of_dvd hn h).not_gt hl)

theorem sieve_ok {p : ℕ} (hp : p.Prime) (hl : 49 ≤ p) : p.gcd sieve = 1 := by
  change p.Coprime (3*5*7*11*13*17*19*23*29*31*37*41*43*47)
  simp only [Nat.coprime_mul_iff_right]
  repeat' constructor
  all_goals apply coprime_small hp <;> omega

theorem series_add {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    series p (e+1) = p ^ (e+1) + series p e := by
  unfold series
  rw [← Nat.geomSum_eq hp, ← Nat.geomSum_eq hp, geom_sum_succ']

theorem series_step {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    series p (e+1) = p * series p e + 1 := by
  unfold series
  rw [← Nat.geomSum_eq hp, ← Nat.geomSum_eq hp, geom_sum_succ]

theorem series_zero {p : ℕ} (hp : 2 ≤ p) : series p 0 = 1 := by
  unfold series
  rw [← Nat.geomSum_eq hp]
  simp

theorem series_pos {p : ℕ} (hp : 2 ≤ p) (e : ℕ) : 0 < series p e := by
  cases e with
  | zero => rw [series_zero hp]; decide
  | succ e => rw [series_step hp]; omega

theorem series_gain {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) :
    p ^ e < series p e := by
  cases e with
  | zero => omega
  | succ e => rw [series_add hp]; exact Nat.lt_add_of_pos_right (series_pos hp _)

theorem series_bound {x p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hx : x ≤ p) :
    (x-1) * series p e ≤ x * p ^ e := by
  cases x with
  | zero => simp
  | succ x =>
    cases e with
    | zero => omega
    | succ e =>
      have h := series_step hp e
      have h' := series_add hp e
      rw [Nat.succ_sub_one, h']
      nlinarith only [h, h', Nat.mul_le_mul_right (series p e) hx]

end OddBranch

/- Nonempty tails have a minimum product and bounded abundancy. -/

namespace OddBranch

structure Tail (k l t v : ℕ) : Prop where
  pos : 0 < t
  le : t ≤ v
  gain : 0 < k → t < v
  lower : l^k ≤ t
  ratio : ∀ x, k ≤ x → x ≤ l → (x-k)*v ≤ x*t

theorem Tail.nil (l : ℕ) : Tail 0 l 1 1 where
  pos := by decide
  le := le_rfl
  gain := by simp
  lower := by simp
  ratio := by simp

theorem Tail.add {p l e k t v : ℕ} (h : Tail k (p+2) t v)
    (hl : l ≤ p) (hp : 2 ≤ p) (he : 1 ≤ e) :
    Tail (k+1) l (p^e*t) (series p e*v) := by
  have hg := series_gain hp he
  have hp1 : 0 < p := by omega
  refine ⟨Nat.mul_pos (pow_pos hp1 e) h.pos, Nat.mul_le_mul hg.le h.le,
    fun _ => (Nat.mul_lt_mul_of_pos_right hg h.pos).trans_le
      (Nat.mul_le_mul_left _ h.le), ?_, ?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul (hl.trans (Nat.le_self_pow (by omega) _))
      ((Nat.pow_le_pow_left (by omega : l ≤ p+2) k).trans h.lower)
  · intro x hx hxl
    have h1 := series_bound hp he (hxl.trans hl)
    have h2 := h.ratio x (by omega) (by omega)
    have hid : (x-1)*(x-k) = (x-(k+1))*x + k := by
      have e1 : x-1 = (x-(k+1)) + k := by omega
      have e2 : x-k = (x-(k+1)) + 1 := by omega
      have e3 : x = (x-(k+1)) + k + 1 := by omega
      rw [e1, e2]
      conv => rhs; lhs; rhs; rw [e3]
      ring
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < x)
    calc
      _ = ((x-(k+1))*x) * (series p e*v) := by ring
      _ ≤ ((x-1)*(x-k)) * (series p e*v) := by
        apply Nat.mul_le_mul_right
        omega
      _ = ((x-1)*series p e) * ((x-k)*v) := by ring
      _ ≤ (x * p^e) * (x * t) := Nat.mul_le_mul h1 h2
      _ = _ := by ring

end OddBranch

/- Any counterexample survives the two numerical cutoffs and all gcd tests. -/

namespace OddBranch

structure Small (m u t v E : ℕ) : Prop where
  base : 19 ≤ m
  pos : 0 < E
  small : E ≤ 18
  bound : m * t < limit
  equal : u * v = 2*m*t + E

theorem Small.advance {m u p e t v E : ℕ}
    (h : Small m u (p^e*t) (series p e*v) E) (hp : 2 ≤ p) :
    Small (m*p^e) (u*series p e) t v E := by
  refine ⟨h.base.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < p) e)),
    h.pos, h.small, ?_, ?_⟩
  · rw [mul_assoc]
    exact h.bound
  · simpa only [mul_assoc] using h.equal

theorem Small.clear {m u t v E : ℕ} (h : Small m u t v E) (ht : t < v) :
    u < 2*m ∧ gate m u = false := by
  have h1 : u < 2*m := by
    by_contra! hfalse
    have hbig := Nat.mul_le_mul hfalse (show t+1 ≤ v from ht)
    rw [Nat.mul_add, Nat.mul_one, h.equal] at hbig
    have := h.base
    have := h.small
    omega
  have hd : m.gcd u ∣ 2*m*t :=
    ((Nat.gcd_dvd_left m u).trans (dvd_mul_left m 2)).trans (dvd_mul_right _ t)
  have hg : m.gcd u ∣ E := by
    apply (Nat.dvd_add_iff_right hd).mpr
    rw [← h.equal]
    exact (Nat.gcd_dvd_right m u).trans (dvd_mul_right _ v)
  have h2 := (Nat.le_of_dvd h.pos hg).trans h.small
  exact ⟨h1, by simp [gate, h1.not_ge, h2.not_gt]⟩

theorem Small.within {m u k p t v E : ℕ} (h : Small m u t v E)
    (ht : Tail k p t v) (hk : 0 < k) {x : ℕ} (hx : k < x) (hl : x ≤ p) :
    window m u k x = true := by
  have hs := (h.clear (ht.gain hk)).1
  have hb : m*x^k < limit :=
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hl k).trans ht.lower)).trans_lt h.bound
  have hu : 2*m*t < u*v := by rw [h.equal]; exact Nat.lt_add_of_pos_right h.pos
  have hw : 2*m*(x-k) < u*x := by
    apply Nat.lt_of_mul_lt_mul_right (a := t)
    calc
      _ = 2*m*t*(x-k) := by ring
      _ < u*v*(x-k) := Nat.mul_lt_mul_of_pos_right hu (by omega)
      _ = u*((x-k)*v) := by ring
      _ ≤ u*(x*t) := Nat.mul_le_mul_left _ (ht.ratio x hx.le hl)
      _ = _ := by ring
  have hd : (2*m-u)*x < 2*m*k := by
    rw [Nat.mul_sub] at hw
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right x hs.le
    have := Nat.mul_le_mul_left (2*m) hx.le
    omega
  simp [window, hd, hb]

theorem layer_hit {m u l k p e t v E : ℕ} {child : ℕ → ℕ → ℕ → Bool}
    (h : layer k child m u l = true)
    (hs : Small m u (p^e*t) (series p e*v) E) (ht : Tail k (p+2) t v)
    (hk : k ≤ 3) (hl : 49 ≤ l) (ho : Odd l) (hlp : l ≤ p) (hp : p.Prime)
    (hop : Odd p) (he : 1 ≤ e) : child (m*p^e) (u*series p e) (p+2) = true := by
  have htail := ht.add le_rfl hp.two_le he
  have hg := (hs.clear (htail.gain (by omega))).2
  rw [layer, hg, Bool.false_or] at h
  have hi := hitOdd h hlp ho hop (fun _ h1 h2 => hs.within htail (by omega) (by omega) h2)
  simp only [sieve_ok hp (hl.trans hlp), bne_self_eq_false, Bool.false_or] at hi
  apply hitOne hi he
  intro j _ hj
  have hpow := (Nat.pow_le_pow_left (by omega : p ≤ p+2) k).trans ht.lower
  have hbound : m*p^(j+k) < limit := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right hp.pos hj) hpow)).trans_lt hs.bound
  exact decide_eq_true hbound

end OddBranch

/- The final prime can be handled by one division even if it is very large.
For deficiency d and geometric sum G through exponent e, we have
(2m - dp) G = d + E whenever the final exponent is e+1. -/

namespace OddBranch

theorem not_far {E : ℕ} (h : 0 < E) (he : E ≤ 18) : far E ≠ true := by
  simp [far, h.ne', he.not_gt]

theorem last_mod {m u E p e : ℕ} (hl : 49 ≤ p) (he : E ≤ 18)
    (h : u * series p (e+1) = 2*m*p^(e+1) + E) : u % p = E := by
  rw [series_step (by omega), pow_succ'] at h
  calc
    u % p = (u + p * (u * series p e)) % p := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (E + p * (2*m * p^e)) % p := by
      congr 1
      linarith only [h]
    _ = E := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : E < p)]

theorem residual {m u E p e d : ℕ} (hp : 2 ≤ p) (hd : u + d = 2*m)
    (h : u * series p (e+1) = 2*m*p^(e+1) + E) :
    (2*m-d*p)*series p e = d + E := by
  have h1 : 2*m*series p e = d * series p (e+1) + E := by
    rw [series_add hp] at h ⊢
    linarith only [h, congrArg (fun z => z * (p^(e+1) + series p e)) hd]
  rw [series_step hp, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at h1
  rw [Nat.sub_mul]
  omega

theorem last_impossible {m u p l e E : ℕ} (hl : 49 ≤ l) (hlp : l ≤ p) (he : 1 ≤ e)
    (hs : Small m u (p^e) (series p e) E) (h : finalLayer m u l = true) : False := by
  have hp : 2 ≤ p := by omega
  obtain ⟨hu, hg⟩ := hs.clear (series_gain hp he)
  rw [finalLayer, hg, Bool.false_or] at h
  let d := 2*m-u
  have hd : u+d = 2*m := by unfold d; omega
  simp only [lastTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hd', hb⟩, hrest⟩ := h
  change 18 < d at hd'
  have hE := hs.small
  have hf := not_far hs.pos hE
  cases e with
  | zero => omega
  | succ e =>
    have hh := residual hp hd hs.equal
    cases e with
    | zero =>
      rw [series_zero hp, Nat.mul_one] at hh
      have hm : 2*m = E + d*(p+1) := by rw [Nat.mul_succ]; omega
      change far (2*m % d) = true at hb
      rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : E < d)] at hb
      exact hf hb
    | succ e =>
      let r := 2*m-d*p
      change r * series p (e+1) = d+E at hh
      have hsum : 1+p ≤ series p (e+1) := by
        rw [series_step hp]
        have := Nat.le_mul_of_pos_right p (series_pos hp e)
        omega
      have hr : r * (1+p) ≤ d+18 :=
        (Nat.mul_le_mul_left r hsum).trans (by omega)
      have hr' : r < d := by
        by_contra! hr'
        have := Nat.mul_le_mul hr' (show 2 ≤ 1+p by omega)
        omega
      have hm : 2*m = r+d*p := by
        have hpos : 0 < r := by
          by_contra! hz
          rw [Nat.eq_zero_of_le_zero hz, zero_mul] at hh
          omega
        unfold r at hpos ⊢
        omega
      have hdiv : 2*m / d = p := by
        rw [hm, Nat.add_mul_div_left _ _ (by omega : 0 < d), Nat.div_eq_of_lt hr', zero_add]
      have hmod : 2*m % d = r := by
        rw [hm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr']
      have hsize : m*p*p < limit := by
        rw [mul_assoc, ← sq]
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
          (by omega : p > 0) (show 2 ≤ e+1+1 by omega))).trans_lt hs.bound
      have hres := last_mod (by omega : 49 ≤ p) hE hs.equal
      change ((2*m/d < l ∨ limit ≤ m*(2*m/d)*(2*m/d)) ∨
        d + 18 < 2*m%d*(1+2*m/d)) ∨ far (u%(2*m/d)) = true at hrest
      rw [hdiv, hmod, hres] at hrest
      exact hrest.elim (fun hbad => by omega) hf

end OddBranch

/- Prefix and tail of the particular eight-prime branch. -/

namespace OddBranch

structure Shape (a b c p d q e r f s g : ℕ) : Prop where
  ha : 3 ≤ a
  hb : 1 ≤ b
  hc : 1 ≤ c
  hl : 49 ≤ p
  hp : p.Prime
  op : Odd p
  hd : 1 ≤ d
  hpq : p+2 ≤ q
  hq : q.Prime
  oq : Odd q
  he : 1 ≤ e
  hqr : q+2 ≤ r
  hr : r.Prime
  orr : Odd r
  hf : 1 ≤ f
  hrs : r+2 ≤ s
  hs : s.Prime
  os : Odd s
  hg : 1 ≤ g

def number (a b c p d q e r f s g : ℕ) : ℕ :=
  seed a b c * (p^d*(q^e*(r^f*s^g)))

def value (a b c p d q e r f s g : ℕ) : ℕ :=
  total a b c * (series p d * (series q e * (series r f * series s g)))

variable {a b c p d q e r f s g : ℕ}

theorem seed_mono {i j k : ℕ} (ha : i ≤ a) (hb : j ≤ b) (hc : k ≤ c) :
    seed i j k ≤ seed a b c :=
  Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) ha) (Nat.pow_le_pow_right (by decide) hb)))
    (Nat.pow_le_pow_right (by decide) hc)

theorem Shape.base (w : Shape a b c p d q e r f s g) : 1181817 ≤ seed a b c :=
  seed_mono w.ha w.hb w.hc

theorem Shape.tailS (w : Shape a b c p d q e r f s g) :
    Tail 1 (r+2) (s^g) (series s g) := by
  simpa only [mul_one] using (Tail.nil (s+2)).add w.hrs w.hs.two_le w.hg

theorem Shape.tailR (w : Shape a b c p d q e r f s g) :
    Tail 2 (q+2) (r^f*s^g) (series r f*series s g) :=
  w.tailS.add w.hqr w.hr.two_le w.hf

theorem Shape.tailQ (w : Shape a b c p d q e r f s g) :
    Tail 3 (p+2) (q^e*(r^f*s^g)) (series q e*(series r f*series s g)) :=
  w.tailR.add w.hpq w.hq.two_le w.he

theorem Shape.tail (w : Shape a b c p d q e r f s g) :
    Tail 4 49 (p^d*(q^e*(r^f*s^g))) (series p d*(series q e*(series r f*series s g))) :=
  w.tailQ.add w.hl w.hp.two_le w.hd

theorem Shape.exponents (w : Shape a b c p d q e r f s g)
    (hb : number a b c p d q e r f s g < limit) :
    a ≤ 20 ∧ b < 12 ∧ c < 7 := by
  have h : seed a b c * 49^4 < limit :=
    (Nat.mul_le_mul_left _ w.tail.lower).trans_lt hb
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h'
    exact (by decide : ¬seed 21 1 1 * 49^4 < limit)
      ((Nat.mul_le_mul_right _ (seed_mono h' w.hb w.hc)).trans_lt h)
  · by_contra! h'
    exact (by decide : ¬seed 3 12 1 * 49^4 < limit)
      ((Nat.mul_le_mul_right _ (seed_mono w.ha h' w.hc)).trans_lt h)
  · by_contra! h'
    exact (by decide : ¬seed 3 1 7 * 49^4 < limit)
      ((Nat.mul_le_mul_right _ (seed_mono w.ha w.hb h')).trans_lt h)

theorem odd_add_two {n : ℕ} (hn : Odd n) : Odd (n+2) := by
  obtain ⟨m, hm⟩ := hn
  exact ⟨m+1, by omega⟩

theorem Shape.large_excess (w : Shape a b c p d q e r f s g) {E : ℕ}
    (hb : number a b c p d q e r f s g < limit)
    (h : value a b c p d q e r f s g = 2*number a b c p d q e r f s g + E)
    (hE : 0 < E) : 19 ≤ E := by
  by_contra! hsmall
  obtain ⟨ha, hbb, hc⟩ := w.exponents hb
  have hA := cert w.ha ha
  unfold inspect at hA
  have hB := hitOne hA w.hb (fun _ _ hj => decide_eq_true (hj.trans_lt hbb))
  have hC := hitOne hB w.hc (fun _ _ hj => decide_eq_true (hj.trans_lt hc))
  unfold levels at hC
  have hbase := w.base
  have hp := w.hl
  have hq := w.hpq
  have hr := w.hqr
  have hp0 : Small (seed a b c) (total a b c) (p^d*(q^e*(r^f*s^g)))
      (series p d*(series q e*(series r f*series s g))) E :=
    ⟨by omega, hE, by omega, hb, by rw [mul_assoc]; exact h⟩
  have hp1 := layer_hit hC hp0 w.tailQ (by decide) le_rfl (by decide) w.hl w.hp w.op w.hd
  have hq0 := hp0.advance w.hp.two_le
  have hq1 := layer_hit hp1 hq0 w.tailR (by decide) (by omega)
    (odd_add_two w.op) w.hpq w.hq w.oq w.he
  have hr0 := hq0.advance w.hq.two_le
  have hr1 := layer_hit hq1 hr0 w.tailS (by decide) (by omega)
    (odd_add_two w.oq) w.hqr w.hr w.orr w.hf
  exact last_impossible (by omega) w.hrs w.hg (hr0.advance w.hr.two_le) hr1

end OddBranch

/- An initial interval of attainable sums, grown with distinct larger terms. -/

namespace OddBranch

open Finset

def Band (m cap hi : ℕ) : Prop :=
  ∀ x, 19 ≤ x → x ≤ hi → ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ m ∧ d < cap) ∧ ∑ d ∈ S, d = x

def Covered (m : ℕ) : Prop :=
  ∀ x, 19 ≤ x → 2*x ≤ m → ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ m) ∧ ∑ d ∈ S, d = x

theorem Band.step {m cap hi : ℕ} (h : Band m cap hi) (d : ℕ)
    (hd : cap ≤ d) (hdm : d ∣ m) (hh : d+18 ≤ hi) : Band m (d+1) (hi+d) := by
  intro x hx hx'
  by_cases hx0 : x ≤ hi
  · obtain ⟨S, hS, hsum⟩ := h x hx hx0
    exact ⟨S, fun i hi => ⟨(hS i hi).1, lt_trans (hS i hi).2 (by omega)⟩, hsum⟩
  obtain ⟨S, hS, hsum⟩ := h (x-d) (by omega) (by omega)
  have hn : d ∉ S := fun H => hd.not_gt (hS d H).2
  refine ⟨insert d S, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨hdm, by omega⟩
    · exact ⟨(hS i hi).1, lt_trans (hS i hi).2 (by omega)⟩
  · rw [sum_insert hn, hsum]
    omega

set_option maxHeartbeats 4000000 in
theorem initial : Band 1181817 28 62 := by
  let D : Finset ℕ := {1,3,7,9,13,21,27}
  have hD : ∀ d ∈ D, d ∣ 1181817 ∧ d < 28 := by unfold D; decide +kernel
  have h : ∀ x ∈ Icc 19 62, ∃ S ∈ D.powerset, (∑ d ∈ S, d) = x := by
    unfold D
    decide +kernel
  intro x hx hx'
  obtain ⟨S, hS, he⟩ := h x (mem_Icc.mpr ⟨hx, hx'⟩)
  exact ⟨S, fun d hd => hD d (mem_powerset.mp hS hd), he⟩

theorem basic : Covered 1181817 := by
  have h0 := initial
  have h1 := h0.step 39 (by decide) (by decide) (by decide)
  have h2 := h1.step 63 (by decide) (by decide) (by decide)
  have h3 := h2.step 117 (by decide) (by decide) (by decide)
  have h4 := h3.step 259 (by decide) (by decide) (by decide)
  have h5 := h4.step 507 (by decide) (by decide) (by decide)
  have h6 := h5.step 999 (by decide) (by decide) (by decide)
  have h7 := h6.step 1521 (by decide) (by decide) (by decide)
  have h8 := h7.step 3549 (by decide) (by decide) (by decide)
  have h9 := h8.step 6993 (by decide) (by decide) (by decide)
  have h10 := h9.step 12987 (by decide) (by decide) (by decide)
  have h11 := h10.step 18759 (by decide) (by decide) (by decide)
  have h12 := h11.step 43771 (by decide) (by decide) (by decide)
  have h13 := h12.step 56277 (by decide) (by decide) (by decide)
  have h14 := h13.step 131313 (by decide) (by decide) (by decide)
  have h15 := h14.step 168831 (by decide) (by decide) (by decide)
  have h16 := h15.step 393939 (by decide) (by decide) (by decide)
  intro x hx hx'
  obtain ⟨S, hS, he⟩ := h16 x hx (by omega)
  exact ⟨S, fun d hd => (hS d hd).1, he⟩

end OddBranch

/- Digit sets for recovering a residue modulo p with divisors prime to p. -/

namespace OddBranch

open Finset

def Digits (m p : ℕ) : Prop :=
  ∀ x, 19 ≤ x → ∃ S : Finset ℕ, (∀ d ∈ S, d ∣ m ∧ ¬ p ∣ d) ∧
    (∑ d ∈ S, d) % p = x % p ∧ 2 * ((∑ d ∈ S, d) + 19*p) ≤ m

set_option maxHeartbeats 8000000 in
theorem basic_digits {p : ℕ} (hp : p = 3 ∨ p = 7 ∨ p = 37) :
    Digits 1181817 p := by
  let D : Finset ℕ := {1,3,7,9,13,21,27}
  have h : ∀ x ∈ range p, ∃ S ∈ D.powerset, (∀ d ∈ S, d ∣ 1181817 ∧ ¬ p ∣ d) ∧
      (∑ d ∈ S, d) % p = x ∧ 2 * ((∑ d ∈ S, d) + 19*p) ≤ 1181817 := by
    unfold D
    rcases hp with rfl | rfl | rfl <;> decide +kernel
  intro x _
  obtain ⟨S, _, hS⟩ := h (x%p) (mem_range.mpr (Nat.mod_lt x (by omega)))
  exact ⟨S, hS⟩

theorem Covered.digits {m p : ℕ} (h : Covered m) (hp : p.Prime)
    (hc : p.Coprime m) (hb : 40*p+36 ≤ m) : Digits m p := by
  intro x hx
  have hm := Nat.mod_lt (x-19) hp.pos
  obtain ⟨S, hS, he⟩ := h (19+(x-19)%p) (by omega) (by omega)
  refine ⟨S, fun d hd => ⟨hS d hd, fun hpd =>
    hp.coprime_iff_not_dvd.mp hc (hpd.trans (hS d hd))⟩, ?_, ?_⟩
  · rw [he, Nat.add_mod_mod, Nat.add_sub_of_le hx]
  · omega

theorem Digits.lift {m n p : ℕ} (h : Digits m p) (hm : m ∣ n) (hn : 0 < n) :
    Digits n p := by
  intro x hx
  obtain ⟨S, hS, he, hb⟩ := h x hx
  exact ⟨S, fun d hd => ⟨(hS d hd).1.trans hm, (hS d hd).2⟩, he,
    hb.trans (Nat.le_of_dvd hn hm)⟩

end OddBranch

/- Multiply the quotient representation by p. The digit used for the
remainder is disjoint, also when further powers of p are appended. -/

namespace OddBranch

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46c38f25d81d4d79681c6325f86b4e134884851c/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H2.R2.H3.lean#L287-L294 (via LTS Wiki)
-- Here p may divide the base, so nondivisibility is required on S itself.
theorem disjoint_digits {p m : ℕ} {S : Finset ℕ} (hS : ∀ d ∈ S, d ∣ m ∧ ¬ p ∣ d)
    (T : Finset ℕ) : Disjoint S (T.image (p * ·)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨d, _, rfl⟩ := mem_image.mp hx'
  exact (hS _ hx).2 (dvd_mul_right p d)

theorem Covered.mul {m p : ℕ} (h : Covered m) (hp : 0 < p)
    (hD : Digits m p) : Covered (m*p) := by
  intro x hx hb
  by_cases hs : 2*x ≤ m
  · obtain ⟨S, hS, he⟩ := h x hx hs
    exact ⟨S, fun d hd => (hS d hd).trans (dvd_mul_right m p), he⟩
  obtain ⟨S, hS, hr, hs'⟩ := hD x hx
  let d := ∑ i ∈ S, i
  change 2*(d+19*p) ≤ m at hs'
  have hdx : d ≤ x := by omega
  obtain ⟨y, hy⟩ := (Nat.modEq_iff_dvd' hdx).mp (show d ≡ x [MOD p] from hr)
  have hyl : 19 ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p 19]
    omega
  have hyu : 2*y ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [mul_assoc, mul_comm y p]
    omega
  obtain ⟨T, hT, ht⟩ := h y hyl hyu
  refine ⟨S ∪ T.image (p * ·), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs1 | ht1
    · exact (hS i hs1).1.trans (dvd_mul_right m p)
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp ht1
      rw [mul_comm m p]
      exact Nat.mul_dvd_mul_left p (hT j hj)
  · have hi : Set.InjOn (p * ·) (T : Set ℕ) :=
      fun _ _ _ _ he => Nat.mul_left_cancel hp he
    rw [sum_union (disjoint_digits hS T), sum_image hi, ← mul_sum, ht]
    change d + p*y = x
    omega

theorem Covered.pow {m p : ℕ} (h : Covered m) (hm : 0 < m) (hp : 0 < p)
    (hD : Digits m p) (e : ℕ) : Covered (m*p^e) := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul hp (hD.lift (dvd_mul_right _ _) (by positivity))

theorem Covered.next {m p : ℕ} (h : Covered m) (hp : p.Prime) (hc : p.Coprime m)
    (hb : 40*p+36 ≤ m) (e : ℕ) : Covered (m*p^e) :=
  h.pow (by omega) hp.pos (h.digits hp hc hb) e

end OddBranch

/- Track the sum of divisors and the covered sums as powers are appended. -/

namespace OddBranch

open ArithmeticFunction

structure Prefix (m u z A : ℕ) : Prop where
  lower : A ≤ m
  cop : ∀ p, p.Prime → z < p → p.Coprime m
  sum : sigma 1 m = u
  covered : Covered m

theorem prime_sum {p : ℕ} (hp : p.Prime) (e : ℕ) : sigma 1 (p^e) = series p e := by
  rw [sigma_one_apply_prime_pow hp, Nat.geomSum_eq hp.two_le]
  rfl

theorem Prefix.push {m u z A p e P k : ℕ} (w : Prefix m u z A)
    (hp : p.Prime) (hz : z < p) (he : 1 ≤ e) (hP : P ≤ p)
    (h : m*p^k < limit) (B : ℕ) (hB : limit ≤ A*B^k) (hA : 40*B+36 ≤ A) :
    Prefix (m*p^e) (u*series p e) p (A*P) := by
  have hco := w.cop p hp hz
  have hsmall : p < B := by
    by_contra! hlarge
    exact h.not_ge (hB.trans (Nat.mul_le_mul w.lower (Nat.pow_le_pow_left hlarge _)))
  have hscale := w.lower
  refine ⟨Nat.mul_le_mul w.lower (hP.trans (Nat.le_self_pow (by omega) _)),
    ?_, ?_, w.covered.next hp hco (by omega) _⟩
  · intro q hq hqp
    exact (w.cop q hq (hz.trans hqp)).mul_right ((coprime_small hq hp.pos hqp).pow_right _)
  · rw [isMultiplicative_sigma.map_mul_of_coprime (hco.symm.pow_right _),
      w.sum, prime_sum hp]

theorem seed_covered {a b c : ℕ} (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    Covered (seed a b c) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc
  have hi := basic.pow (by decide) (by decide : 0 < 3) (basic_digits (by simp)) i
  have dj := (basic_digits (p := 7) (by simp)).lift (dvd_mul_right 1181817 (3^i))
    (by positivity)
  have hj := hi.pow (by positivity) (by decide) dj j
  have dk := (basic_digits (p := 37) (by simp)).lift
    ((dvd_mul_right 1181817 (3^i)).trans (dvd_mul_right _ (7^j))) (by positivity)
  have hk := hj.pow (by positivity) (by decide) dk k
  rw [show seed (3+i) (1+j) (1+k) = 1181817 * 3^i * 7^j * 37^k by
    unfold seed
    rw [pow_add, pow_add, pow_add]
    ring]
  exact hk

theorem seed_sum (a b c : ℕ) : sigma 1 (seed a b c) = total a b c := by
  have hp : (3^a).Coprime (7^b) := ((by decide : Nat.Coprime 3 7).pow_left a).pow_right b
  have hq : (3^a * 7^b).Coprime (13^2) :=
    ((by decide : Nat.Coprime 3 (13^2)).pow_left a).mul_left
      ((by decide : Nat.Coprime 7 (13^2)).pow_left b)
  have hr : (3^a * 7^b * 13^2).Coprime (37^c) :=
    ((((by decide : Nat.Coprime 3 37).pow_left a).mul_left
      ((by decide : Nat.Coprime 7 37).pow_left b)).mul_left
      (by decide : Nat.Coprime (13^2) 37)).pow_right c
  unfold seed total
  rw [isMultiplicative_sigma.map_mul_of_coprime hr,
    isMultiplicative_sigma.map_mul_of_coprime hq,
    isMultiplicative_sigma.map_mul_of_coprime hp,
    prime_sum (by decide : Nat.Prime 3), prime_sum (by decide : Nat.Prime 7),
    prime_sum (by decide : Nat.Prime 13), prime_sum (by decide : Nat.Prime 37)]

theorem Shape.start {a b c p d q e r f s g : ℕ} (w : Shape a b c p d q e r f s g) :
    Prefix (seed a b c) (total a b c) 37 1181817 := by
  refine ⟨w.base, ?_, seed_sum a b c, seed_covered w.ha w.hb w.hc⟩
  intro x hx hx'
  unfold seed
  simp only [Nat.coprime_mul_iff_right]
  repeat' constructor
  all_goals apply Nat.Coprime.pow_right; apply coprime_small hx <;> omega

end OddBranch

/- Each new base is large enough for the digit construction. -/

namespace OddBranch

open ArithmeticFunction

variable {a b c p d q e r f s g : ℕ}

theorem Shape.prime_lowers (w : Shape a b c p d q e r f s g) :
    53 ≤ p ∧ 59 ≤ q ∧ 61 ≤ r := by
  have hp : 53 ≤ p := by
    by_contra! h
    have := w.hl
    have hprim := w.hp
    interval_cases p <;> norm_num at hprim
  have hq : 59 ≤ q := by
    by_contra! h
    have : 55 ≤ q := (Nat.add_le_add_right hp 2).trans w.hpq
    have hprim := w.hq
    interval_cases q <;> norm_num at hprim
  exact ⟨hp, hq, (Nat.add_le_add_right hq 2).trans w.hqr⟩

theorem Shape.full (w : Shape a b c p d q e r f s g)
    (h : number a b c p d q e r f s g < limit) :
    sigma 1 (number a b c p d q e r f s g) = value a b c p d q e r f s g ∧
    Covered (number a b c p d q e r f s g) := by
  obtain ⟨hp, hq, hr⟩ := w.prime_lowers
  have hpq := w.hpq
  have hqr := w.hqr
  have hrs := w.hrs
  have h1 : seed a b c * p^4 < limit :=
    (Nat.mul_le_mul_left _ (w.tailQ.add le_rfl w.hp.two_le w.hd).lower).trans_lt h
  have u1 := w.start.push w.hp (by omega) w.hd hp h1 6000 (by decide) (by decide)
  have h2 : seed a b c * p^d * q^3 < limit := by
    apply (Nat.mul_le_mul_left _ (w.tailR.add le_rfl w.hq.two_le w.he).lower).trans_lt
    simpa only [number, mul_assoc] using h
  have u2 := u1.push w.hq (by omega) w.he hq h2 30000 (by decide) (by decide)
  have h3 : seed a b c * p^d * q^e * r^2 < limit := by
    apply (Nat.mul_le_mul_left _ (w.tailS.add le_rfl w.hr.two_le w.hf).lower).trans_lt
    simpa only [number, mul_assoc] using h
  have u3 := u2.push w.hr (by omega) w.hf hr h3 600000 (by decide) (by decide)
  have h4 : seed a b c * p^d * q^e * r^f * s^1 < limit := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w.hs.pos w.hg)).trans_lt
    simpa only [number, mul_assoc] using h
  have u4 := u3.push w.hs (by omega) w.hg le_rfl h4 4500000000 (by decide) (by decide)
  constructor
  · simpa only [number, value, mul_assoc] using u4.sum
  · simpa only [number, mul_assoc] using u4.covered

theorem Shape.seed_bound (w : Shape a b c p d q e r f s g) :
    total a b c ≤ 2 * seed a b c := by
  have h3 := series_bound (by decide : 2 ≤ 3) (show 1 ≤ a from le_trans (by decide) w.ha) le_rfl
  have h7 := series_bound (by decide : 2 ≤ 7) w.hb le_rfl
  have h13 := series_bound (by decide : 2 ≤ 13) (by decide : 1 ≤ 2) le_rfl
  have h37 := series_bound (by decide : 2 ≤ 37) w.hc le_rfl
  have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h3 h7) h13) h37
  have hz : 5184 * total a b c ≤ 10101 * seed a b c := by
    unfold total seed
    norm_num at hh
    linarith only [hh]
  omega

theorem Shape.value_bound (w : Shape a b c p d q e r f s g) :
    2 * value a b c p d q e r f s g ≤ 5 * number a b c p d q e r f s g := by
  have ht := w.tail.ratio 49 (by decide) le_rfl
  have hh := Nat.mul_le_mul w.seed_bound ht
  have hz : 45 * value a b c p d q e r f s g ≤ 98 * number a b c p d q e r f s g := by
    unfold value number
    norm_num at hh
    linarith only [hh]
  omega

end OddBranch

/- Recover pseudoperfection by complementing a representation of the excess. -/

namespace OddBranch

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46c38f25d81d4d79681c6325f86b4e134884851c/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.lean#L38-L45 (via LTS Wiki)
private lemma pseudoperfect_of_excess_subset {n E : ℕ}
    (hn : 0 < n)
    (hproper : (∑ d ∈ n.properDivisors, d) = n + E)
    {s : Finset ℕ} (hsub : s ⊆ n.properDivisors) (hsum : ∑ d ∈ s, d = E) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ s, sdiff_subset, ?_⟩
  have hsplit := sum_sdiff (f := fun d : ℕ => d) hsub
  omega

theorem no_weird {n u : ℕ} (h : sigma 1 n = u) (hc : Covered n)
    (hb : 2*u ≤ 5*n) (hl : ∀ {E}, u = 2*n + E → 0 < E → 19 ≤ E) :
    ¬ n.Weird := by
  rintro ⟨ha, hnp⟩
  unfold Nat.Abundant at ha
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  let E := (∑ d ∈ n.properDivisors, d) - n
  have hE : u = 2*n+E := by unfold E; omega
  have hp : 0 < E := by unfold E; omega
  have hsum : (∑ d ∈ n.properDivisors, d) = n+E := by omega
  obtain ⟨S, hS, he⟩ := hc E (hl hE hp) (by omega)
  apply hnp
  refine pseudoperfect_of_excess_subset (by omega) hsum ?_ he
  intro i hi
  have hi' : i ≤ ∑ d ∈ S, d :=
    single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) hi
  exact Nat.mem_properDivisors.mpr ⟨hS i hi, by omega⟩

theorem Shape.excludes {a b c p d q e r f s g : ℕ}
    (w : Shape a b c p d q e r f s g)
    (hb : number a b c p d q e r f s g < limit) :
    ¬ (number a b c p d q e r f s g).Weird := by
  obtain ⟨h, hc⟩ := w.full hb
  exact no_weird h hc w.value_bound (w.large_excess hb)

end OddBranch

/- Instantiate the given list statement. -/

open OddBranch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro xs ys h _hpair
  obtain ⟨hx, hy, hlen⟩ := h
  obtain ⟨⟨t, a⟩, ⟨u, b⟩, ⟨v, j⟩, ⟨w, c⟩, rfl⟩ := List.length_eq_four.mp hx.length_eq.symm
  obtain ⟨⟨p, d⟩, ⟨q, e⟩, ⟨r, f⟩, ⟨s, g⟩, rfl⟩ := List.length_eq_four.mp hlen
  simp only [List.forall₂_cons] at hx
  obtain ⟨⟨_, ht, ha, _⟩, ⟨_, hu, hb, _⟩, ⟨_, hv, _, hj⟩, ⟨_, hw, hc, _⟩, _⟩ := hx
  have ht' : 3 = t := ht
  have hu' : 7 = u := hu
  have hv' : 13 = v := hv
  have hw' : 37 = w := hw
  have hj' : 2 = j := hj trivial
  subst t u v w j
  simp only [List.foldr_cons, List.foldr_nil] at hy
  obtain ⟨hl, _, hp, op, hd, hpq, _, hq, oq, he, hqr, _, hr, orr, hf,
    hrs, _, hs, os, hg, _⟩ := hy
  have hshape : Shape a b c p d q e r f s g :=
    ⟨ha, hb, hc, hl, hp, op, hd, hpq, hq, oq, he, hqr, hr, orr, hf, hrs, hs, os, hg⟩
  dsimp only
  intro hbound hweird _
  have hnum : (([(3,a), (7,b), (13,2), (37,c)] ++ [(p,d), (q,e), (r,f), (s,g)] :
      List (ℕ × ℕ)).map fun (x, y) => x^y).prod = number a b c p d q e r f s g := by
    simp [number, seed, mul_assoc]
  rw [hnum] at hbound hweird
  exact hshape.excludes hbound hweird
