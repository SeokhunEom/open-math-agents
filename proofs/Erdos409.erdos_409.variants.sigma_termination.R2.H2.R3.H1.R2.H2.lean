import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2

/-!
A prime congruent to seven occurs to at least the fourth power.
Above the seventh root of the endpoint, one finds either a small
partner in the current term or a factor two or three at the next one.
Two consecutive cube-root increments pay for the visit. The last
two terms together cost at most one.
-/

namespace SigmaVisitLoss
noncomputable section
open Finset Filter Real
open scoped ArithmeticFunction.sigma Classical
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2 (prime_sigma charges)
open OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3 (gain_of_dvd prime_residue no_three normal_form even_step_square)

/- A prime in the 7 class occurs with exponent at least four. -/

open ArithmeticFunction hiding log

def Admits (n : ℕ) : Prop :=
  ∀ a b : ℕ, n = a * b → a.Coprime b → a % 12 ∈ ({0, 1, 4, 9} : Finset ℕ)

lemma fourth {n p : ℕ} (nz : n ≠ 0) (a : Admits n) (b : Admits (σ 1 n - 1))
    (pr : p.Prime) (r : p % 12 = 7) (d : p ∣ n) : p^4 ∣ n := by
  have even : Even (n.factorization p) :=
    Nat.not_odd_iff_even.mp fun o => by have := prime_residue nz a pr o; omega
  have lo := (pr.dvd_iff_one_le_factorization nz).mp d
  apply (pr.pow_dvd_iff_le_factorization nz).mpr
  by_contra! lt
  have e : n.factorization p = 2 := by obtain ⟨k, hk⟩ := even; omega
  have v : 3 ∣ σ 1 (p^2) := by
    rw [sigma_one_apply_prime_pow pr, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    have h : (p:ZMod 3) = 1 := by rw [←ZMod.natCast_mod p 3, show p % 3 = 1 by omega]; rfl
    simp [h]
    decide
  have s := Nat.ordProj_mul_ordCompl_eq_self n p
  have c := (Nat.coprime_ordCompl pr nz).pow_left (n.factorization p)
  apply no_three nz b
  conv_rhs => rw [←s, isMultiplicative_sigma.map_mul_of_coprime c, e]
  exact dvd_mul_of_dvd_left v _

lemma forces_three {a p : ℕ} (pa : a.Prime) (pp : p.Prime)
    (ar : a % 12 = 1) (pr : p % 12 = 7) : 3 ∣ σ 1 (a * (p^2)^2) - 1 := by
  have cp := (Nat.coprime_primes pa pp).mpr (by omega)
  have m : σ 1 (a * (p^2)^2) % 3 = 1 := by
    rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.pow_right 2).pow_right 2),
      prime_sigma pa, ←pow_mul, sigma_one_apply_prime_pow pp]
    apply (ZMod.natCast_eq_natCast_iff _ 1 3).mp
    have x : (p:ZMod 3) = 1 := by rw [←ZMod.natCast_mod p 3, show p % 3 = 1 by omega]; rfl
    have y : (a:ZMod 3) = 1 := by rw [←ZMod.natCast_mod a 3, show a % 3 = 1 by omega]; rfl
    simp [sum_range_succ, x, y]
    decide
  omega

/- A fourth power from the 7 class has a companion divisor or a successor divisible by two or three. -/

open ArithmeticFunction hiding log

lemma partner_size {a e v p : ℕ} (ag : 1 < a) (ep : 0 < e) (vp : 0 < v)
    (nonsimple : e ≥ 3 ∨ v > 1) :
    ∃ q : ℕ, 1 < q ∧ q ∣ a^e * (p^2 * v)^2 ∧ q^3 * p^4 ≤ a^e * (p^2 * v)^2 := by
  have ad : a ∣ a^e * (p^2 * v)^2 := dvd_mul_of_dvd_left (dvd_pow_self a ep.ne') _
  have eq : a^e * (p^2 * v)^2 = (a^e * v^2) * p^4 := by ring
  rcases nonsimple with h|h
  · refine ⟨a, ag, ad, ?_⟩
    rw [eq]
    exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by omega) h).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  rcases le_total a v with l|l
  · refine ⟨a, ag, ad, ?_⟩
    rw [eq, show a^3 = a * a^2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_self_pow ep.ne' _) (Nat.pow_le_pow_left l _))
  have vv : v ∣ a^e * (p^2 * v)^2 := dvd_mul_of_dvd_right
    ((dvd_mul_left v (p^2)).trans (dvd_pow_self _ (by decide))) _
  refine ⟨v, h, vv, ?_⟩
  rw [eq, show v^3 = v * v^2 by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (l.trans (Nat.le_self_pow ep.ne' _)))

theorem seventh_partner {n p : ℕ} (nz : n ≠ 0) (a : Admits n) (b : Admits (σ 1 n - 1))
    (pr : p.Prime) (r : p % 12 = 7) (dv : p ∣ n) :
    (∃ q : ℕ, 1 < q ∧ q ∣ n ∧ q^3 * p^4 ≤ n) ∨ 2 ∣ σ 1 n - 1 ∨ 3 ∣ σ 1 n - 1 := by
  by_cases sqn : IsSquare n
  · obtain ⟨u, h⟩ := sqn
    rw [←sq] at h
    have up : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at h; omega)
    exact Or.inr (Or.inl (by rw [h]; exact even_iff_two_dvd.mp (even_step_square up)))
  obtain ⟨s, e, u, ps, sr, er, _, eq, _, oe⟩ := normal_form nz a b sqn
  have cp := (Nat.coprime_primes pr ps).mpr (by omega)
  have f := fourth nz a b pr r dv
  rw [eq] at f
  have h : p^4 ∣ u^2 := ((cp.pow_right e).pow_left 4).dvd_of_dvd_mul_left f
  have up : 0 < u := Nat.pos_of_ne_zero (by intro o; simp [o] at eq; omega)
  have v : p^2 ∣ u := by
    have l := (pr.pow_dvd_iff_le_factorization (by positivity : u^2 ≠ 0)).mp h
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at l
    exact (pr.pow_dvd_iff_le_factorization up.ne').mpr (by omega)
  obtain ⟨v, hv⟩ := v
  rw [hv] at eq
  have vp : 0 < v := Nat.pos_of_ne_zero (by intro o; simp [o] at hv; omega)
  by_cases simple : e = 1 ∧ v = 1
  · rw [simple.1, simple.2, pow_one, mul_one] at eq
    exact Or.inr (Or.inr (by rw [eq]; exact forces_three ps pr sr r))
  left
  rw [eq]
  exact partner_size ps.one_lt oe.pos vp (by omega)

/- Pay for a prime of the 7 class above the seventh root with two cube-root increments. -/

def z (n : ℕ) := (n : ℝ)^((1 : ℝ) / 3)

lemma zcube (n : ℕ) : z n ^ 3 = n := by
  unfold z
  rw [←Real.rpow_mul_natCast (by positivity), show (1 : ℝ) / 3*↑(3 : ℕ) = 1 by norm_num, Real.rpow_one]

lemma zpos {n : ℕ} (hn : 0 < n) : 0 < z n := by unfold z; positivity
lemma zmono : Monotone z := fun i j le => by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (show 0 ≤ z j by unfold z; positivity)
  rw [zcube, zcube]
  exact_mod_cast le

lemma zratio {x y q p : ℕ} (h : q^3 * y ≤ p^3 * x) : (q : ℝ) * z y ≤ p * z x := by
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (show 0 ≤ (p : ℝ) * z x by unfold z; positivity)
  rw [mul_pow, mul_pow, zcube, zcube]
  exact_mod_cast h

lemma z_gain {x y q : ℕ} (gt : 1 < x) (xy : x < y) (st : y + 1 = σ 1 x)
    (qg : 1 < q) (dvd : q ∣ x) :
    z x ≤ 7 * q * (z y - z x) := by
  have jump : x ≤ q * (y - x) := gain_of_dvd gt xy st qg dvd
  have h : (7 * q + 1)^3 ≤ (7 * q)^3 + 343 * q^2 := by
    nlinarith [show 1 ≤ q by omega]
  have v : (7 * q + 1)^3 * x ≤ (7 * q)^3 * y := by
    apply (Nat.mul_le_mul_right x h).trans
    rw [add_mul]
    rw [Nat.mul_sub_left_distrib] at jump
    have j : x + q * x ≤ q * y := by omega
    nlinarith only [Nat.mul_le_mul_left (343 * q^2) j]
  have l := zratio v
  push_cast at l
  linarith

lemma weighted_z {p N n m : ℕ} (pr : p.Prime)
    (h : z N ≤ 21 * p * (z m - z n)) : ((p : ℝ) - 1)⁻¹ * z N ≤ 42 * (z m - z n) := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast pr.pos
  have b := mul_le_mul (charges pr).2 h (show 0 ≤ z N by unfold z; positivity) (by positivity)
  apply b.trans
  exact le_of_eq (by field_simp; ring)

/- Each row loses at most one term. Its weighted loss has a two-step bound. -/

def lost (x X : ℕ) := x.primeFactors.filter fun p => p % 12 = 7 ∧ X < p^7

lemma mem_lost {x X p : ℕ} (h : p ∈ lost x X) :
    p.Prime ∧ p ∣ x ∧ x ≠ 0 ∧ p % 12 = 7 ∧ X < p^7 := by
  obtain ⟨u, v⟩ := mem_filter.mp h
  obtain ⟨pr, d, nz⟩ := Nat.mem_primeFactors.mp u
  exact ⟨pr, d, nz, v⟩

lemma lost_one {x X : ℕ} (small : x ≤ X) (a : Admits x) (b : Admits (σ 1 x - 1)) :
    (lost x X).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨pp, pd, nz, pr, px⟩ := mem_lost hp
  obtain ⟨pq, qd, _, qr, qx⟩ := mem_lost hq
  by_contra ne
  have cp := ((Nat.coprime_primes pp pq).mpr ne).pow 4 4
  have le := Nat.le_of_dvd (Nat.pos_of_ne_zero nz)
    (cp.mul_dvd_of_dvd_of_dvd (fourth nz a b pp pr pd) (fourth nz a b pq qr qd))
  have g : (min p q)^7 ≤ x := by
    apply le_trans _ le
    apply (Nat.pow_le_pow_right (show 0 < min p q from lt_min pp.pos pq.pos)
      (by decide : 7 ≤ 4 + 4)).trans
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (min_le_left ..) _) (Nat.pow_le_pow_left (min_le_right ..) _)
  rcases le_total p q with h|h
  · rw [min_eq_left h] at g; omega
  rw [min_eq_right h] at g; omega

lemma charge_lost {x y w X p : ℕ} (gt : 1 < x) (xy : x < y) (yw : y < w)
    (st : y + 1 = σ 1 x) (st' : w + 1 = σ 1 y)
    (a : Admits x) (b : Admits y) (hp : p ∈ lost x X) :
    ((p : ℝ) - 1)⁻¹ * z X ≤ 42 * (z w - z x) := by
  obtain ⟨pp, pd, nz, pr, px⟩ := mem_lost hp
  have bn : Admits (σ 1 x - 1) := by rw [←st, Nat.add_sub_cancel]; exact b
  have xm := zmono xy.le
  have ym := zmono yw.le
  apply weighted_z pp
  rcases seventh_partner nz a bn pp pr pd with ⟨q, qg, dq, u⟩|small
  · have l : q^3 * X ≤ p^3 * x := by
      apply (Nat.mul_le_mul_left _ px.le).trans
      rw [show q^3 * p^7 = p^3 * (q^3 * p^4) by ring]
      exact Nat.mul_le_mul_left _ u
    have r := zratio l
    have g := z_gain gt xy st qg dq
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < q by positivity)
    apply r.trans
    apply (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg p)).trans
    have c : 7 * (z y - z x) ≤ 21 * (z w - z x) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left c (show 0 ≤ (p : ℝ) * q by positivity)]
  rw [←st, Nat.add_sub_cancel] at small
  have d : p^4 ≤ x := Nat.le_of_dvd (by omega) (fourth nz a bn pp pr pd)
  have l := zratio (q := 1) (x := x) (p := p) (y:=X) (by
    rw [one_pow, one_mul]
    apply px.le.trans
    rw [show p^7 = p^3 * p^4 by ring]
    exact Nat.mul_le_mul_left _ d)
  norm_num at l
  have v : z x ≤ 21 * (z w - z x) := by
    rcases small with h|h
    · have u := z_gain (gt.trans xy) yw st' (by decide : 1 < 2) h
      push_cast at u
      linarith
    have u := z_gain (gt.trans xy) yw st' (by decide : 1 < 3) h
    push_cast at u
    linarith
  apply l.trans
  nlinarith only [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) p)]

/- A uniform bound on all 7-class charges above the seventh root of the endpoint. -/

structure Path (x : ℕ → ℕ) : Prop where
  mono : StrictMono x
  pos : ∀ i, 1 < x i
  step : ∀ i, x (i + 1) + 1 = σ 1 (x i)
  ok : ∀ i, Admits (x i)

def loss (n X : ℕ) := ∑ p ∈ lost n X, ((p : ℝ) - 1)⁻¹

namespace Path
variable {x : ℕ → ℕ}

lemma next_ok (h : Path x) (i : ℕ) : Admits (σ 1 (x i) - 1) := by
  rw [←h.step, Nat.add_sub_cancel]
  exact h.ok _

lemma single (h : Path x) {i N : ℕ} (hi : i ≤ N) {b : ℝ} (bn : 0 ≤ b)
    (f : ∀ p ∈ lost (x i) (x N), ((p : ℝ) - 1)⁻¹ ≤ b) :
    loss (x i) (x N) ≤ b := by
  apply (sum_le_sum f).trans
  rw [sum_const, nsmul_eq_mul]
  apply mul_le_of_le_one_left bn
  exact_mod_cast lost_one (h.mono.monotone hi) (h.ok i) (h.next_ok i)

lemma two (h : Path x) {i N : ℕ} (hi : i ≤ N) :
    loss (x i) (x N) * z (x N) ≤ 42 * (z (x (i + 2)) - z (x i)) := by
  have zp := zpos (Nat.zero_lt_of_lt (h.pos N))
  rw [←le_div_iff₀ zp]
  have lo := zmono (h.mono.monotone (show i ≤ i + 2 by omega))
  apply h.single hi (by positivity [sub_nonneg.mpr lo])
  intro p hp
  rw [le_div_iff₀ zp]
  exact charge_lost (h.pos i) (h.mono (Nat.lt_succ_self _)) (h.mono (Nat.lt_succ_self _))
    (h.step i) (h.step (i + 1)) (h.ok i) (h.ok (i + 1)) hp
end Path

lemma half_loss {x : ℕ → ℕ} (h : Path x) {i n : ℕ} (b : i ≤ n) :
    loss (x i) (x n) ≤ 1 / 2 := by
  apply h.single b (by norm_num)
  intro p hp
  have m := (mem_lost hp).2.2.2.1
  have l : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  rw [←one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem loss_inclusive {x : ℕ → ℕ} (h : Path x) (N : ℕ) :
    ∑ i ∈ range (N + 1), loss (x i) (x N) ≤ 85 := by
  cases N with
  | zero =>
    rw [sum_range_one]
    exact (half_loss h (le_refl 0)).trans (by norm_num)
  | succ N =>
    rw [sum_range_succ, sum_range_succ]
    suffices b : ∑ i ∈ range N, loss (x i) (x (N + 1)) ≤ 84 by
      linarith only [b, half_loss h (Nat.le_succ N), half_loss h (le_refl (N + 1))]
    let F (i : ℕ) := z (x (i + 1)) + z (x i)
    have u : ∀ i ∈ range N, loss (x i) (x (N + 1)) * z (x (N + 1)) ≤ 42 * (F (i + 1) - F i) := by
      intro i hi
      have e : F (i + 1) - F i = z (x (i + 2)) - z (x i) := by unfold F; ring
      rw [e]
      exact h.two ((mem_range.mp hi).le.trans (Nat.le_succ N))
    have r := sum_le_sum u
    rw [←sum_mul, ←mul_sum, sum_range_sub] at r
    apply le_of_mul_le_mul_right _ (zpos (Nat.zero_lt_of_lt (h.pos (N + 1))))
    apply r.trans
    have a := zpos (Nat.zero_lt_of_lt (h.pos 0))
    have b := zpos (Nat.zero_lt_of_lt (h.pos 1))
    have c := zmono (h.mono.monotone (Nat.le_succ N))
    dsimp only [F]
    linarith

theorem exceptional : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2.H2 := by
  intro x x0 inc st ok N m small
  have h : Path x := ⟨inc, fun i => x0.trans_le (inc.monotone (Nat.zero_le i)), st, ok⟩
  cases m with
  | zero => simp
  | succ m =>
    have l := small m (Nat.lt_succ_self _)
    apply le_trans _ (loss_inclusive h m)
    apply sum_le_sum
    intro i _
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨g, a, t⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨g, a, l.trans t⟩
    intro p hp _
    exact (charges (mem_lost hp).1).1.le

end
end SigmaVisitLoss

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H1_R2.H2 :=
  SigmaVisitLoss.exceptional
