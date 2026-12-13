import SigmaPulseWords
import SigmaSquareOrbit

/-! Aperiodicity for mixed parities and the direct application to R2.H2. -/

-- Source: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC

/-! Uniform bound for occurrences of bounded non-simple exponents in high windows. -/

/-! A lower bound for a shifted geometric sum at its first-order root approximation. -/

namespace SigmaRoot
open Finset

lemma coefficient {m i : ℕ} (hm : 1 < m) (hi : i ≤ m) :
    ((m : ℝ)⁻¹) ^ (m-i) * (m.choose i : ℝ) ≤ 1 := by
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have b := Nat.choose_le_pow m (m-i)
  rw [Nat.choose_symm hi] at b
  rw [inv_pow, inv_mul_le_iff₀ (pow_pos hp _), mul_one]
  exact_mod_cast b

lemma zero_coeff {m : ℕ} (hm : 1 < m) : ((m : ℝ)⁻¹)^m ≤ 1/4 := by
  have h : 4 ≤ m^m := (show 4 ≤ 2^2 by decide).trans
    ((Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hm))
  rw [inv_pow, one_div]
  apply inv_anti₀ (by norm_num : (0:ℝ)<4)
  exact_mod_cast h

lemma shifted_gap {m : ℕ} {x b : ℝ} (hm : 1 < m) (hx : 0 ≤ x) (hb : 2 ≤ b) :
    (x + (m : ℝ)⁻¹)^m < (∑ i ∈ range (m+1), x^i) - 1/b := by
  rw [add_pow, sum_range_succ', sum_range_succ' (fun i => x^i)]
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  have bound :
      ∑ i ∈ range m, x^(i+1) * (m:ℝ)⁻¹ ^ (m-(i+1)) * (m.choose (i+1) : ℝ)
        ≤ ∑ i ∈ range m, x^(i+1) := by
    apply sum_le_sum
    intro i hi
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (coefficient hm (mem_range.mp hi))
  linarith only [bound,zero_coeff hm,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb]

end SigmaRoot
/-! Explicit first-order error bounds in the highest and lower degrees. -/

namespace SigmaRoot
open Finset

lemma tangent {s t : ℝ} (sp : 0 ≤ s) (tp : 0 < t) (m : ℕ) :
    m * (s - t) * t ^ m ≤ t * (s ^ m - t ^ m) := by
  have h := one_add_mul_sub_le_pow (show -(1 : ℝ) ≤ s/t by
    exact le_trans (by norm_num) (div_nonneg sp tp.le)) m
  rw [div_pow, le_div_iff₀ (pow_pos tp _)] at h
  have g := mul_le_mul_of_nonneg_left h tp.le
  have ht : t * (s/t) = s := by field_simp
  nlinarith only [g, congrArg (fun z => m * z * t^m) ht]

lemma sum_bound {p : ℝ} (hp : 1 ≤ p) (e : ℕ) :
    p * (∑ i ∈ range e, p ^ i) ≤ e * p ^ e := by
  rw [Finset.mul_sum]
  have h := Finset.sum_le_card_nsmul (range e) (fun i => p*p^i) (p^e)
    (fun i hi => by rw [← pow_succ']; exact pow_le_pow_right₀ hp (mem_range.mp hi))
  simpa only [card_range, nsmul_eq_mul] using h

lemma sum_sharp {p : ℝ} (hp : 1 ≤ p) {m : ℕ} (hm : 1 < m) :
    p^2 * (∑ i ∈ range m, p ^ i) ≤ (p + m) * p ^ m := by
  have pp : 0 ≤ p := by linarith
  have h := mul_le_mul_of_nonneg_left (sum_bound hp (m-1)) pp
  rw [← mul_assoc, ← pow_two, mul_left_comm p (↑(m-1 : ℕ) : ℝ), ← pow_succ',
    Nat.sub_add_cancel (show 1 ≤ m by omega), Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one] at h
  have g := pow_succ' p (m-1)
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at g
  rw [show range m = range (m-1+1) by rw [Nat.sub_add_cancel (show 1 ≤ m by omega)],
    Finset.sum_range_succ]
  nlinarith only [h,congrArg (fun z => p*z) g,pow_nonneg pp m]

lemma high_error {p s b : ℝ} {m : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (hb : 2 ≤ b)
    (hm : 1 < m) (v : s ^ m = (∑ i ∈ range (m+1), p^i) - 1/b) :
    0 < s - p - (m:ℝ)⁻¹ ∧ p * (s - p - (m:ℝ)⁻¹)^m ≤ 1 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have pp : 0 < p := by linarith
  have l := shifted_gap hm pp.le hb
  rw [← v, pow_lt_pow_iff_left₀ (by positivity) sp (by omega)] at l
  have err : 0 < s - p - (m:ℝ)⁻¹ := by linarith
  refine ⟨err,?_⟩
  have h := tangent sp pp m
  rw [v, sum_range_succ] at h
  have u : m * (s-p) * p^m ≤ p * (∑ i ∈ range m, p^i) := by
    have bp : 0 < b := by linarith
    linarith only [h, show 0 ≤ p * (1/b) by positivity]
  have h₁ := mul_le_mul_of_nonneg_left u pp.le
  have h₂ : p * (m * (s-p)) ≤ p + m := by
    apply le_of_mul_le_mul_right _ (pow_pos pp m)
    nlinarith only [h₁,sum_sharp hp hm]
  have h₃ : p * (s - p - (m:ℝ)⁻¹) ≤ 1 := by
    apply le_of_mul_le_mul_left _ mp
    have hi : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀ mp.ne'
    nlinarith only [h₂,congrArg (fun z => p*z) hi]
  have h₄ : s - p - (m:ℝ)⁻¹ ≤ 1 := by nlinarith only [h₃, mul_le_mul_of_nonneg_right hp err.le]
  have h₅ := pow_le_of_le_one err.le h₄ (show m ≠ 0 by omega)
  exact le_trans (mul_le_mul_of_nonneg_left h₅ pp.le) h₃

end SigmaRoot
/-! One root estimate for every degree between one and the chosen maximum. -/

namespace SigmaRoot
open Finset

lemma low_error {p s t b : ℝ} {m e : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (tp : 0 < t) (hb : 2 ≤ b)
    (he : 0 < e) (em : e < m) (ht : t ^ m = p ^ e)
    (v : s ^ m = (∑ i ∈ range (e+1), p^i) - 1/b) :
    0 < s - t ∧ p * (s - t)^m ≤ 1 := by
  have pp : 0 < p := by linarith
  have bp : 0 < b := by linarith
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  rw [sum_range_succ] at v
  have one : 1 ≤ ∑ i ∈ range e, p^i := by
    simpa using Finset.single_le_sum (f:=fun i => p^i) (fun _ _ => pow_nonneg pp.le _)
      (mem_range.mpr he)
  have h : t < s := by
    rw [← pow_lt_pow_iff_left₀ tp.le sp (show m ≠ 0 by omega), ht, v]
    linarith only [one,one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hb]
  have st := sub_pos.mpr h
  refine ⟨st,?_⟩
  have bound : p * (s - t) ≤ t := by
    have up := mul_le_mul_of_nonneg_left (tangent sp tp m) pp.le
    have g := mul_le_mul_of_nonneg_left (sum_bound hp e) tp.le
    have k := (show (e:ℝ) ≤ m by exact_mod_cast em.le)
    have l := mul_le_mul_of_nonneg_right k (show 0 ≤ t*p^e by positivity)
    rw [ht,v] at up
    apply le_of_mul_le_mul_right _ (show 0 < m*p^e by positivity)
    nlinarith only [up,g,l,show 0 ≤ p*t*(1/b) by positivity]
  have bd := pow_le_pow_left₀ (show 0 ≤ p*(s-t) by positivity) bound m
  rw [mul_pow, ht] at bd
  apply le_of_mul_le_mul_left _ (pow_pos pp e)
  rw [← mul_assoc, ← pow_succ, mul_one]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp em) (pow_nonneg st.le m)) bd

noncomputable def root (m : ℕ) (x : ℝ) : ℝ := x ^ (m:ℝ)⁻¹

lemma root_pow {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    root m x ^ m = x := Real.rpow_inv_natCast_pow hx hm.ne'

lemma pow_root {m : ℕ} {x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) :
    root m (x ^ m) = x := Real.pow_rpow_inv_natCast hx hm.ne'

lemma root_pos {x : ℝ} (hx : 0 < x) (m : ℕ) :
    0 < root m x := Real.rpow_pos_of_pos hx _

lemma error {p s b : ℝ} {m e : ℕ} (hp : 1 ≤ p) (sp : 0 ≤ s) (hb : 2 ≤ b)
    (hm : 1 < m) (he : 0 < e) (em : e ≤ m)
    (v : s ^ m = (∑ i ∈ range (e+1), p^i) - 1/b) :
    let h := s - root m (p^e) - (if e=m then (m:ℝ)⁻¹ else 0)
    0 < h ∧ p * h^m ≤ 1 := by
  have pp : 0 < p := by linarith
  have mp : 0 < m := by omega
  dsimp only
  rcases em.eq_or_lt with rfl | l
  · simpa [pow_root mp pp.le] using high_error hp sp hb hm v
  · simp only [l.ne, ↓reduceIte, sub_zero]
    exact low_error hp sp (root_pos (pow_pos pp _) _) hb he l
      (root_pow mp (pow_nonneg pp.le _)) v

end SigmaRoot
/-! The real root of a product of a small cofactor and a prime power
obeys a one-sided affine estimate. -/

namespace SigmaRoot

structure Rule where
  gain : ℕ
  base : ℕ
  degree : ℕ
  gain_ge : 2 ≤ gain
  base_pos : 0 < base
  degree_pos : 0 < degree

noncomputable def slope (m : ℕ) (r : Rule) : ℝ :=
  root m ((r.gain:ℝ)/r.base)

noncomputable def shift (m : ℕ) (r : Rule) : ℝ :=
  if r.degree = m then (m:ℝ)⁻¹ else 0

lemma slope_pos (m : ℕ) (r : Rule) : 0 < slope m r :=
  root_pos (div_pos (by exact_mod_cast (show 0 < r.gain from lt_of_lt_of_le (by decide) r.gain_ge))
    (by exact_mod_cast r.base_pos)) _

lemma slope_pow {m : ℕ} (mp : 0 < m) (r : Rule) :
    (slope m r)^m = (r.gain:ℝ)/r.base :=
  root_pow mp (by positivity)

lemma shift_nonneg (m : ℕ) (r : Rule) : 0 ≤ shift m r := by
  unfold shift
  split <;> positivity

def Edge (m : ℕ) (r : Rule) (x y : ℝ) : Prop :=
  r.degree ≤ m ∧ 0 < y ∧ ∃ p : ℝ, 1 ≤ p ∧ x = root m (p^r.degree) ∧
    (r.base:ℝ)*y^m + 1 = r.gain * ∑ i ∈ Finset.range (r.degree+1), p^i

lemma affine {m : ℕ} {r : Rule} {x y : ℝ} (hm : 1 < m) (h : Edge m r x y) :
    ∃ δ : ℝ, 0 < δ ∧ x * δ^m ≤ 1 ∧ y = slope m r * (x + shift m r + δ) := by
  obtain ⟨le,yp,p,hp,hx,eqn⟩ := h
  have pp : 0 < p := by linarith
  have mp : 0 < m := by omega
  have a := slope_pos m r
  have d : (2:ℝ) ≤ r.gain := by exact_mod_cast r.gain_ge
  have dp : (0:ℝ) < r.gain := by linarith
  have cp : (0:ℝ) < r.base := by exact_mod_cast r.base_pos
  have v : (y/slope m r)^m = (∑ i ∈ Finset.range (r.degree+1), p^i) - 1/r.gain := by
    rw [div_pow,slope_pow mp]
    field_simp
    linarith only [eqn]
  have gap := error hp (div_nonneg yp.le a.le) d hm r.degree_pos le v
  rw [← hx] at gap
  let δ := (y/slope m r) - x - shift m r
  have t : x ≤ p := by
    rw [hx, ← pow_le_pow_iff_left₀ (root_pos (pow_pos pp _) m).le pp.le mp.ne',
      root_pow mp (pow_nonneg pp.le _)]
    exact pow_le_pow_right₀ hp le
  have dp' : 0 < δ := gap.1
  refine ⟨δ, dp', (mul_le_mul_of_nonneg_right t (pow_nonneg dp'.le _)).trans gap.2, ?_⟩
  have h : x+shift m r+δ = y/slope m r := by dsimp [δ]; ring
  rw [h,mul_div_cancel₀ _ a.ne']

lemma step_approx {m : ℕ} {r : Rule} {x y ε : ℝ}
    (hm : 1 < m) (h : Edge m r x y) (ep : 0 < ε) (large : (slope m r / ε)^m < x) :
    slope m r * (x+shift m r) < y ∧ y < slope m r * (x+shift m r) + ε := by
  have a := slope_pos m r
  obtain ⟨δ, dp, bd, eq⟩ := affine hm h
  have small : slope m r * δ < ε := by
    by_contra! big
    have lg : (1:ℝ) ≤ slope m r / ε * δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ep, one_mul]
      exact big
    have b := one_le_pow₀ lg (n:=m)
    rw [mul_pow] at b
    exact (not_lt_of_ge bd) (b.trans_lt (mul_lt_mul_of_pos_right large (pow_pos dp _)))
  rw [eq, mul_add (slope m r) _ δ]
  exact ⟨lt_add_of_pos_right _ (mul_pos a dp), add_lt_add_right small _⟩

end SigmaRoot
/-! Approximation along an arbitrary finite string of rules.
The total error is strictly positive on every nonempty string. -/

namespace SigmaRoot

inductive Path (m : ℕ) : List Rule → ℝ → ℝ → Prop
  | nil (x : ℝ) : Path m [] x x
  | cons {r w x y z} : Edge m r x y → Path m w y z → Path m (r::w) x z

noncomputable def scale (m : ℕ) (w : List Rule) : ℝ :=
  (w.map (slope m)).prod

noncomputable def offset (m : ℕ) : List Rule → ℝ
  | [] => 0
  | r :: w => scale m w * slope m r * shift m r + offset m w

lemma scale_pos (m : ℕ) (w : List Rule) : 0 < scale m w := by
  induction w with
  | nil => simp [scale]
  | cons r w ih => simpa [scale] using mul_pos (slope_pos m r) ih

lemma scale_cons (m : ℕ) (r : Rule) (w : List Rule) :
    scale m (r::w) = slope m r * scale m w := by simp [scale]

lemma path_strict {m : ℕ} {w : List Rule} {x y : ℝ} (hm : 1 < m) (t : Path m w x y) :
    scale m w * x + offset m w ≤ y ∧ (w ≠ [] → scale m w * x + offset m w < y) := by
  induction t with
  | nil z => simp [scale,offset]
  | @cons r w x y z a _ ih =>
    obtain ⟨δ,d,_,e⟩ := affine hm a
    have h := mul_pos (mul_pos (scale_pos m w) (slope_pos m r)) d
    have l : scale m (r::w)*x + offset m (r::w) < z := by
      rw [scale_cons,offset]
      have v := ih.1
      rw [e] at v
      linarith only [h,v]
    exact ⟨l.le,fun _ => l⟩

lemma path_close {m : ℕ} (hm : 1 < m) (w : List Rule) (ε : ℝ) (ep : 0 < ε) :
    ∃ T : ℝ, ∀ x y, Path m w x y → T < x → y < scale m w * x + offset m w + ε := by
  induction w generalizing ε with
  | nil =>
    refine ⟨0,fun x y t _ => ?_⟩
    cases t
    simpa [scale,offset]
  | cons r w ih =>
    obtain ⟨T,hT⟩ := ih (ε/2) (by positivity)
    let η := ε/2 / scale m w
    have sp := scale_pos m w
    have hp := slope_pos m r
    have hη : 0 < η := div_pos (by positivity) sp
    refine ⟨max ((slope m r / η)^m) (T/slope m r),?_⟩
    intro x z path large
    obtain ⟨l₁,l₂⟩ := max_lt_iff.mp large
    cases path with
    | @cons _ _ _ y _ edge tail =>
      obtain ⟨left,right⟩ := step_approx hm edge hη l₁
      have ly : T < y := by
        rw [div_lt_iff₀ hp] at l₂
        nlinarith only [l₂,left,mul_nonneg hp.le (shift_nonneg m r)]
      have l := hT y z tail ly
      have g := mul_lt_mul_of_pos_left right sp
      have eq : scale m w * η = ε/2 := mul_div_cancel₀ _ sp.ne'
      rw [scale_cons,offset]
      linarith only [l,g,eq]

lemma rational_gap {a b : ℕ} {s : ℝ} (bp : 0 < b) (ha : s*b = a) (u : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℕ, s*x+u < y → s*x+u+ε ≤ y := by
  let v := u * (b:ℝ)
  let c : ℤ := ⌊v⌋ + 1
  have bc : 0 < (b:ℝ) := by exact_mod_cast bp
  have vc : v < (c:ℝ) := by simp [c]
  refine ⟨((c:ℝ)-v)/b, div_pos (sub_pos.mpr vc) bc, ?_⟩
  intro x y h
  have l : v < ((y:ℤ)*b - (a:ℤ)*x : ℤ) := by
    push_cast
    dsimp only [v]
    nlinarith only [mul_lt_mul_of_pos_right h bc,congrArg (fun z => z*(x:ℝ)) ha]
  have k : c ≤ (y:ℤ)*b - (a:ℤ)*x := Int.add_one_le_iff.mpr (Int.floor_lt.mpr l)
  have kr : (c:ℝ) ≤ (y:ℝ)*b - (a:ℝ)*x := by exact_mod_cast k
  rw [← le_sub_iff_add_le',div_le_iff₀ bc]
  dsimp only [v]
  nlinarith only [kr,congrArg (fun z => z*(x:ℝ)) ha]

theorem word_bound {m : ℕ} {w : List Rule} (hm : 1 < m) (ne : w ≠ [])
    {a b : ℕ} (bp : 0 < b) (h : scale m w * b = a) :
    ∃ T : ℝ, ∀ x y : ℕ, Path m w x y → (x:ℝ) ≤ T := by
  obtain ⟨ε,ep,gap⟩ := rational_gap bp h (offset m w)
  obtain ⟨T,hT⟩ := path_close hm w ε ep
  refine ⟨T,?_⟩
  intro x y t
  exact le_of_not_gt fun l => (not_le_of_gt (hT x y t l)) (gap x y ((path_strict hm t).2 ne))

end SigmaRoot
/-! A bound uniform in words of a fixed length over a fixed finite alphabet. -/

namespace SigmaRoot
open Finset
variable {ι : Type*}

def chunk (f : ℕ → ι) (i : ℕ) : ℕ → List ι
  | 0 => []
  | k+1 => f i :: chunk f (i+1) k

lemma length_chunk (f : ℕ → ι) (i k : ℕ) : (chunk f i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [chunk,ih]

lemma chunk_add (f : ℕ → ι) (i k l : ℕ) :
    chunk f i (k+l) = chunk f i k ++ chunk f (i+k) l := by
  induction k generalizing i with
  | zero => simp [chunk]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [chunk,List.cons_append,ih]
    rw [show i+1+k=i+(k+1) by omega]

variable [Fintype ι] [DecidableEq ι]

lemma product_counts (R : ι → Rule) (w : List ι) (m : ℕ) :
    scale m (w.map R) = ∏ i, (slope m (R i))^(w.count i) := by
  induction w with
  | nil => simp [scale]
  | cons a w ih =>
    change slope m (R a) * scale m (w.map R) = _
    rw [ih]
    simp only [List.count_cons,pow_add,Finset.prod_mul_distrib]
    simp [mul_comm]

lemma rational (R : ι → Rule) {w : List ι} {m : ℕ} (mp : 0 < m)
    (dvd : ∀ j, m ∣ w.count j) : ∃ a b : ℕ, 0 < b ∧ scale m (w.map R) * b = a := by
  choose v eq using (show ∀ j, ∃ b, w.count j = m*b from dvd)
  refine ⟨∏ j, (R j).gain^(v j), ∏ j, (R j).base^(v j),
    Finset.prod_pos (fun j _ => pow_pos (R j).base_pos _),?_⟩
  rw [product_counts,Nat.cast_prod,Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [eq j,pow_mul,slope_pow mp]
  push_cast
  have nz : (R j).base ≠ 0 := (R j).base_pos.ne'
  rw [div_pow]
  field_simp

def words : ℕ → Finset (List ι)
  | 0 => {[]}
  | k+1 => insert [] (Finset.univ.biUnion fun a => (words k).image (List.cons a))

lemma word_mem {w : List ι} {k : ℕ} (h : w.length ≤ k) : w ∈ words k := by
  induction k generalizing w with
  | zero => simp_all [words]
  | succ k ih =>
    cases w with
    | nil => simp [words]
    | cons a w =>
      rw [words]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,
        mem_image.mpr ⟨w,ih (by simpa using h),rfl⟩⟩)

theorem uniform_bound (R : ι → Rule) (L D : ℕ) :
    ∃ H : ℕ, ∀ (w : List ι) (m : ℕ), w ≠ [] → w.length ≤ L →
      1 < m → m ≤ D → (∀ j, m ∣ w.count j) →
        ∀ x y : ℕ, Path m (w.map R) x y → x ≤ H := by
  classical
  let good (v : List ι × ℕ) (h : ℕ) := v.1 ≠ [] → 1 < v.2 → (∀ j, v.2 ∣ v.1.count j) →
    ∀ x y : ℕ, Path v.2 (v.1.map R) x y → x ≤ h
  have each (v : List ι × ℕ) : ∃ h, good v h := by
    obtain ⟨w,m⟩ := v
    by_cases ok : w ≠ [] ∧ 1 < m ∧ ∀ j, m ∣ w.count j
    · obtain ⟨ne,hm,div⟩ := ok
      obtain ⟨a,b,bp,eq⟩ := rational R (show 0 < m by omega) div
      obtain ⟨t,ht⟩ := word_bound hm (by simpa using ne : w.map R ≠ []) bp eq
      obtain ⟨n,hn⟩ := exists_nat_gt t
      exact ⟨n,fun _ _ _ x y h => by exact_mod_cast ((ht x y h).trans hn.le)⟩
    · exact ⟨0,fun a b c => (ok ⟨a,b,c⟩).elim⟩
  choose h hh using each
  refine ⟨((words L : Finset (List ι)) ×ˢ range (D+1)).sup h,?_⟩
  intro w m ne len hm md div x y path
  exact (hh (w,m) ne hm div x y path).trans (le_sup
    (mem_product.mpr ⟨word_mem len,mem_range.mpr (by change m < D+1; omega)⟩))

end SigmaRoot
/-! A combinatorial bound independent of the length of a block.
Record every color still visible to the left without a higher intervening degree. -/

namespace SigmaRoot
open Finset

theorem visible {α : Type*} [Fintype α] (c : ℕ → α) (d : α → ℕ) (L : ℕ)
    (big : 2 ^ Fintype.card α < ((range (L+1)).filter (fun i => 1 < d (c i))).card) :
    ∃ a b : ℕ, a < b ∧ b ≤ L ∧ 1 < d (c b) ∧ c a = c b ∧
      ∀ j ∈ Icc a b, d (c j) ≤ d (c b) := by
  classical
  let seen (i : ℕ) : Finset α := univ.filter (fun z => ∃ a ≤ i, c a = z ∧
    ∀ j ∈ Icc a i, d (c j) ≤ d z)
  let S := (range (L+1)).filter (fun i => 1 < d (c i))
  have bound : (univ : Finset (Finset α)).card < S.card := by
    simpa only [card_univ,Fintype.card_finset] using big
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to bound
    (f:=seen) (fun _ _ => mem_univ _)
  wlog lt : i < j generalizing i j
  · exact this j hj i hi ne.symm eq.symm (by omega)
  have right : j ∈ Ioc i j := mem_Ioc.mpr ⟨lt,le_rfl⟩
  obtain ⟨b,hb,maxb⟩ := (Ioc i j).exists_max_image (fun t => d (c t)) ⟨j,right⟩
  obtain ⟨ib,bj⟩ := mem_Ioc.mp hb
  have h : c b ∈ seen j := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,b,bj,rfl,?_⟩
    intro t ht
    obtain ⟨l,u⟩ := mem_Icc.mp ht
    exact maxb _ (mem_Ioc.mpr ⟨lt_of_lt_of_le ib l,u⟩)
  rw [← eq] at h
  obtain ⟨a,ai,ab,top⟩ := (mem_filter.mp h).2
  have jl := mem_range.mp (mem_filter.mp hj).1
  refine ⟨a,b,by omega,by omega,((mem_filter.mp hj).2.trans_le (maxb j right)),ab,?_⟩
  intro t ht
  obtain ⟨l,u⟩ := mem_Icc.mp ht
  rcases le_or_gt t i with left | large
  · exact top t (mem_Icc.mpr ⟨l,left⟩)
  · exact maxb t (mem_Ioc.mpr ⟨large,u.trans bj⟩)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem degree_pair (R : ι → Rule) (f : ℕ → ι) (L D : ℕ)
    (cap : ∀ i ≤ L, (R (f i)).degree ≤ D)
    (big : 2 ^ Fintype.card (ι × (ι → Fin (D+1))) <
      ((range (L+1)).filter (fun i => 1 < (R (f i)).degree)).card) :
    ∃ a k m : ℕ, 0 < k ∧ a+k ≤ L ∧ 1 < m ∧ m ≤ D ∧ (R (f a)).degree = m ∧
      (R (f (a+k))).degree = m ∧ (∀ i ∈ Icc a (a+k), (R (f i)).degree ≤ m) ∧
      ∀ j, m ∣ (chunk f a k).count j := by
  let c : ℕ → ι × (ι → Fin (D+1)) := fun i => (f i,fun j =>
    ⟨((chunk f 0 i).count j % (R (f i)).degree) % (D+1),Nat.mod_lt _ (by omega)⟩)
  obtain ⟨a,b,ab,bl,mb,eq,top⟩ := visible c (fun z => (R z.1).degree) L big
  change 1 < (R (f b)).degree at mb
  have same : f a = f b := congrArg Prod.fst eq
  have bk : a+(b-a) = b := by omega
  refine ⟨a,b-a,(R (f b)).degree,by omega,by omega,mb,cap b bl,by rw [same],by rw [bk],
    by rw [bk]; exact top,?_⟩
  intro j
  have e := congrArg Fin.val (congrFun (congrArg Prod.snd eq) j)
  dsimp only [c] at e
  have le := cap b bl
  have lo := Nat.mod_lt ((chunk f 0 a).count j) (R (f b)).degree_pos
  have hi := Nat.mod_lt ((chunk f 0 b).count j) (R (f b)).degree_pos
  rw [same,Nat.mod_eq_of_lt (show (chunk f 0 a).count j % (R (f b)).degree < D+1 by omega),
    Nat.mod_eq_of_lt (show (chunk f 0 b).count j % (R (f b)).degree < D+1 by omega)] at e
  have add : (chunk f 0 b).count j = (chunk f 0 a).count j + (chunk f a (b-a)).count j := by
    simpa only [bk,zero_add,List.count_append] using congrArg (List.count j) (chunk_add f 0 a (b-a))
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((chunk f 0 a).count j))
  rw [← add, Nat.add_zero]
  exact e.symm

end SigmaRoot
/-! Counting positions of degree at least two in a finite sequence of rules. -/

namespace SigmaRoot
open Finset
variable {ι : Type*}

lemma raw_path (R : ι → Rule) (f : ℕ → ι) (p : ℕ → ℕ) {m a k : ℕ}
    (hm : 1 < m) (pos : ∀ i ∈ Icc a (a+k), 0 < p i)
    (maximal : ∀ i ∈ Icc a (a+k), (R (f i)).degree ≤ m)
    (edge : ∀ i ∈ Ico a (a+k), (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
      (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j) :
    Path m ((chunk f a k).map R) (root m ((p a:ℝ)^(R (f a)).degree))
      (root m ((p (a+k):ℝ)^(R (f (a+k))).degree)) := by
  induction k generalizing a with
  | zero => exact Path.nil _
  | succ k ih =>
    have eq := edge a (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    have ap : 0 < (p a:ℝ) := by exact_mod_cast pos a (mem_Icc.mpr ⟨le_rfl,by omega⟩)
    have np : 0 < (p (a+1):ℝ) := by
      exact_mod_cast pos (a+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have ed : Edge m (R (f a)) (root m ((p a:ℝ)^(R (f a)).degree))
        (root m ((p (a+1):ℝ)^(R (f (a+1))).degree)) := by
      refine ⟨maximal _ (mem_Icc.mpr ⟨le_rfl,by omega⟩),
        root_pos (pow_pos np _) _, p a, ?_, rfl, ?_⟩
      · exact_mod_cast (show 1 ≤ p a from pos a (mem_Icc.mpr ⟨le_rfl,by omega⟩))
      · rw [root_pow (show 0 < m by omega) (pow_nonneg np.le _)]
        exact_mod_cast eq
    rw [chunk,List.map_cons,show a+(k+1) = a+1+k by omega]
    apply Path.cons ed
    refine ih (a:=a+1) ?_ ?_ ?_
    · intro i h
      exact pos i (by simp only [mem_Icc] at h ⊢; omega)
    · intro i h
      exact maximal i (by simp only [mem_Icc] at h ⊢; omega)
    · intro i h
      exact edge i (by simp only [mem_Ico] at h ⊢; omega)

variable [Fintype ι] [DecidableEq ι]

theorem rule_count (R : ι → Rule) (L D : ℕ) :
    ∃ H : ℕ, ∀ (f : ℕ → ι) (p : ℕ → ℕ), (∀ i ≤ L, H < p i) →
      (∀ i ≤ L, (R (f i)).degree ≤ D) →
      (∀ i < L, (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
        (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j) →
      ((range (L+1)).filter (fun i => 1 < (R (f i)).degree)).card ≤
        2 ^ Fintype.card (ι × (ι → Fin (D+1))) := by
  obtain ⟨H,hH⟩ := uniform_bound R L D
  refine ⟨H,?_⟩
  intro f p large cap edge
  by_contra! bad
  obtain ⟨a,k,m,kp,lim,hm,md,left,right,top,dvd⟩ := degree_pair R f L D cap bad
  have pos (i : ℕ) (hi : i ∈ Icc a (a+k)) : 0 < p i :=
    lt_of_le_of_lt (Nat.zero_le H) (large _ ((mem_Icc.mp hi).2.trans lim))
  have t := raw_path R f p hm pos top
    (fun i hi => edge _ ((mem_Ico.mp hi).2.trans_le lim))
  rw [left,right,pow_root (by omega) (by positivity),pow_root (by omega) (by positivity)] at t
  have ne : chunk f a k ≠ [] := by
    intro z
    have h := length_chunk f a k
    rw [z,List.length_nil] at h
    omega
  exact (not_le_of_gt (large a (by omega)))
    (hH (chunk f a k) m ne (by rw [length_chunk]; omega) hm md dvd (p a) (p (a+k)) t)

end SigmaRoot
/-! An absolute bound independent of the window length for locations
with a nonsimple dominant prime power in sufficiently high windows. -/

namespace SigmaRoot
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def rule {B D : ℕ} (v : Fin (B+1) × Fin (B+1) × Fin (D+1)) : Rule where
  gain := max 2 (σ 1 v.1.val)
  base := max 1 v.2.1.val
  degree := max 1 v.2.2.val
  gain_ge := le_max_left ..
  base_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)
  degree_pos := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma sigma_ge_two {c : ℕ} (hc : 1 < c) : 2 ≤ σ 1 c := by
  rw [sigma_one_apply]
  have h : c ∈ c.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  exact le_trans hc (Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) h)

theorem bounded_positions (B D : ℕ) :
    ∃ K : ℕ, ∀ L : ℕ, ∃ N : ℕ, ∀ x c p e : ℕ → ℕ,
      (∀ i ≤ L, N < x i) → (∀ i < L, x (i+1)+1 = σ 1 (x i)) →
      (∀ i ≤ L, 1 < c i ∧ c i ≤ B ∧ (p i).Prime ∧ (c i).Coprime (p i) ∧
        0 < e i ∧ e i ≤ D ∧ x i = c i * p i ^ e i) →
      ((range (L+1)).filter (fun i => 1 < e i)).card ≤ K := by
  let A := Fin (B+1) × Fin (B+1) × Fin (D+1)
  let R : A → Rule := rule
  refine ⟨2 ^ Fintype.card (A × (A → Fin (D+1))),?_⟩
  intro L
  obtain ⟨H,hH⟩ := rule_count R L D
  refine ⟨B * (H+1)^D,?_⟩
  intro x c p e high step data
  let f : ℕ → A := fun i =>
    (⟨c i % (B+1),Nat.mod_lt _ (by omega)⟩,
     ⟨c (i+1) % (B+1),Nat.mod_lt _ (by omega)⟩,
     ⟨e i % (D+1),Nat.mod_lt _ (by omega)⟩)
  have large (i : ℕ) (hi : i ≤ L) : H < p i := by
    obtain ⟨_,cb,_,_,_,ed,eq⟩ := data i hi
    by_contra! bad
    apply not_le_of_gt (high i hi)
    rw [eq]
    exact Nat.mul_le_mul cb ((Nat.pow_le_pow_left (show p i ≤ H+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) ed))
  have deg (i : ℕ) (hi : i ≤ L) : (R (f i)).degree = e i := by
    obtain ⟨_,_,_,_,ep,ed,_⟩ := data i hi
    change max 1 (e i % (D+1)) = _
    rw [Nat.mod_eq_of_lt (by omega),max_eq_right ep]
  have cap (i : ℕ) (hi : i ≤ L) : (R (f i)).degree ≤ D := by
    rw [deg i hi]
    exact (data i hi).2.2.2.2.2.1
  have edge (i : ℕ) (hi : i < L) :
      (R (f i)).base * (p (i+1))^(R (f (i+1))).degree + 1 =
        (R (f i)).gain * ∑ j ∈ range ((R (f i)).degree+1), (p i)^j := by
    obtain ⟨cg,cb,pr,cp,_,_,val⟩ := data i hi.le
    obtain ⟨ng,nb,_,_,_,_,nval⟩ := data (i+1) hi
    have b : (R (f i)).base = c (i+1) := by
      change max 1 (c (i+1) % (B+1)) = _
      rw [Nat.mod_eq_of_lt (by omega),max_eq_right (by omega)]
    have g : (R (f i)).gain = σ 1 (c i) := by
      change max 2 (σ 1 (c i % (B+1))) = _
      rw [Nat.mod_eq_of_lt (by omega),max_eq_right (sigma_ge_two cg)]
    rw [b,g,deg i hi.le,deg (i+1) hi,← nval,step i hi,val,
      isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right _),sigma_one_apply_prime_pow pr]
  have eq : (range (L+1)).filter (fun i => 1 < e i) =
      (range (L+1)).filter (fun i => 1 < (R (f i)).degree) :=
    Finset.filter_congr fun i hi => by rw [deg i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  exact hH f p large cap edge

end SigmaRoot

#print axioms SigmaRoot.bounded_positions

/-! Square terms and odd prime powers with a separate square cofactor. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

def Entry (w c p e : ℕ) :=
  1< c ∧ p.Prime ∧ c.Coprime p ∧ w=c*p^e ∧ IsSquare c ∧ Odd p ∧ 0< e ∧
    (IsSquare w ∨ e=1 ∨ 9≤ e)

variable {w y c p e : ℕ}

namespace Entry
variable (h : Entry w c p e)
include h

lemma pos : 0< w := by
  rw [h.2.2.2.1]
  exact Nat.mul_pos (Nat.zero_lt_of_lt h.1) (pow_pos h.2.1.pos _)

lemma parity : Odd w ↔ Odd c := by
  rw [h.2.2.2.1,Nat.odd_mul]
  exact and_iff_left (h.2.2.2.2.2.1.pow)

lemma strong (g : 9≤ e) : Strong w c := by
  obtain ⟨cl,pr,cp,v,sq,po,_⟩ := h
  exact ⟨Nat.zero_lt_of_lt cl,sq,p,e,pr,po,cp,g,v⟩

lemma simple (odd : Odd c) (g : e=1) : Simple w c := by
  obtain ⟨cl,pr,cp,v,sq,_⟩ := h
  rw [g,pow_one] at v
  exact ⟨odd,sq,cl,p,pr,cp,v⟩

lemma once (g : e=1) (st : y+1=σ 1 w) : Step c w y ∧ Odd y := by
  obtain ⟨cl,pr,cp,v,_,po,_⟩ := h
  rw [g,pow_one] at v
  have f : σ 1 p=p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) pr
  rw [v,isMultiplicative_sigma.map_mul_of_coprime cp,f] at st
  have sn := Nat.sub_add_cancel (show 1 ≤ σ 1 c from le_trans cl.le (above (by omega)))
  constructor
  · unfold Step
    rw [v]
    linear_combination c*sn-c*st
  have ev : 2 ∣ y+1 := by
    rw [st]
    exact dvd_mul_of_dvd_right (by have := Nat.odd_iff.mp po; omega) _
  exact Nat.odd_iff.mpr (by omega)

lemma split (odd : Odd c) (next : Odd y) (st : y+1=σ 1 w) :
    Simple w c ∨ Strong w c := by
  rcases h.2.2.2.2.2.2.2 with sq|g|g
  · have o := sigma_odd h.pos sq
    rw [← st] at o
    have := Nat.odd_iff.mp o
    have := Nat.odd_iff.mp next
    omega
  · exact .inl (h.simple odd g)
  exact .inr (h.strong g)

lemma large {B : ℕ} (cb : c≤ B) (g : 1< e) :
    ∃ v, 0< v ∧ Covers v w ∧ v^2≤ B^2*w := by
  obtain ⟨cl,pr,_,v,_⟩ := h
  rw [v]
  refine ⟨c*p,Nat.mul_pos (by omega) pr.pos,?_,?_⟩
  · intro r rp d
    exact rp.dvd_mul.mpr ((rp.dvd_mul.mp d).imp_right rp.dvd_of_dvd_pow)
  rw [mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left cb _)
    ((Nat.pow_le_pow_right pr.pos g).trans (Nat.le_mul_of_pos_left _ (by omega)))
end Entry

#print axioms Entry.once
#print axioms Entry.split
#print axioms Entry.large
end
end SigmaPulse

/-! A cofactor bound controls every one-step increase, uniformly in the exponent. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

lemma power_cap {p : ℕ} (pr : p.Prime) (e : ℕ) : σ 1 (p^e)≤2*p^e := by
  rw [sigma_one_apply_prime_pow pr]
  induction e with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have v : 2*p^k≤ p^(k+1) := by rw [pow_succ']; exact Nat.mul_le_mul_right _ pr.two_le
    omega

lemma Entry.cost {w c p e y B : ℕ} (h : Entry w c p e)
    (st : y+1=σ 1 w) (cb : c≤ B) : y≤ unit B*w := by
  obtain ⟨cl,pr,cp,v,_⟩ := h
  rw [v,isMultiplicative_sigma.map_mul_of_coprime (cp.pow_right _)] at st
  have z : y+1≤ cap B*(2*p^e) :=
    st.le.trans (Nat.mul_le_mul (capped cb) (power_cap pr e))
  calc
    _ ≤ cap B*(2*p^e) := by omega
    _ = 2*cap B*p^e := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_succ _)
      (v.symm ▸ Nat.le_mul_of_pos_left (p^e) (show 0< c by omega))

structure Flow (x c p e : ℕ → ℕ) : Prop where
  inc : StrictMono x
  step : ∀ i, x (i+1)+1=σ 1 (x i)
  entry : ∀ i, Entry (x i) (c i) (p i) (e i)

namespace Flow
variable {x c p e : ℕ → ℕ} {i j B : ℕ} (z : Flow x c p e)
include z

lemma height (ij : i≤ j) (sm : ∀ k, i≤ k → k< j → c k≤ B) :
    x j ≤ unit B^(j-i)*x i := by
  induction j,ij using Nat.le_induction with
  | base => simp
  | succ j ij ih =>
    have v := ih (fun k kl ku => sm k kl (by omega))
    rw [Nat.succ_sub ij,pow_succ',mul_assoc]
    exact ((z.entry j).cost (z.step j) (sm j ij (by omega))).trans (Nat.mul_le_mul_left _ v)

lemma corridor (ij : i≤ j) (sm : ∀ k, i≤ k → k< j → c k≤ B)
    (mid : ∀ k, i≤ k → k< j → e k=1) :
    ∃ M Q Z, Linear (cap B) M Q Z ∧ Q*x i+Z=M*x j := by
  obtain ⟨M,Q,Z,w⟩ := form (B:=B) (c:=fun k => c (i+k)) (j-i) (by
    intro k kl
    have t := z.entry (i+k)
    exact ⟨t.1,t.2.2.2.2.1,sm _ (by omega) (by omega)⟩)
  refine ⟨M,Q,Z,w.toLinear,?_⟩
  have v := w.apply (fun k => x (i+k)) (by
    intro k kl
    exact ((z.entry (i+k)).once (mid _ (by omega) (by omega)) (z.step _)).1)
  simpa only [Nat.add_zero,Nat.add_sub_of_le ij] using v
end Flow

#print axioms power_cap
#print axioms Flow.height
#print axioms Flow.corridor
end
end SigmaPulse

/-! A high power forces a long interval with exponent one even when the next endpoint is even. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B C i j L : ℕ} (z : Flow x c p e)
include z

theorem Flow.growth (bd : Bound B C) (ij : i< j) (ic : C< x i)
    (sm : ∀ k, i≤ k → k≤ j → c k≤ B)
    (g : 9≤ e i) (f : 1< e j) (mid : ∀ k, i< k → k< j → e k=1) :
    x i^3< x j^2 := by
  obtain ⟨M,Q,Z,u,eq⟩ := z.corridor (i:=i+1) ij
    (fun k a b => sm k (by omega) b.le) mid
  obtain ⟨v,vp,cv,v2⟩ := (z.entry j).large (sm j ij.le le_rfl) f
  by_contra! ys
  have xp := (z.entry i).pos
  have y6 := (Nat.le_self_pow (by decide : 2≠0) (x j)).trans
    (ys.trans (Nat.pow_le_pow_right xp (by decide : 3≤6)))
  apply ic.not_ge (bd _ _ _ _ _ _ _ _ u eq (z.entry _).pos (z.entry _).pos
    (sm i le_rfl ij.le) ((z.entry i).strong g) (z.step i) vp cv y6 ?_)
  have v18 := Nat.pow_le_pow_left v2 18
  rw [←pow_mul,mul_pow,←pow_mul] at v18
  have y9 := Nat.pow_le_pow_left ys 9
  rw [←pow_mul,←pow_mul] at y9
  exact v18.trans (Nat.mul_le_mul_left _ y9)

lemma Flow.quiet (bd : Bound B C) (ic : C< x i) (tall : (unit B^L)^2≤ x i)
    (sm : ∀ k, i≤ k → k≤ i+L → c k≤ B) (g : 9≤ e i) :
    ∀ k, i< k → k≤ i+L → e k=1 := by
  classical
  intro k ik ku
  by_contra ne
  have ek := (z.entry k).2.2.2.2.2.2.1
  have ex : ∃ j, i< j ∧ 1< e j := ⟨k,ik,by omega⟩
  let j := Nat.find ex
  have ju : j≤ k := Nat.find_min' ex ⟨ik,by omega⟩
  obtain ⟨ij,f⟩ : i< j ∧ 1< e j := Nat.find_spec ex
  have high := z.growth bd ij ic (fun l a b => sm l a (by omega)) g f (by
    intro l a b
    have nn : ¬1< e l := fun h => Nat.find_min ex b ⟨a,h⟩
    have := (z.entry l).2.2.2.2.2.2.1
    omega)
  have cost := z.height ij.le (fun l a b => sm l a (by omega))
  have u : unit B^(j-i)≤ unit B^L :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  have bound := cost.trans (Nat.mul_le_mul_right _ u)
  apply high.not_ge
  refine (Nat.pow_le_pow_left bound 2).trans ?_
  rw [mul_pow,pow_succ' (x i) 2]
  exact Nat.mul_le_mul_right _ tall

#print axioms Flow.growth
#print axioms Flow.quiet
end
end SigmaPulse

/-! A bound independent of the length of any high bounded-cofactor window ending at a nonsimple exponent. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {B C a i j : ℕ}

lemma Flow.small_exp (z : Flow x c p e) (bd : Bound B C)
    (ic : C< x i) (tall : (unit B^(j-i))^2≤ x i)
    (sm : ∀ k, i≤ k → k≤ j → c k≤ B)
    (ij : i< j) (f : 1< e j) : e i≤8 := by
  by_contra! hi
  have w := z.quiet bd ic tall (fun k l u => sm k l (by omega)) hi j ij (by omega)
  omega

theorem early (B : ℕ) :
    ∃ K : ℕ, ∀ L : ℕ, ∃ N : ℕ, ∀ (x c p e : ℕ → ℕ) (a : ℕ),
      Flow x c p e → N≤ a → (∀ k, a≤ k → k≤ a+L → c k≤ B) → 1< e (a+L) →
      #{k∈range L | 1< e (a+k)} ≤ K := by
  obtain ⟨K,bnd⟩ := SigmaRoot.bounded_positions B 8
  obtain ⟨C,bd⟩ := bound B
  refine ⟨K,?_⟩
  rintro (_|L)
  · refine ⟨0,?_⟩
    intros
    simp
  obtain ⟨N,h⟩ := bnd L
  refine ⟨N+C+(unit B^(L+1))^2+1,?_⟩
  intro x c p e a z na sm f
  have lo (k : ℕ) : a+k≤ x (a+k) := z.inc.id_le _
  refine h (fun k => x (a+k)) (fun k => c (a+k)) (fun k => p (a+k)) (fun k => e (a+k))
    (fun k _ => by have := lo k; omega) (fun k _ => z.step _) ?_
  intro k kl
  obtain ⟨g,pr,cp,v,_,_,ep,_⟩ := z.entry (a+k)
  have hk := lo k
  refine ⟨g,sm _ (by omega) (by omega),pr,cp,ep,?_,v⟩
  refine z.small_exp bd (by omega) ?_ (fun l l1 l2 => sm _ (by omega) l2)
    (by omega) f
  have t : unit B^(a+(L+1)-(a+k)) ≤ unit B^(L+1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  exact (Nat.pow_le_pow_left t _).trans (by omega)

#print axioms Flow.small_exp
#print axioms early
end
end SigmaPulse

/-! Aperiodicity, including both even terms and square terms. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

variable {x c p e : ℕ → ℕ} {N B L : ℕ} (z : Flow x c p e)
include z

theorem Flow.odd_tail (lp : 0< L) (per : ∀ i, N≤ i → c (i+L)=c i)
    (sm : ∀ i, N≤ i → c i≤ B) : ∃ R, ∀ i, R≤ i → Odd (c i) := by
  obtain ⟨K,w⟩ := early B
  obtain ⟨T,h⟩ := w (L*(K+1))
  refine ⟨N+T+1,?_⟩
  rintro (_|a) big
  · omega
  by_contra bad
  have same (t : ℕ) : c (a+L*t+1)=c (a+1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,show a+(L*t+L)+1=a+L*t+1+L by omega,per _ (by omega),ih]
  have hit (t : ℕ) : 1< e (a+L*t) := by
    have m := z.entry (a+L*t)
    have ep := m.2.2.2.2.2.2.1
    by_contra! lo
    have sy := (m.once (by omega) (z.step _)).2
    exact bad ((same t) ▸ (z.entry _).parity.mp sy)
  have bound := h x c p e a z (by omega) (fun k ka _ => sm k (by omega)) (hit _)
  have card : #(range (K+1)) ≤ #{k ∈ range (L*(K+1)) | 1< e (a+k)} := by
    refine card_le_card_of_injOn (fun t => L*t) ?_ ?_
    · intro t ht
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp ht) lp),hit t⟩
    intro a' _ b' _ eq
    exact Nat.eq_of_mul_eq_mul_left lp eq
  rw [card_range] at card
  omega

theorem Flow.aperiodic (N L : ℕ) (lp : 0< L) :
    ∃ i, N≤ i ∧ c (i+L)≠c i := by
  by_contra! per
  obtain ⟨B,b⟩ := period_bound lp per
  obtain ⟨R,r⟩ := z.odd_tail lp per b
  refine impossible (x:=x) (c:=c) (N:=N+R) (L:=L) (B:=B)
    ⟨z.inc,fun i => (z.entry i).pos,z.step,fun i hi => per i (by omega),
      fun i hi => b i (by omega),lp,?_⟩
  intro i hi
  exact (z.entry i).split (r i (by omega)) ((z.entry (i+1)).parity.mpr (r _ (by omega)))
    (z.step i)

#print axioms Flow.odd_tail
#print axioms Flow.aperiodic
end
end SigmaPulse

/-! The equation pX² - (p-1)Y² = 1 with X a power of p. -/
namespace SigmaPulsePell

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

end SigmaPulsePell


/-! Elementary descent for the even lengths of a geometric square. -/

namespace SigmaPulsePell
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

end SigmaPulsePell


/-! A prime power in the exceptional orbit is already a prime. -/

namespace SigmaPulsePell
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

end SigmaPulsePell

#print axioms SigmaPulsePell.prime_at_power

/-! Choosing proper square cofactors along a hypothetical counterexample. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

open SigmaABC.Orbit
open scoped Nat

variable {x : ℕ → ℕ} {w c p e : ℕ}

theorem proper_part (gt : 1< w) (np : ¬IsPrimePow w) (pr : p.Prime) :
    1< ordCompl[p] w := by
  have cp := Nat.ordCompl_pos p (show w≠0 by omega)
  by_contra! h
  have v : ordCompl[p] w=1 := by omega
  have eq : p^w.factorization p=w := by
    simpa only [v,mul_one] using Nat.ordProj_mul_ordCompl_eq_self w p
  have pos : 0< w.factorization p := by
    by_contra! z
    rw [show w.factorization p=0 by omega,pow_zero] at eq
    omega
  exact np ((isPrimePow_nat_iff _).mpr ⟨_,_,pr,pos,eq⟩)

theorem square_row (gt : 1< w) (np : ¬IsPrimePow w) (sq : IsSquare w) :
    ∃ c p e, Entry w c p e := by
  let p := (ordCompl[2] w).minFac
  have nz : w≠0 := by omega
  have pr : p.Prime := Nat.minFac_prime (proper_part gt np Nat.prime_two).ne'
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
  have su := SigmaPulsePell.factor_square (co.pow_right (w.factorization p))
    (eq ▸ sq : IsSquare (ordCompl[p] w*p^(w.factorization p)))
  exact ⟨_,_,_,proper_part gt np pr,pr,co,eq,su,po,pr.factorization_pos_of_dvd nz dw,.inl sq⟩

theorem form_of_chain (s : Chain x) (i : ℕ) : IsSquare (x i) ∨
    ∃ p e u : ℕ, p.Prime ∧ p % 12 = 1 ∧ (e % 12 = 1 ∨ e % 12 = 9) ∧
      p.Coprime u ∧ x i = p^e * u^2 := by
  by_cases sq : IsSquare (x i)
  · exact .inl sq
  have b : Allowed (σ 1 (x i)-1) := by rw [←s.st,Nat.add_sub_cancel]; exact s.ok _
  obtain ⟨p,e,u,pr,r,h,co,v,_⟩ := normal_form (Nat.zero_lt_of_lt (s.gt i)).ne'
    (s.ok i) b sq
  exact .inr ⟨p,e,u,pr,r,h,co,v⟩

theorem chain_entry (s : Chain x) (i : ℕ) : ∃ c p e, Entry (x i) c p e := by
  have np : ¬IsPrimePow (x i) :=
    fun h => s.comp i (SigmaPulsePell.prime_at_power s.st (form_of_chain s) i h)
  rcases (form_of_chain s) i with sq|⟨p,e,u,pr,r,h,co,v⟩
  · exact square_row (s.gt i) np sq
  have ep : 0< e := by omega
  have m : 1< u^2 := by
    by_contra! l
    rcases Nat.eq_zero_or_pos (u^2) with z|z
    · rw [z,mul_zero] at v; have := s.gt i; omega
    rw [show u^2=1 by omega,mul_one] at v
    exact np ((isPrimePow_nat_iff _).mpr ⟨_,_,pr,ep,v.symm⟩)
  exact ⟨_,_,_,m,pr,co.symm.pow_left 2,v.trans (mul_comm _ _),⟨u,pow_two u⟩,
    Nat.odd_iff.mpr (by omega),ep,.inr (by omega)⟩

#print axioms form_of_chain
#print axioms chain_entry
end
end SigmaPulse

/-! Under the hypotheses of R2.H2 every infinite counterexample has aperiodic square cofactors, for every choice of representations. -/

namespace SigmaPulse
open ArithmeticFunction Finset SigmaDominant SigmaStretch
open scoped ArithmeticFunction.sigma
noncomputable section

theorem direct (n : ℕ) (hn : 1< n)
    (ok : ∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (x i)) ∨
      (∀ i, ∃ c p e, Entry (x i) c p e) ∧
      (∀ c p e : ℕ → ℕ, (∀ i, Entry (x i) (c i) (p i) (e i)) →
        ∀ N L : ℕ, 0< L → ∃ i, N≤ i ∧ c (i+L)≠c i) := by
  intro x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have np (i : ℕ) : ¬ (x i).Prime := fun h => done ⟨i,h.squarefree⟩
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (SigmaABC.Orbit.strict_step ih (np i))
  have inc : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact SigmaABC.Orbit.strict_step (gt i) (np i)
  have edge (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (Nat.zero_lt_of_lt (gt i)).ne')]
  have s : SigmaABC.Orbit.Chain x := ⟨inc,gt,edge,ok,np⟩
  refine .inr ⟨chain_entry s,?_⟩
  intro c p e spec
  exact (show Flow x c p e from ⟨inc,edge,spec⟩).aperiodic

#print axioms direct
end
end SigmaPulse
