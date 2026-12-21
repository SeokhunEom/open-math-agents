import SigmaYewPaper

/-! A valuation obstruction for the six logarithmic ratios at a double contact. -/

/-! The logarithmic numerator of the quadratic at a small value. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

lemma root (h : ν (G x) < 1) : ν x = 1 := by
  rcases lt_trichotomy (ν x) 1 with i|i|i
  · exact (h.ne (tiny ν i)).elim
  · exact i
  · rw [big ν i] at h
    exact (h.not_ge (one_le_pow₀ i.le)).elim

lemma adjacent (h : ν (x+1) < 1) : ν x = 1 := by
  rcases lt_trichotomy (ν x) 1 with i|i|i
  · exact (h.ne (small ν i)).elim
  · exact i
  · rw [large ν i] at h
    exact (h.not_ge i.le).elim

lemma unit (s : ν 2 = 1) (t : ν 3 = 1) (h : ν (G x) < 1) :
    ν (2*x+1) = 1 := by
  have i : ν ((2*x+1)^2-(-3)) < ν (-3) := by
    rw [show (2*x+1)^2-(-3)=2^2*G x by unfold G;ring, map_mul, map_pow, s,
      one_pow, one_mul, Valuation.map_neg, t]
    exact h
  have e := ν.map_eq_of_sub_lt i
  rw [map_pow, Valuation.map_neg, t] at e
  exact (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ)≠0)).mp (by simpa using e)

#print axioms root
#print axioms adjacent
#print axioms unit
end
end SigmaHemlock

/-! Comparison of a coordinate and its factor using the logarithmic derivative. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

def first (x : K) := x / (x+1)
def second (x : K) := x * (2*x+1) / G x

lemma dominate {u v w : Γ} (p : 0 < v) (i : 1 < u → u = v)
    (h : v < 1 → u = 1 ∧ w = 1/v) : u ≤ v * max 1 w := by
  by_cases f : 1 < u
  · exact (i f).le.trans (le_mul_of_one_le_right zero_le (le_max_left _ _))
  by_cases g : v < 1
  · obtain ⟨m,n⟩ := h g
    rw [m,n]
    exact (le_of_eq (mul_one_div_cancel p.ne').symm).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le)
  exact (le_of_not_gt f).trans (one_le_mul_of_one_le_of_one_le
    (le_of_not_gt g) (le_max_left _ _))

lemma linear (h : x+1 ≠ 0) : ν x ≤ ν (x+1) * max 1 (ν (first x)) := by
  apply dominate ((lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero _).mpr h))))
    (fun i => (large ν i).symm)
  intro i
  exact ⟨adjacent ν i,by rw [first,map_div₀,adjacent ν i]⟩

lemma quadratic (s : ν 2 = 1) (t : ν 3 = 1) (h : G x ≠ 0) :
    ν x^2 ≤ ν (G x) * max 1 (ν (second x)) := by
  apply dominate (lt_of_le_of_ne zero_le (Ne.symm ((_root_.map_ne_zero _).mpr h)))
  · intro i
    exact (big ν (lt_of_not_ge fun e => i.not_ge (pow_le_one₀ zero_le e))).symm
  intro i
  simp only [second,map_div₀,map_mul,root ν i,unit ν s t i,one_pow,one_mul,and_self]

#print axioms first
#print axioms second
#print axioms dominate
#print axioms linear
#print axioms quadratic
end
end SigmaHemlock

/-! One of the three logarithmic derivatives has value one at infinity. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

lemma high (s : ν 2 = 1) (p : 1 < ν x) : ν (second x) = 1 := by
  have b : 1 < ν (2*x) := by rw [map_mul,s,one_mul]; exact p
  rw [second,map_div₀,map_mul,large ν b,map_mul,s,one_mul,big ν p,pow_two,
    div_self (mul_pos (zero_lt_one.trans p) (zero_lt_one.trans p)).ne']

lemma maximum (s : ν 2 = 1) (p : 1 < ν (a*(q*r)^2)) :
    ν (first a) = 1 ∨ ν (second q) = 1 ∨ ν (second r) = 1 := by
  by_cases i : 1 < ν a
  · left
    rw [first,map_div₀,large ν i,div_self (zero_lt_one.trans i).ne']
  by_cases j : 1 < ν q
  · exact Or.inr (Or.inl (high ν s j))
  refine Or.inr (Or.inr (high ν s (lt_of_not_ge ?_)))
  intro k
  rw [map_mul,map_pow,map_mul] at p
  exact p.not_ge ((mul_le_of_le_one_right zero_le
    (pow_le_one₀ zero_le ((mul_le_of_le_one_right zero_le k).trans (le_of_not_gt j)))).trans
    (le_of_not_gt i))

lemma product (s : ν 2 = 1) (t : ν 3 = 1) (m : (a+1)*G q*G r = 1) :
    ν (a*(q*r)^2) ≤ max 1 (ν (first a)) * max 1 (ν (second q)) * max 1 (ν (second r)) := by
  obtain ⟨h,k⟩ := mul_ne_zero_iff.mp (ne_zero_of_eq_one m : (a+1)*G q*G r ≠ 0)
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp h
  rw [map_mul,map_pow,map_mul,mul_pow,←mul_assoc]
  apply (mul_le_mul (mul_le_mul (linear ν i) (quadratic ν s t j) zero_le zero_le)
    (quadratic ν s t k) zero_le zero_le).trans
  conv_lhs => equals ν ((a+1)*G q*G r) *
      (max 1 (ν (first a)) * max 1 (ν (second q)) * max 1 (ν (second r))) =>
        rw [map_mul,map_mul]; ac_rfl
  rw [m,map_one,one_mul]

#print axioms high
#print axioms maximum
#print axioms product
end
end SigmaHemlock

/-! Six pairwise bounds contradict the height of the product. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}

def Tight (X u v : K) := ν u = 1 → ν v ^ 2 < ν X

lemma below {w b c : Γ} (p : 1 < w) (i : b^2 < w) (j : c^2 < w) :
    max 1 b * max 1 c < w := by
  have k (u : Γ) (h : u^2 < w) : max 1 u ^ 2 < w := by
    rcases le_total 1 u with e|e
    · rwa [max_eq_right e]
    · rwa [max_eq_left e,one_pow]
  rcases le_total (max 1 b) (max 1 c) with e|e
  · exact (mul_le_mul_of_nonneg_right e zero_le).trans_lt (by simpa [sq] using k c j)
  · exact (mul_le_mul_of_nonneg_left e zero_le).trans_lt (by simpa [sq] using k b i)

lemma exclusion (s : ν 2 = 1) (t : ν 3 = 1) (m : (a+1)*G q*G r = 1)
    (x : X = a*(q*r)^2) (p : 1 < ν X)
    (aq : Tight ν X (first a) (second q)) (ar : Tight ν X (first a) (second r))
    (qa : Tight ν X (second q) (first a)) (qr : Tight ν X (second q) (second r))
    (ra : Tight ν X (second r) (first a)) (rq : Tight ν X (second r) (second q)) : False := by
  subst X
  have d := product ν s t m
  rcases maximum ν s p with u|u|u
  · rw [u,max_self,one_mul] at d
    exact (below p (aq u) (ar u)).not_ge d
  · rw [u,max_self,mul_one] at d
    exact (below p (qa u) (qr u)).not_ge d
  · rw [u,max_self,mul_one] at d
    exact (below p (ra u) (rq u)).not_ge d

#print axioms Tight
#print axioms below
#print axioms exclusion
end
end SigmaHemlock

/-! Strict inequalities from a subfield survive in some valuation of the ambient field. -/

namespace SigmaHemlock
noncomputable section
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}
variable {R : Type} [Field R]

lemma prolong (φ : K →+* R) :
    ∃ B : ValuationSubring R, (∀ z, ν z = 1 → B.valuation (φ z) = 1) ∧ ∀ x y : K, ν x < ν y → B.valuation (φ x) < B.valuation (φ y) := by
  let f : ν.valuationSubring →+* R := φ.comp ν.valuationSubring.toSubring.subtype
  obtain ⟨B,h,k⟩ := IsLocalRing.exists_factor_valuationRing f
  let g := f.codRestrict B.toSubring h
  have m (x : K) (i : ν x < 1) : B.valuation (φ x) < 1 := by
    let w : ν.valuationSubring := ⟨x,(ν.mem_valuationSubring_iff _).mpr i.le⟩
    have j : w ∈ IsLocalRing.maximalIdeal _ := (ν.mem_maximalIdeal_iff _).mpr i
    exact B.mem_nonunits_iff.mp (ValuationSubring.coe_mem_nonunits_iff.mpr
      (show g w ∈ IsLocalRing.maximalIdeal B from fun u => j (IsUnit.of_map g w u)))
  have d (z : K) (a : ν z ≤ 1) : B.valuation (φ z) ≤ 1 :=
    (B.valuation_le_one_iff _).mpr (h ⟨z,(ν.mem_valuationSubring_iff _).mpr a⟩)
  refine ⟨B,fun z e => ?_,fun x y i => ?_⟩
  · apply le_antisymm (d _ e.le)
    have l := d z⁻¹ (by rw [map_inv₀,e,inv_one])
    rw [map_inv₀,map_inv₀] at l
    have nz : z ≠ 0 := fun a => by simp [a] at e
    exact (inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm
      ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr nz))))).mp l
  have hy : 0 < ν y := zero_le.trans_lt i
  have ny : y ≠ 0 := fun e => by simp [e] at hy
  have n := m (x/y) (by rw [map_div₀];exact (div_lt_one₀ hy).mpr i)
  rw [map_div₀,map_div₀] at n
  exact (div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm
    ((_root_.map_ne_zero _).mpr ((_root_.map_ne_zero _).mpr ny))))).mp n

#print axioms prolong
end
end SigmaHemlock

/-! Transfer bounds on the coefficients of proportional gradients through a residue embedding. -/

namespace SigmaHemlock
noncomputable section
open SigmaYew (G big large small tiny)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (ν : Valuation K Γ)
variable {x a q r X : K}
variable {R : Type} [Field R]

def Ratio (φ : K →+* R) (X : K) (u v : R) :=
  u ≠ 0 → ∃ c : K, ν c ^ 2 < ν X ∧ v + φ c * u = 0

theorem contradiction (φ : K →+* R) {a q r : R} (s : ν 2 = 1) (t : ν 3 = 1)
    (m : (a+1)*G q*G r = 1) (x : φ X = a*(q*r)^2) (p : 1 < ν X)
    (aq : Ratio ν φ X (first a) (second q)) (ar : Ratio ν φ X (first a) (second r))
    (qa : Ratio ν φ X (second q) (first a)) (qr : Ratio ν φ X (second q) (second r))
    (ra : Ratio ν φ X (second r) (first a)) (rq : Ratio ν φ X (second r) (second q)) : False := by
  obtain ⟨B,e,l⟩ := prolong ν φ
  let w := B.valuation
  have d {u v : R} (h : Ratio ν φ X u v) : Tight w (φ X) u v := by
    intro a
    obtain ⟨c,i,b⟩ := h (fun y => by simp [y] at a)
    have j := l (c^2) X (by rwa [map_pow])
    rw [map_pow,map_pow] at j
    rw [eq_neg_of_add_eq_zero_left b,Valuation.map_neg,map_mul,a,mul_one]
    exact j
  exact exclusion w (by simpa only [map_ofNat] using e _ s) (by simpa only [map_ofNat] using e _ t) m x
    (by simpa using l 1 X (by rwa [map_one])) (d aq) (d ar) (d qa) (d qr) (d ra) (d rq)

#print axioms Ratio
#print axioms contradiction
end
end SigmaHemlock
