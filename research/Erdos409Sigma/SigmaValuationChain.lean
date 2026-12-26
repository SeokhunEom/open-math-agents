import Mathlib

/-! The greatest index attaining a weighted Gauss norm. Ties are resolved toward the higher degree. -/

namespace SigmaDolomite
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}

structure Peak (A : ℕ → Γ) (i : ℕ) : Prop where
  all : ∀ j, A j ≤ A i
  later : ∀ j, i < j → A j < A i

lemma Peak.unique (u : Peak A i) (v : Peak A j) : i=j :=
  le_antisymm (le_of_not_gt (fun h => (v.later _ h).not_ge (u.all _)))
    (le_of_not_gt (fun h => (u.later _ h).not_ge (v.all _)))

def wt (ν : Valuation K Γ) (P : Polynomial K) (z : Γ) (i : ℕ) :=
  ν (P.coeff i)*z^i

lemma peak_exists (ν : Valuation K Γ) (P : Polynomial K) (z : Γ)
    (h : ν (P.coeff 0) = 1) : ∃ i ≤ P.natDegree, Peak (wt ν P z) i := by
  let F := wt ν P z
  let S := range (P.natDegree+1)
  have f : 0∈S := mem_range.mpr (Nat.succ_pos _)
  obtain ⟨i,hi,p⟩ := exists_max_image S F ⟨0,f⟩
  have b : 0 < F i := lt_of_lt_of_le (by simp [F,wt,h] : 0 < F 0) (p 0 f)
  let T := S.filter fun j => F j = F i
  have m : T.Nonempty := ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩
  let k := T.max' m
  have e : k∈T := T.max'_mem _
  obtain ⟨u,v⟩ := mem_filter.mp e
  have l (j) (t : j∉S) : F j < F k := by
    rw [v]
    have a : P.natDegree < j := by simp only [S,mem_range] at t;omega
    simp only [F,wt,coeff_eq_zero_of_natDegree_lt a,map_zero,zero_mul]
    exact b
  refine ⟨k,Nat.lt_succ_iff.mp (mem_range.mp u),⟨?_,?_⟩⟩
  · intro j
    by_cases t : j∈S
    · exact (p j t).trans_eq v.symm
    exact (l j t).le
  intro j g
  by_cases t : j∈S
  · refine lt_of_le_of_ne ((p j t).trans_eq v.symm) (fun a => ?_)
    have a' : j∈T := mem_filter.mpr ⟨t,a.trans v⟩
    exact g.not_ge (T.le_max' _ a')
  exact l j t

lemma peak_mono (u : Peak (wt ν P z) i) (v : Peak (wt ν P w) j)
    (p : 0 < z) (e : z ≤ w) : i ≤ j := by
  by_contra! h
  have o : 1 ≤ w/z := (le_div_iff₀ p).mpr (by simpa using e)
  have k := pow_le_pow_right₀ o h.le
  rw [div_pow,div_pow,div_le_div_iff₀ (pow_pos p j) (pow_pos p i)] at k
  have d := mul_le_mul_of_nonneg_left k (zero_le : 0 ≤ ν (P.coeff j))
  have m := mul_le_mul_of_nonneg_right (u.all j) (zero_le : 0 ≤ w^i)
  have q := mul_lt_mul_of_pos_right (v.later i h) (pow_pos p i)
  apply q.not_ge
  calc
    _ = ν (P.coeff j)*(w^j*z^i) := by simp only [wt,mul_assoc,mul_comm]
    _ ≤ _ := d
    _ = wt ν P z j * w^i := by simp only [wt,mul_assoc,mul_comm,mul_left_comm]
    _ ≤ _ := m
    _ = _ := by simp only [wt,mul_comm,mul_left_comm]

#print axioms Peak
#print axioms Peak.unique
#print axioms wt
#print axioms peak_exists
#print axioms peak_mono

end
end SigmaDolomite

/-! The adjacent weighted coefficient relation, including both non-cancellation cases. -/

namespace SigmaDolomite
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}

structure Slide (A B : ℕ → Γ) (r f : Γ) : Prop where
  upper : ∀ i, f*B i ≤ max (r*A i) (A (i+1))
  left : ∀ i, A (i+1) < r*A i → f*B i = r*A i
  right : ∀ i, r*A i < A (i+1) → f*B i = A (i+1)

lemma stepped (e : C (b*c)*X*Q+1=C s*(C (q*a)*X-1)*(P+1)) (i : ℕ) :
    b*c * Q.coeff i = s * (q*a*(P+1).coeff i - P.coeff (i+1)) := by
  have t := congrArg (fun T : Polynomial K => T.coeff (i+1)) e
  simp only [mul_assoc,sub_mul,one_mul,coeff_add,coeff_one,Nat.succ_ne_zero,ite_false,
    add_zero,coeff_C_mul,coeff_X_mul,coeff_sub] at t
  simpa only [mul_assoc,coeff_add,coeff_one] using t

lemma slide (e : C (b*c)*X*Q+1=C s*(C (q*a)*X-1)*(P+1))
    (p₀ : ν (P.coeff 0)=1) (p₁ : ν (P.coeff 0+1)=1)
    (c₀ : ν c=1) (s₀ : ν s=1) (h : 0<z) :
    Slide (wt ν P z) (wt ν Q z) (ν q*ν a*z) (ν b*z) := by
  let U (k : ℕ) := q*a*(P+1).coeff k
  let V (k : ℕ) := P.coeff (k+1)
  have l (k : ℕ) : ν (U k) * z^(k+1) = ν q*ν a*z*wt ν P z k := by
    have v : ν ((P+1).coeff k) = ν (P.coeff k) := by
      cases k with
      | zero => simp [coeff_add,p₀,p₁]
      | succ n => simp [coeff_add,coeff_one]
    simp only [U,map_mul,v,pow_succ,wt,mul_assoc,mul_comm,mul_left_comm]
  have r (k : ℕ) : ν (V k) * z^(k+1) = wt ν P z (k+1) := rfl
  have g (k : ℕ) : ν b*z*wt ν Q z k = ν (U k-V k)*z^(k+1) := by
    have t := congrArg ν (stepped e k)
    rw [map_mul,map_mul,c₀,mul_one,map_mul ν s,s₀,one_mul] at t
    rw [← show ν b * ν (Q.coeff k) = ν (U k - V k) from t]
    simp only [wt,pow_succ,mul_assoc,mul_comm,mul_left_comm]
  constructor
  · intro k
    rw [g,← l,← r]
    have d := mul_le_mul_of_nonneg_right (ν.map_sub (U k) (V k)) (pow_pos h (k+1)).le
    rcases le_total (ν (U k)) (ν (V k)) with t|t
    · rw [max_eq_right t] at d
      exact d.trans (le_max_right _ _)
    rw [max_eq_left t] at d
    exact d.trans (le_max_left _ _)
  · intro k d
    rw [← l,← r] at d
    have t := (mul_lt_mul_iff_left₀ (pow_pos h (k+1))).mp d
    have m : ν (U k-V k) = ν (U k) := ν.map_eq_of_sub_lt (by simpa using t)
    rw [g,m,l]
  intro k d
  rw [← l,← r] at d
  have t := (mul_lt_mul_iff_left₀ (pow_pos h (k+1))).mp d
  have m : ν (U k-V k) = ν (-V k) := ν.map_eq_of_sub_lt (by simpa using t)
  rw [g,m,ν.map_neg,r]

#print axioms Slide
#print axioms stepped
#print axioms slide

end
end SigmaDolomite

/-! A step at or above the threshold preserves the maximal index. Below it a positive index drops by one. -/

namespace SigmaDolomite
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}

lemma identify (v : Peak B j) (p : 0<f) (e : f*B i=x)
    (a : ∀ k, f*B k≤x) (l : ∀ k,i<k → f*B k<x) : j=i ∧ f*B j=x := by
  have w : Peak B i := by
    constructor
    · intro k
      exact (mul_le_mul_iff_right₀ p).mp ((a k).trans_eq e.symm)
    intro k h
    exact (mul_lt_mul_iff_right₀ p).mp ((l k h).trans_eq e.symm)
  exact ⟨v.unique w,(congrArg (fun k => f*B k) (v.unique w)).trans e⟩

lemma Slide.high (t : Slide A B r f) (u : Peak A i) (v : Peak B j)
    (p : 0<f) (o : 1≤r) : j=i ∧ f*B j=r*A i := by
  have b : A i ≤ r*A i := le_mul_of_one_le_left' o
  refine identify v p (t.left i ((u.later _ (Nat.lt_succ_self i)).trans_le b)) ?_ ?_
  · intro k
    exact (t.upper k).trans (max_le (mul_le_mul_of_nonneg_left (u.all k) zero_le)
      ((u.all _).trans b))
  intro k h
  exact (t.upper k).trans_lt (max_lt (mul_lt_mul_of_pos_left (u.later _ h)
    (zero_lt_one.trans_le o)) ((u.later _ (Nat.lt_succ_of_lt h)).trans_le b))

lemma Slide.low (t : Slide A B r f) (u : Peak A i) (v : Peak B j)
    (p : 0<f) (o : r<1) (h : 0 < i) (d : 0 < A i) :
    j+1=i ∧ f*B j=A i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  have b (n : ℕ) : r*A n < A (k+1) :=
    (mul_le_mul_of_nonneg_left (u.all n) zero_le).trans_lt (mul_lt_of_lt_one_left d o)
  have g := identify v p (t.right k (b k))
    (fun n => (t.upper n).trans (max_le (b n).le (u.all _)))
    (fun n a => (t.upper n).trans_lt (max_lt (b n) (u.later _ (Nat.succ_lt_succ a))))
  exact ⟨congrArg Nat.succ g.1,g.2⟩

lemma Slide.flat (t : Slide A B r f) (u : Peak A 0) (o : r<1)
    (d : A 0=1) (j : ℕ) : f*B j < 1 := by
  have b := mul_le_mul_of_nonneg_left (u.all j) (zero_le : 0≤r)
  rw [d,mul_one] at b
  exact (t.upper j).trans_lt (max_lt (b.trans_lt o)
    ((u.later _ (Nat.succ_pos j)).trans_eq d))

#print axioms identify
#print axioms Slide.high
#print axioms Slide.low
#print axioms Slide.flat

end
end SigmaDolomite

/-! The last dominant term of a product is the product of the last dominant terms. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

lemma times (h : 0<z) (u : Peak (wt ν P z) i) (v : Peak (wt ν Q z) j)
    (p : 0<wt ν P z i) (q : 0<wt ν Q z j) :
    Peak (wt ν (P*Q) z) (i+j) ∧
    wt ν (P*Q) z (i+j) = wt ν P z i * wt ν Q z j := by
  let T (k : ℕ × ℕ) := P.coeff k.1 * Q.coeff k.2
  have s (a b : ℕ) : ν (T (a,b)) * z^(a+b) = wt ν P z a * wt ν Q z b := by
    simp only [T,map_mul,pow_add,wt,mul_assoc,mul_comm,mul_left_comm]
  have t (a b : ℕ) (c : i<a ∨ j<b) :
      ν (T (a,b)) * z^(a+b) < wt ν P z i * wt ν Q z j := by
    rw [s]
    rcases c with k|k
    · exact (mul_le_mul_of_nonneg_left (v.all b) zero_le).trans_lt
        (mul_lt_mul_of_pos_right (u.later _ k) q)
    exact (mul_le_mul_of_nonneg_right (u.all a) zero_le).trans_lt
      (mul_lt_mul_of_pos_left (v.later _ k) p)
  have d : wt ν (P*Q) z (i+j) = wt ν P z i * wt ν Q z j := by
    rw [wt,coeff_mul,←s]
    congr 1
    apply ν.map_sum_eq_of_lt (f:=T) (j:=(i,j)) (by simp)
    rintro ⟨a,b⟩ k
    simp only [mem_sdiff,mem_singleton,Prod.mk.injEq] at k
    have o : a+b=i+j := by simpa using k.1
    apply (mul_lt_mul_iff_left₀ (pow_pos h (a+b))).mp
    refine (t a b (by omega)).trans_eq ?_
    rw [o,s]
  refine ⟨⟨?_,?_⟩,d⟩
  · intro n
    rw [d,wt,coeff_mul,← le_div_iff₀ (pow_pos h n)]
    apply ν.map_sum_le
    rintro ⟨a,b⟩ k
    have o : a+b=n := by simpa using k
    rw [le_div_iff₀ (pow_pos h n),←o]
    exact (s a b).trans_le (mul_le_mul (u.all a) (v.all b) zero_le p.le)
  intro n l
  rw [d,wt,coeff_mul,← lt_div_iff₀ (pow_pos h n)]
  apply ν.map_sum_lt (div_pos (mul_pos p q) (pow_pos h n)).ne'
  rintro ⟨a,b⟩ k
  have o : a+b=n := by simpa using k
  rw [lt_div_iff₀ (pow_pos h n),←o]
  exact t a b (by omega)

#print axioms times

end
end SigmaJasper

/-! A slide may use a different polynomial with the same leading weighted monomial. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

def Turn (A B : ℕ → Γ) (r f : Γ) :=
  ∃ W, Slide W B r f ∧ ∀ i, Peak A i → Peak W i ∧ W i=A i

lemma Turn.high (t : Turn A B r f) (u : Peak A i) (v : Peak B j)
    (p : 0<f) (o : 1≤r) : j=i ∧ f*B j=r*A i := by
  obtain ⟨W,g,h⟩ := t
  obtain ⟨s,b⟩ := h _ u
  rw [←b]
  exact g.high s v p o

lemma Turn.low (t : Turn A B r f) (u : Peak A i) (v : Peak B j)
    (p : 0<f) (o : r<1) (h : 0 < i) (d : 0 < A i) :
    j+1=i ∧ f*B j=A i := by
  obtain ⟨W,g,a⟩ := t
  obtain ⟨s,b⟩ := a _ u
  rw [←b] at d ⊢
  exact g.low s v p o h d

lemma Turn.flat (t : Turn A B r f) (u : Peak A 0) (o : r<1)
    (d : A 0=1) (j : ℕ) : f*B j < 1 := by
  obtain ⟨W,g,a⟩ := t
  obtain ⟨s,b⟩ := a _ u
  exact g.flat s o (b.trans d) j

#print axioms Turn
#print axioms Turn.high
#print axioms Turn.low
#print axioms Turn.flat

end
end SigmaJasper

/-! The Dolomite minimum and descent argument for transitions that preserve only the peak data. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

structure System (Γ : Type) [LinearOrderedCommGroupWithZero Γ] where
  q : Γ
  u : ℕ → Γ
  F : ℕ → Γ → ℕ → Γ
  idx : ℕ → Γ → ℕ
  d : ℕ
  qp : 0 < q
  qs : q < 1
  up : ∀ i, 0 < u i
  gap : ∀ i j, u i = u j ∨ u i ≤ u j*q^2 ∨ u j ≤ u i*q^2
  one : ∀ i z, F i z 0 = 1
  peak : ∀ i z, Peak (F i z) (idx i z)
  cap : ∀ i z, idx i z ≤ d
  higher : ∀ i z w, 0 < z → z ≤ w → idx i z ≤ idx i w
  scale : ∀ i z r k, F i (r*z) k = r^k * F i z k
  shift : ∀ i z, 0 < z → Turn (F i z) (F (i+1) z) (q*u i*z) (u (i+1)*z)

namespace System
variable (S : System Γ)

def G (i : ℕ) (z : Γ) : Γ := S.F i z (S.idx i z)
def N (i : ℕ) (z : Γ) : Γ := S.u i*z*S.G i z
def rad (i : ℕ) : Γ := (S.q * S.u i)⁻¹

lemma G_one (i : ℕ) (z : Γ) : 1 ≤ S.G i z :=
  (S.one i z).symm.trans_le ((S.peak i z).all 0)

lemma G_pos (i : ℕ) (z : Γ) : 0 < S.G i z := zero_lt_one.trans_le (S.G_one i z)

lemma rp (i : ℕ) : 0 < S.rad i := inv_pos.mpr (mul_pos S.qp (S.up i))

lemma diag (i : ℕ) : S.q*S.u i*S.rad i=1 :=
  mul_inv_cancel₀ (mul_pos S.qp (S.up i)).ne'

lemma rev (h : S.u i ≤ S.u j) : S.rad j ≤ S.rad i :=
  by
    unfold rad
    rw [← one_div, ← one_div, div_le_div_iff₀ (mul_pos S.qp (S.up j)) (mul_pos S.qp (S.up i)),
      one_mul, one_mul]
    exact mul_le_mul_of_nonneg_left h S.qp.le

lemma small (h : S.u i < S.u j) : S.u i*S.rad j < 1 := by
  have hs : S.u i ≤ S.u j*S.q^2 := by
    rcases S.gap i j with k|k|k
    · exact (h.ne k).elim
    · exact k
    have g : S.q^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ S.qp.le S.qs.le 2
    exact (h.not_ge (k.trans (mul_le_of_le_one_right (S.up i).le g))).elim
  calc
    _ ≤ S.u j*S.q^2*S.rad j := mul_le_mul_of_nonneg_right hs (S.rp j).le
    _ = S.q*(S.q*S.u j*S.rad j) := by rw [pow_two]; simp only [mul_assoc,mul_comm,mul_left_comm]
    _ < 1 := by rw [S.diag,mul_one];exact S.qs

lemma ready (h : S.u j ≤ S.u i) : 1 ≤ S.q*S.u i*S.rad j :=
  (S.diag j).symm.trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h S.qp.le) (S.rp j).le)

lemma start (i : ℕ) : 1 ≤ S.N i (S.rad i) := by
  have r : 1 ≤ S.u i*S.rad i := by
    refine (S.diag i).symm.trans_le ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left zero_le S.qs.le
  exact one_le_mul_of_one_le_of_one_le r (S.G_one _ _)

#print axioms System
#print axioms G
#print axioms N
#print axioms rad
#print axioms G_one
#print axioms G_pos
#print axioms rp
#print axioms diag
#print axioms rev
#print axioms small
#print axioms ready
#print axioms start
end System

namespace System
variable (S : System Γ)


def Fits (m : ℕ) : Prop := ∃ i j, 1 ≤ S.N i (S.rad j) ∧ S.idx i (S.rad j) = m

def Good (i j : ℕ) : Prop :=
  1 ≤ S.N i (S.rad j) ∧ ∀ m, S.Fits m → S.idx i (S.rad j) ≤ m

lemma exists_good : ∃ i j, S.Good i j := by
  have a : ∃ m, S.Fits m := ⟨_,0,0,S.start 0,rfl⟩
  obtain ⟨i,j,e,h⟩ := Nat.find_spec a
  exact ⟨i,j,e,fun m p => h.trans_le (Nat.find_min' a p)⟩

lemma below (l : S.u i < S.u j) : S.q*S.u i*S.rad j < 1 := by
  rw [mul_assoc]
  exact (mul_le_of_le_one_left zero_le S.qs.le).trans_lt (S.small l)

lemma at_least (g : S.Good i j) : S.u j ≤ S.u i := by
  by_contra! l
  have e : 0 < S.idx i (S.rad j) := by
    by_contra! h
    have b : S.G i (S.rad j) = 1 := by
      rw [G,Nat.eq_zero_of_le_zero h,S.one]
    have c := g.1
    rw [N,b,mul_one] at c
    exact (S.small l).not_ge c
  obtain ⟨u,v⟩ := (S.shift i _ (S.rp j)).low (S.peak i _) (S.peak _ _)
    (mul_pos (S.up _) (S.rp j)) (S.below l) e (S.G_pos _ _)
  have t : 1 ≤ S.N (i+1) (S.rad j) := (S.G_one i _).trans_eq v.symm
  have k := g.2 _ ⟨i+1,j,t,rfl⟩
  exact (Nat.not_succ_le_self _) (u.trans_le k)

lemma diagonal (g : S.Good i j) : S.Good i i := by
  have k := S.higher i _ _ (S.rp i) (S.rev (S.at_least g))
  exact ⟨S.start i,fun m p => k.trans (g.2 m p)⟩

lemma advance (g : S.Good i j) : S.Good (i+1) j := by
  have r := S.ready (S.at_least g)
  obtain ⟨u,v⟩ := (S.shift i _ (S.rp j)).high (S.peak i _) (S.peak _ _)
    (mul_pos (S.up _) (S.rp j)) r
  exact ⟨(one_le_mul_of_one_le_of_one_le r (S.G_one i _)).trans_eq v.symm,
    fun m p => u.trans_le (g.2 m p)⟩

#print axioms Fits
#print axioms Good
#print axioms exists_good
#print axioms below
#print axioms at_least
#print axioms diagonal
#print axioms advance

end System

namespace System
variable (S : System Γ)


lemma next_eq (g : S.Good i i) : S.u (i+1) = S.u i := by
  have d := S.advance g
  have e := S.at_least d
  refine le_antisymm (le_of_not_gt fun l => ?_) e
  have p := S.rp (i+1)
  have t := S.shift i _ p
  have r := S.below l
  have b : 0 < S.idx i (S.rad (i+1)) := by
    by_contra! h
    have k := S.peak i (S.rad (i+1))
    rw [Nat.eq_zero_of_le_zero h] at k
    exact (t.flat k r (S.one _ _) (S.idx (i+1) (S.rad (i+1)))).not_ge (S.start _)
  obtain ⟨u,_⟩ := t.low (S.peak i _) (S.peak _ _)
    (mul_pos (S.up _) p) r b (S.G_pos _ _)
  have k := (u.trans_le (S.higher i _ _ p (S.rev e))).trans
    (g.2 _ ⟨i+1,i+1,S.start _,rfl⟩)
  exact (Nat.not_succ_le_self _) k

lemma constant_tail : ∃ i, ∀ n, i ≤ n → S.u n = S.u i := by
  obtain ⟨i,j,g⟩ := S.exists_good
  have a (n : ℕ) (h : i ≤ n) : S.Good n n ∧ S.u n = S.u i := by
    induction n, h using Nat.le_induction with
    | base => exact ⟨S.diagonal g,rfl⟩
    | succ n _ ih =>
        exact ⟨S.diagonal (S.advance ih.1),(S.next_eq ih.1).trans ih.2⟩
  exact ⟨i,fun n h => (a n h).2⟩

#print axioms next_eq
#print axioms constant_tail

end System

namespace System
variable (S : System Γ)


variable (h : ∀ n, i ≤ n → S.u n = S.u i)
include h

lemma unit : S.G i (S.u i)⁻¹ = 1 := by
  let z := (S.u i)⁻¹
  have p : 0 < z := inv_pos.mpr (S.up i)
  have t (n : ℕ) (e : i ≤ n) : S.u n*z=1 := by
    rw [h n e];exact mul_inv_cancel₀ (S.up i).ne'
  refine le_antisymm (le_of_not_gt fun l => ?_) (S.G_one _ _)
  let Bad (k : ℕ) := ∃ n, i ≤ n ∧ 1 < S.G n z ∧ S.idx n z = k
  have a : ∃ k, Bad k := ⟨_,i,le_rfl,l,rfl⟩
  obtain ⟨n,e,g,b⟩ := Nat.find_spec a
  have v : 0 < S.idx n z := by
    by_contra! r
    rw [G,Nat.eq_zero_of_le_zero r,S.one] at g
    exact lt_irrefl _ g
  have r := S.shift n z p
  rw [mul_assoc,t n e,mul_one,t _ (Nat.le_succ_of_le e)] at r
  obtain ⟨u,w⟩ := r.low (S.peak n z) (S.peak _ _) zero_lt_one S.qs v (S.G_pos _ _)
  rw [one_mul] at w
  have d : Bad (S.idx (n+1) z) := ⟨n+1,Nat.le_succ_of_le e,g.trans_eq w.symm,rfl⟩
  exact (Nat.not_succ_le_self _) (((u.trans b).le).trans (Nat.find_min' a d))

lemma grow (n : ℕ) (e : i ≤ n) :
    S.q⁻¹ * S.G (n+1) (S.rad i) = S.G n (S.rad i) := by
  have g := S.shift n _ (S.rp i)
  have b : S.u (n+1)*S.rad i = S.q⁻¹ := by
    rw [h (n+1) (Nat.le_succ_of_le e),rad,mul_inv_rev,← mul_assoc,
      mul_inv_cancel₀ (S.up i).ne',one_mul]
  rw [b,h n e,S.diag] at g
  have v := (g.high (S.peak _ _) (S.peak _ _)
    (inv_pos.mpr S.qp) le_rfl).2
  rw [one_mul] at v
  exact v

lemma powers (n d : ℕ) (e : i ≤ n) : S.q⁻¹ ^ d ≤ S.G n (S.rad i) := by
  induction d generalizing n with
  | zero => rw [pow_zero];exact S.G_one _ _
  | succ d ih =>
    rw [pow_succ',← S.grow h n e]
    exact mul_le_mul_of_nonneg_left (ih _ (Nat.le_succ_of_le e)) zero_le

lemma clash : False := by
  have c := S.unit h
  have r : S.rad i = S.q⁻¹ * (S.u i)⁻¹ := by rw [rad,mul_inv]
  let k := S.idx i (S.rad i)
  have b : S.F i (S.u i)⁻¹ k ≤ 1 := ((S.peak i _).all k).trans_eq c
  have a : 1 < S.q⁻¹ := (one_lt_inv₀ S.qp).mpr S.qs
  have g : S.G i (S.rad i) ≤ S.q⁻¹ ^ S.d := by
    change S.F i (S.rad i) k ≤ _
    rw [r,S.scale]
    exact (mul_le_of_le_one_right zero_le b).trans (pow_le_pow_right₀ a.le (S.cap _ _))
  exact (pow_lt_pow_right₀ a (Nat.lt_succ_self S.d)).not_ge
    ((S.powers h i _ le_rfl).trans g)

omit h in
include S in
lemma absurd : False := by
  obtain ⟨_,p⟩ := S.constant_tail
  exact S.clash p

#print axioms unit
#print axioms grow
#print axioms powers
#print axioms clash
#print axioms absurd

end System

end
end SigmaJasper

/-! Powers and geometric sums at radius z. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

lemma power (h : 0<z) (u : Peak (wt ν P z) i) (p : 0<wt ν P z i) (n : ℕ) :
    Peak (wt ν (P^n) z) (n*i) ∧ wt ν (P^n) z (n*i)=(wt ν P z i)^n := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul,pow_zero]
    have w : wt ν 1 z 0 = 1 := by simp [wt]
    refine ⟨⟨?_,?_⟩,w⟩
    · intro j
      obtain _|j := j
      · exact le_rfl
      simp [wt,coeff_one]
    intro j g
    simp [wt,coeff_one,g.ne']
  | succ n ih =>
    have v := times h ih.1 u ((pow_pos p n).trans_eq ih.2.symm) p
    rw [pow_succ,Nat.succ_mul,pow_succ,←ih.2]
    exact v

def G (P : K[X]) (d : ℕ) := ∑ j ∈ range (d+1),P^j

lemma zero (P : K[X]) (d : ℕ) : (G P d).coeff 0 = ∑ j ∈ range (d+1),(P.coeff 0)^j := by
  change constantCoeff (G P d)=∑ j ∈ range (d+1),(constantCoeff P)^j
  simp only [G,map_sum,map_pow]

lemma norm_zero (h : ν (P.coeff 0)=1) (d : ℕ) : ν ((P^d).coeff 0)=1 := by
  change ν (constantCoeff (P^d))=1
  rw [map_pow,map_pow,show ν (constantCoeff P)=1 from h,one_pow]

lemma coef (P : K[X]) (d j : ℕ) :
    (G P d).coeff j=∑ k ∈ range (d+1),(P^k).coeff j := by
  simp only [G,finsetSum_coeff]

#print axioms power
#print axioms G
#print axioms zero
#print axioms norm_zero
#print axioms coef

end
end SigmaJasper

/-! The final geometric term gives the common last dominant monomial, even for unit norm. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

lemma top (h : 0<z) (u : Peak (wt ν P z) i) (p : 1≤wt ν P z i)
    (p₀ : ν (P.coeff 0)=1) (q : ν ((G P d).coeff 0)=1) :
    Peak (wt ν (G P d) z) (d*i) ∧ wt ν (G P d) z (d*i)=(wt ν P z i)^d := by
  let T := wt ν P z i
  have y : 0<T := zero_lt_one.trans_le p
  have k := power h u y
  have b (a : ℕ) (j : ℕ) (e : a≤d) : wt ν (P^a) z j≤T^d :=
    ((k a).1.all j).trans ((k a).2.trans_le (pow_le_pow_right₀ p e))
  have l (a : ℕ) (j : ℕ) (e : a≤d) (r : a*i<j) : wt ν (P^a) z j<T^d :=
    ((k a).1.later j r).trans_le ((k a).2.trans_le (pow_le_pow_right₀ p e))
  have v : wt ν (G P d) z (d*i)=T^d := by
    by_cases e : i=0
    · have m : T=1 := by
        simp [T,e,wt,p₀]
      simp [e,wt,q,m]
    rw [←(k d).2,wt,wt,coef]
    congr 1
    apply ν.map_sum_eq_of_lt (j:=d) (mem_range.mpr (Nat.lt_succ_self d))
    intro a f
    have t : a<d := by
      simp only [mem_sdiff,mem_range,mem_singleton] at f
      omega
    apply (mul_lt_mul_iff_left₀ (pow_pos h (d*i))).mp
    exact (l a _ t.le (Nat.mul_lt_mul_of_pos_right t (Nat.pos_of_ne_zero e))).trans_eq (k d).2.symm
  refine ⟨⟨?_,?_⟩,v⟩
  · intro j
    rw [v,wt,coef,←le_div_iff₀ (pow_pos h j)]
    exact ν.map_sum_le (fun a e => (le_div_iff₀ (pow_pos h j)).mpr
      (b a j (Nat.le_of_lt_succ (mem_range.mp e))))
  intro j t
  rw [v,wt,coef,←lt_div_iff₀ (pow_pos h j)]
  apply ν.map_sum_lt (div_pos (pow_pos y d) (pow_pos h j)).ne'
  intro a e
  have f := Nat.le_of_lt_succ (mem_range.mp e)
  exact (lt_div_iff₀ (pow_pos h j)).mpr (l a _ f ((Nat.mul_le_mul_right i f).trans_lt t))

#print axioms top

end
end SigmaJasper

/-! The coefficient relation accepts the full geometric polynomial on the right. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

lemma coeff_step (e : C (b*c)*X*Q+1=C s*(C (q*a)*X-1)*P) (i : ℕ) :
    b*c * Q.coeff i = s * (q*a*P.coeff i - P.coeff (i+1)) := by
  have t := congrArg (fun T : Polynomial K => T.coeff (i+1)) e
  simpa only [mul_assoc,sub_mul,one_mul,coeff_add,coeff_one,Nat.succ_ne_zero,ite_false,
    add_zero,coeff_C_mul,coeff_X_mul,coeff_sub] using t

lemma slide (e : C (b*c)*X*Q+1=C s*(C (q*a)*X-1)*P)
    (c₀ : ν c=1) (s₀ : ν s=1) (h : 0<z) :
    Slide (wt ν P z) (wt ν Q z) (ν q*ν a*z) (ν b*z) := by
  let U (k : ℕ) := q*a*P.coeff k
  let V (k : ℕ) := P.coeff (k+1)
  have l (k : ℕ) : ν (U k) * z^(k+1) = ν q*ν a*z*wt ν P z k := by
    simp only [U,map_mul,pow_succ,wt,mul_assoc,mul_comm,mul_left_comm]
  have r (k : ℕ) : ν (V k) * z^(k+1) = wt ν P z (k+1) := rfl
  have g (k : ℕ) : ν b*z*wt ν Q z k = ν (U k-V k)*z^(k+1) := by
    have t := congrArg ν (coeff_step e k)
    rw [map_mul,map_mul,c₀,mul_one,map_mul ν s,s₀,one_mul] at t
    rw [← show ν b * ν (Q.coeff k) = ν (U k - V k) from t]
    simp only [wt,pow_succ,mul_assoc,mul_comm,mul_left_comm]
  constructor
  · intro k
    rw [g,← l,← r]
    have d := mul_le_mul_of_nonneg_right (ν.map_sub (U k) (V k)) (pow_pos h (k+1)).le
    rcases le_total (ν (U k)) (ν (V k)) with t|t
    · rw [max_eq_right t] at d
      exact d.trans (le_max_right _ _)
    rw [max_eq_left t] at d
    exact d.trans (le_max_left _ _)
  · intro k d
    rw [← l,← r] at d
    have t := (mul_lt_mul_iff_left₀ (pow_pos h (k+1))).mp d
    have m : ν (U k-V k) = ν (U k) := ν.map_eq_of_sub_lt (by simpa using t)
    rw [g,m,l]
  intro k d
  rw [← l,← r] at d
  have t := (mul_lt_mul_iff_left₀ (pow_pos h (k+1))).mp d
  have m : ν (U k-V k) = ν (-V k) := ν.map_eq_of_sub_lt (by simpa using t)
  rw [g,m,ν.map_neg,r]

#print axioms coeff_step
#print axioms slide

end
end SigmaJasper

/-! Bounded degree is impossible for recurrence with arbitrary geometric powers. -/

namespace SigmaJasper
noncomputable section
open Polynomial Finset
open scoped Classical
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable {ν : Valuation K Γ} {P Q : Polynomial K} {a b c q s : K}
variable {z w r x y f g : Γ} {A B : ℕ → Γ} {i j m n d : ℕ}
open SigmaDolomite (Peak Slide wt peak_exists peak_mono)

lemma change_step (e : C (b*c)*X*Q+1=C s*(C (q*a)*X-1)*G P d)
    (p₀ : ν (P.coeff 0)=1) (p₁ : ν (∑ j ∈ range (d+1),(P.coeff 0)^j)=1)
    (c₀ : ν c=1) (s₀ : ν s=1) (h : 0<z) :
    Turn (wt ν (P^d) z) (wt ν Q z) (ν q*ν a*z) (ν b*z) := by
  refine ⟨_,slide e c₀ s₀ h,?_⟩
  intro k b
  obtain ⟨i,_,u⟩ := peak_exists ν P z p₀
  have p : 1≤wt ν P z i := (show (1:Γ)=wt ν P z 0 by simp [wt,p₀]).trans_le (u.all _)
  have j := power h u (zero_lt_one.trans_le p) d
  have t := top (d:=d) h u p p₀ (by rw [zero,p₁])
  rw [b.unique j.1]
  exact ⟨t.1,t.2.trans j.2.symm⟩

theorem impossible {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation K Γ) (q : K) (a c s : ℕ → K) (P : ℕ → Polynomial K) (E : ℕ → ℕ) (d : ℕ)
    (q₀ : 0 < ν q) (q₁ : ν q < 1) (a₀ : ∀ i, 0 < ν (a i))
    (gap : ∀ i j, ν (a i) = ν (a j) ∨ ν (a i) ≤ ν (a j)*ν q^2 ∨ ν (a j) ≤ ν (a i)*ν q^2)
    (c₀ : ∀ i, ν (c i)=1) (s₀ : ∀ i, ν (s i)=1)
    (_e₀ : ∀ i, 0<E i)
    (p₀ : ∀ i, ν ((P i).coeff 0)=1)
    (p₁ : ∀ i, ν (∑ j ∈ range (E i+1),((P i).coeff 0)^j)=1)
    (deg : ∀ i, (P i).natDegree*E i ≤ d)
    (eq : ∀ i, C (a (i+1)*c (i+1))*X*P (i+1)^E (i+1)+1 =
      C (s i)*(C (q*a i)*X-1)*(∑ j ∈ range (E i+1),P i^j)) :
    False := by
  choose m cm pm using fun i z => peak_exists ν (P i^E i) z (norm_zero (p₀ i) _)
  exact (System.absurd {
    q := ν q
    u := fun i => ν (a i)
    F := fun i => wt ν (P i^E i)
    idx := m
    d := d
    qp := q₀
    qs := q₁
    up := a₀
    gap := gap
    one := fun i z => by simp [wt,norm_zero (p₀ i)]
    peak := pm
    cap := fun i z => (cm i z).trans (natDegree_pow_le.trans ((Nat.mul_comm _ _).trans_le (deg i)))
    higher := fun i z w h l => peak_mono (pm i z) (pm i w) h l
    scale := fun i z r k => by simp only [wt,mul_pow,mul_assoc,mul_comm,mul_left_comm]
    shift := fun i _ h => change_step (eq i) (p₀ i) (p₁ i) (c₀ (i+1)) (s₀ i) h
  })

#print axioms change_step
#print axioms impossible

end
end SigmaJasper
