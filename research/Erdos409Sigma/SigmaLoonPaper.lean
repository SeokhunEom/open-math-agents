import Mathlib

/-! The leading coefficient obstruction for a general cycle of rough divisors. -/

/-! A positive affine slope on rough integers is larger than the sampling length. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

def Rough (p n : ℕ) := ∀ q : ℕ,1< q → q∣n → p< q

structure Wide (p : ℕ) (q : ℚ[X]) : Prop where
  positive : 0< q.eval 0
  values : ∀ i≤ p,∃ v : ℕ,Rough (p+1) v ∧ q.eval (i:ℚ)=v

lemma affine (h : q.natDegree=1) (z : ℚ) : q.eval z=q.eval 0+q.leadingCoeff*z := by
  have r (y : ℚ) : q.eval y=q.coeff 1*y+q.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.le]
    simp
  rw [r,r,leadingCoeff,h]
  ring

lemma divides (a k : ℕ) : k+1∣a+k*(a%(k+1)) := by
  refine ⟨a/(k+1)+a%(k+1),?_⟩
  calc
    _ = a%(k+1)+(k+1)*(a/(k+1))+k*(a%(k+1)) := by rw [Nat.mod_add_div]
    _ = _ := by ring

lemma Wide.slope (v : Wide p q) (w : q.natDegree=1) (t : 0< p) :
    (p:ℚ)*(1/q.leadingCoeff) ≤ 1 := by
  rcases le_or_gt q.leadingCoeff 0 with b|b
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) p)
      (div_nonpos_of_nonneg_of_nonpos zero_le_one b)).trans zero_le_one
  rw [←mul_div_assoc,mul_one,div_le_iff₀ b,one_mul]
  by_contra! u
  obtain ⟨a,_,e⟩ := v.values 0 (Nat.zero_le _)
  obtain ⟨n,_,j⟩ := v.values 1 t
  rw [Nat.cast_zero] at e
  rw [Nat.cast_one,affine w,e,mul_one] at j
  have g : a< n := by exact_mod_cast (show (a:ℚ)< n by linarith)
  let k := n-a
  have y : (k:ℚ)=q.leadingCoeff := by dsimp [k];rw [Nat.cast_sub g.le];linarith
  have c : k≤ p := by exact_mod_cast (y.trans_le u.le)
  have o : 0< k := Nat.sub_pos_of_lt g
  obtain ⟨z,h,l⟩ := v.values (a%(k+1)) ((Nat.le_of_lt_succ (Nat.mod_lt a (Nat.succ_pos k))).trans c)
  rw [affine w,e,←y] at l
  have i : a+k*(a%(k+1))=z := by exact_mod_cast l
  have s := h (k+1) (by omega) (i ▸ divides a k)
  omega

#print axioms affine
#print axioms divides
#print axioms Wide.slope
end
end SigmaLoon

/-! A complementary divisor controls the leading two coefficients of its partner. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

structure Part (p : ℕ) (f a : ℚ[X]) : Prop where
  split : ∃ q,Wide p q ∧ f=a*q

lemma Part.bounds (v : Part p f a) (w : f.natDegree=d+1) (t : 0< p) :
    a.natDegree≤ d+1 ∧ 0≤ a.coeff (d+1)/f.leadingCoeff ∧
      (a.coeff (d+1)/f.leadingCoeff=0 → (p:ℚ)*(a.coeff d/f.leadingCoeff)≤1) := by
  obtain ⟨q,h,rfl⟩ := v.split
  have z := ne_zero_of_natDegree_gt (show 0<(a*q).natDegree by omega)
  obtain ⟨u,r⟩ := mul_ne_zero_iff.mp z
  have b := leadingCoeff_ne_zero.mpr u
  rw [natDegree_mul u r] at w
  rw [leadingCoeff_mul]
  refine ⟨by omega,?_⟩
  by_cases g : q.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp g
    have c := h.positive
    rw [eval_C] at c
    have e : a.natDegree=d+1 := by omega
    rw [←e,coeff_natDegree,leadingCoeff_C,show a.leadingCoeff/(a.leadingCoeff*x)=1/x by
      field_simp]
    exact ⟨by positivity,fun t => False.elim ((ne_of_gt (by positivity : (0:ℚ)<1/x)) t)⟩
  rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree< d+1),zero_div]
  refine ⟨le_rfl,fun _ => ?_⟩
  by_cases y : q.natDegree=1
  · have e : a.natDegree=d := by omega
    rw [←e,coeff_natDegree,show a.leadingCoeff/(a.leadingCoeff*q.leadingCoeff)=1/q.leadingCoeff by
      have := leadingCoeff_ne_zero.mpr r
      field_simp]
    exact h.slope y t
  rw [coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree< d)]
  simp

#print axioms Part.bounds
end
end SigmaLoon

/-! The bounds add across all proper divisor polynomials. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

def Step (p b : ℕ) (f g : ℚ[X]) :=
  ∃ s : Finset ℚ[X],s.card≤ b ∧ g=f+∑ a ∈ s,a ∧ ∀ a∈s,Part p f a

lemma Step.total (v : Step p b f g) (w : f.natDegree=d+1) (t : 0< p) :
    g.natDegree≤ d+1 ∧ 1≤ g.coeff (d+1)/f.leadingCoeff ∧
    (g.coeff (d+1)/f.leadingCoeff=1 →
      (p:ℚ)*((g.coeff d-f.coeff d)/f.leadingCoeff)≤ b) := by
  obtain ⟨s,h,rfl,e⟩ := v
  have r (a : ℚ[X]) (m : a∈s) := (e a m).bounds w t
  have z := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0< f.natDegree by omega))
  have y := fun a m => (r a m).2.1
  refine ⟨(natDegree_add_le _ _).trans (max_le w.le (natDegree_sum_le_of_forall_le _ _ fun a m => (r a m).1)),?_⟩
  rw [coeff_add,finsetSum_coeff,add_div,show f.coeff (d+1)=f.leadingCoeff by
    rw [←w,coeff_natDegree],div_self z,Finset.sum_div]
  refine ⟨le_add_of_nonneg_right (sum_nonneg y),fun j => ?_⟩
  have k := (sum_eq_zero_iff_of_nonneg y).mp (add_eq_left.mp j)
  rw [coeff_add,add_sub_cancel_left,finsetSum_coeff,Finset.sum_div,mul_sum]
  calc
    _ ≤ ∑ _a ∈ s,(1:ℚ) := sum_le_sum fun a m => (r a m).2.2 (k a m)
    _ = (s.card:ℚ) := by simp
    _ ≤ _ := by exact_mod_cast h

#print axioms Step.total
end
end SigmaLoon

/-! Every step preserves degree and increases absolute leading coefficient weakly. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

lemma Step.gain (v : Step p b f g) (w : f.natDegree=d+1) (t : 0< p) :
    g.natDegree=d+1 ∧ |f.leadingCoeff|≤|g.leadingCoeff| ∧
    (|f.leadingCoeff|=|g.leadingCoeff| → g.leadingCoeff=f.leadingCoeff ∧
      (p:ℚ)*((g.coeff d-f.coeff d)/f.leadingCoeff)≤ b) := by
  obtain ⟨a,c,e⟩ := v.total w t
  have z := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 0< f.natDegree by omega))
  have k : g.coeff (d+1)≠0 := by
    intro k
    norm_num [k] at c
  have u := natDegree_eq_of_le_of_coeff_ne_zero a k
  have j : g.coeff (d+1)=g.leadingCoeff := by rw [←u,coeff_natDegree]
  rw [j] at c e
  have s : g.leadingCoeff/f.leadingCoeff=|g.leadingCoeff|/|f.leadingCoeff| := by
    rw [←abs_div,abs_of_pos (lt_of_lt_of_le zero_lt_one c)]
  refine ⟨u,?_,?_⟩
  · rwa [s,le_div_iff₀ (abs_pos.mpr z),one_mul] at c
  intro i
  have r : g.leadingCoeff/f.leadingCoeff=1 := by rw [s,i.symm,div_self (abs_ne_zero.mpr z)]
  exact ⟨(div_eq_one_iff_eq z).mp r,e r⟩

#print axioms Step.gain
end
end SigmaLoon

/-! A translated return forces equality of all the leading coefficients. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

structure Cycle (p b n : ℕ) (F : ℕ → ℚ[X]) : Prop where
  pos : 0< p
  active : 0<(F 0).natDegree
  rule : ∀ i< n,Step p b (F i) (F (i+1))
  back : F n=taylor 1 (F 0)

lemma Cycle.degree (s : Cycle p b n F) (w : (F 0).natDegree=d+1) (t : i≤ n) :
    (F i).natDegree=d+1 := by
  induction i with
  | zero => exact w
  | succ i ih => exact ((s.rule i t).gain (ih (by omega)) s.pos).1

lemma Cycle.change (s : Cycle p b n F) (w : (F 0).natDegree=d+1) (t : i< n) :
    (F (i+1)).leadingCoeff=(F i).leadingCoeff ∧
    (p:ℚ)*(((F (i+1)).coeff d-(F i).coeff d)/(F i).leadingCoeff)≤ b := by
  have g (i : ℕ) (t : i< n) := (s.rule i t).gain (s.degree w t.le) s.pos
  have h (i j : ℕ) (u : i≤ j) (z : j≤ n) : |(F i).leadingCoeff|≤|(F j).leadingCoeff| := by
    induction j,u using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (g j z).2.1
  have e : |(F n).leadingCoeff|=|(F 0).leadingCoeff| := by rw [s.back,leadingCoeff_taylor]
  apply (g i t).2.2
  exact le_antisymm (g i t).2.1 (((h _ n t le_rfl).trans_eq e).trans (h 0 i (by omega) t.le))

lemma Cycle.common (s : Cycle p b n F) (w : (F 0).natDegree=d+1) (t : i≤ n) :
    (F i).leadingCoeff=(F 0).leadingCoeff := by
  induction i with
  | zero => rfl
  | succ i ih => exact (s.change w t).1.trans (ih (by omega))

#print axioms Cycle.degree
#print axioms Cycle.change
#print axioms Cycle.common
end
end SigmaLoon

/-! Each rough divisor step moves the next coefficient by at most the row count divided by the cutoff. -/

namespace SigmaLoon
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}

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

theorem Cycle.threshold (s : Cycle p b n F) : p*(F 0).natDegree≤ n*b := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero s.active.ne'
  let c := (F 0).leadingCoeff
  have z : c≠0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt s.active)
  let a i := (F i).coeff d
  have y : (p:ℚ)*((F 0).natDegree:ℚ)≤(n:ℚ)*b := by
    calc
      _ = (p:ℚ)*((a n-a 0)/c) := by
        dsimp [a,c]
        rw [s.back,translated e,e,mul_div_cancel_right₀ _ z]
      _ = ∑ i ∈ range n,(p:ℚ)*((a (i+1)-a i)/c) := by
        rw [←sum_range_sub a n,Finset.sum_div,mul_sum]
      _ ≤ ∑ _i ∈ range n,(b:ℚ) := by
        refine sum_le_sum fun i h => ?_
        have g := mem_range.mp h
        have r := (s.change e g).2
        rw [s.common e g.le] at r
        exact r
      _ = _ := by simp
  exact_mod_cast y

theorem impossible (s : Cycle p b n F) (t : n*b< p) : False := by
  exact t.not_ge ((Nat.le_mul_of_pos_right p s.active).trans s.threshold)

#print axioms translated
#print axioms Cycle.threshold
#print axioms impossible
end
end SigmaLoon
