import Mathlib

/-! A finite obstruction for a polynomially parameterized aliquot-type recurrence with rough divisors. -/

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


/-! Polynomial divisors detected from finite samples and a sharp bound for periods. -/

/-! A bounded list of polynomial alternatives can be resolved by sufficiently many samples. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}

lemma identify (v : f.natDegree≤ m) (w : g.natDegree≤ m)
    (h : ∀ i≤ m,f.eval (i:ℚ)=g.eval (i:ℚ)) : f=g := by
  exact eq_of_natDegree_lt_card_of_eval_eq f g
    (f:=fun i : Fin (m+1) => (i.val:ℚ))
    (fun _ _ e => Fin.ext (Nat.cast_injective e)) (fun i => h _ (Nat.le_of_lt_succ i.isLt))
    (by rw [Fintype.card_fin];omega)

lemma choose {α : Type} {S : Finset α} {r : α → ℚ[X]} (y : S.card*d≤ m)
    (v : f.natDegree≤ d) (a : ∀ j∈S,(r j).natDegree≤ d)
    (h : ∀ i≤ m,∃ j∈S,f.eval (i:ℚ)=(r j).eval (i:ℚ)) : ∃ j∈S,f=r j := by
  let P := fun j => f-r j
  have w : (∏ j ∈ S,P j).natDegree≤ m := by
    apply (natDegree_prod_le S P).trans
    calc
      _ ≤ ∑ _j ∈ S,d := sum_le_sum fun j u =>
        (natDegree_sub_le f (r j)).trans (max_le v (a j u))
      _ = S.card*d := by simp
      _ ≤ m := y
  have z : ∏ j ∈ S,P j=0 := by
    apply identify w (by simp)
    intro i k
    obtain ⟨j,t,e⟩ := h i k
    rw [eval_prod,eval_zero]
    exact prod_eq_zero t (by simp only [P,eval_sub,e,sub_self])
  simpa only [P,Finset.prod_eq_zero_iff,sub_eq_zero] using z

#print axioms identify
#print axioms choose
end
end SigmaKite

/-! A chart of divisors with no prescribed matching between different samples. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}

structure ListAt (p t n : ℕ) (s : Finset ℚ[X]) : Prop where
  gt : 1< n
  rough : Rough (p+1) n
  valid : ∀ a∈s,∃ y : ℕ,y∣n ∧ a.eval (t:ℚ)=y
  full : ∀ y : ℕ,y∣n → ∃ a∈s,a.eval (t:ℚ)=y

structure Sheet (p b d m : ℕ) (f g : ℚ[X]) (s : Finset ℚ[X]) : Prop where
  samples : p≤ m
  room : b*(2*d)≤ m
  high : d≤ m
  first : f.natDegree≤ d
  last : g.natDegree≤ d
  size : s.card≤ b
  degrees : ∀ a∈s,a.natDegree≤ d
  points : ∀ t≤ m,∃ n,ListAt p t n s ∧ f.eval (t:ℚ)=n ∧
    g.eval (t:ℚ)+1=∑ a ∈ s,a.eval (t:ℚ)

lemma Sheet.wide (h : Sheet p b d m f g s) (v : q∈s) : Wide p q := by
  constructor
  · obtain ⟨n,l,_⟩ := h.points 0 (Nat.zero_le _)
    obtain ⟨y,k,z⟩ := l.valid _ v
    rw [Nat.cast_zero] at z
    rw [z]
    exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (zero_lt_one.trans l.gt).ne' k)
  intro i t
  obtain ⟨n,l,_⟩ := h.points i (t.trans h.samples)
  obtain ⟨y,k,z⟩ := l.valid _ v
  exact ⟨y,fun x p w => l.rough x p (w.trans k),z⟩

lemma Sheet.room' (h : Sheet p b d m f g s) : s.card*(2*d)≤ m :=
  (Nat.mul_le_mul_right _ h.size).trans h.room

lemma Sheet.member (h : Sheet p b d m f g s) (e : q.natDegree≤ d)
    (w : ∀ i≤ m,∃ a∈s,q.eval (i:ℚ)=a.eval (i:ℚ)) : q∈s := by
  obtain ⟨a,t,rfl⟩ := choose (r:=id) h.room' (e.trans (by omega))
    (fun a t => (h.degrees a t).trans (by omega)) w
  exact t

#print axioms Sheet.wide
#print axioms Sheet.room'
#print axioms Sheet.member
end
end SigmaKite

/-! Complementary divisors exist as polynomial identities, even when the pairing varies. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}

lemma Sheet.factor (h : Sheet p b d m f g s) (v : a∈s) : Part p f a := by
  let r := fun z => a*z
  have y : ∀ q∈s,(r q).natDegree≤2*d := by
    intro q t
    rw [two_mul]
    exact natDegree_mul_le.trans (Nat.add_le_add (h.degrees _ v) (h.degrees _ t))
  have l : ∀ i≤ m,∃ q∈s,f.eval (i:ℚ)=(r q).eval (i:ℚ) := by
    intro i t
    obtain ⟨n,u,e,_⟩ := h.points i t
    obtain ⟨w,⟨z,j⟩,b⟩ := u.valid a v
    obtain ⟨q,k,g⟩ := u.full z (by rw [j];exact dvd_mul_left _ _)
    refine ⟨q,k,?_⟩
    rw [e,j,Nat.cast_mul,show r q=a*q from rfl,eval_mul,b,g]
  obtain ⟨q,k,e⟩ := choose h.room' (h.first.trans (by omega)) y l
  exact ⟨q,h.wide k,e⟩

lemma Sheet.ends (h : Sheet p b d m f g s) : (1:ℚ[X])∈s ∧ f∈s ∧ f≠1 := by
  refine ⟨h.member (by simp) ?_,h.member h.first ?_,?_⟩
  · intro i t
    obtain ⟨n,u,_⟩ := h.points i t
    obtain ⟨q,v,e⟩ := u.full 1 (one_dvd _)
    exact ⟨q,v,by simp [e]⟩
  · intro i t
    obtain ⟨n,u,y,_⟩ := h.points i t
    obtain ⟨q,v,e⟩ := u.full n dvd_rfl
    exact ⟨q,v,y.trans e.symm⟩
  intro e
  obtain ⟨n,t,k,_⟩ := h.points 0 (Nat.zero_le _)
  rw [e,eval_one] at k
  exact t.gt.ne (by exact_mod_cast k)

#print axioms Sheet.factor
#print axioms Sheet.ends
end
end SigmaKite

/-! Remove the unit and the state from the divisor sum to obtain the abstract step. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}

lemma Sheet.sum (h : Sheet p b d m f g s) : g+1=∑ a ∈ s,a := by
  apply identify (m:=m) ((natDegree_add_le _ _).trans
    (max_le (h.last.trans h.high) (by simp)))
  · exact natDegree_sum_le_of_forall_le _ _ fun i t => (h.degrees _ t).trans h.high
  intro i t
  obtain ⟨n,_,_,v⟩ := h.points i t
  rwa [eval_add,eval_one,eval_finsetSum]

theorem Sheet.step (h : Sheet p b d m f g s) : Step p b f g := by
  obtain ⟨v,w,e⟩ := h.ends
  have k : f∈s.erase 1 := mem_erase.mpr ⟨e,w⟩
  refine ⟨(s.erase 1).erase f,(card_le_card (erase_subset _ _)).trans
    ((card_le_card (erase_subset _ _)).trans h.size),?_,?_⟩
  · refine add_right_cancel (b:=(1:ℚ[X])) ?_
    rw [h.sum,←add_sum_erase s (fun a => a) v,←add_sum_erase (s.erase 1) (fun a => a) k]
    exact add_comm _ _
  exact fun a t => h.factor (mem_of_mem_erase (mem_of_mem_erase t))

#print axioms Sheet.sum
#print axioms Sheet.step
end
end SigmaKite

/-! Fit one array of states and one unordered polynomial divisor list per phase. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}
variable {x : ℕ → ℕ}

def Track (x : ℕ → ℕ) (n d m i : ℕ) (f : ℚ[X]) :=
  f.natDegree≤ d ∧ ∀ t≤ m+1,f.eval (t:ℚ)=x (i+n*t)

structure Divisors (x : ℕ → ℕ) (n p b d m i : ℕ) (s : Finset ℚ[X]) : Prop where
  size : s.card≤ b
  degrees : ∀ f∈s,f.natDegree≤ d
  data : ∀ t≤ m,ListAt p t (x (i+n*t)) s ∧
    (x (i+n*t+1):ℚ)+1=∑ a ∈ s,a.eval (t:ℚ)

structure Chart (x : ℕ → ℕ) (n p b d m : ℕ) : Prop where
  growing : x 0< x n
  samples : p≤ m
  room : b*(2*d)≤ m
  high : d≤ m
  states : ∀ i≤ n,∃ f,Track x n d m i f
  rows : ∀ i< n,∃ s,Divisors x n p b d m i s

lemma Chart.step (c : Chart x n p b d m) (t : i< n)
    (u : Track x n d m i f) (v : Track x n d m (i+1) g) : Step p b f g := by
  obtain ⟨s,h⟩ := c.rows _ t
  apply Sheet.step (d:=d) (m:=m) (s:=s)
  refine ⟨c.samples,c.room,c.high,u.1,v.1,h.size,h.degrees,?_⟩
  intro j e
  obtain ⟨r,w⟩ := h.data j e
  refine ⟨_,r,u.2 _ (by omega),?_⟩
  rwa [v.2 j (by omega),show i+1+n*j=i+n*j+1 by omega]

lemma Track.back (a : Track x n d m n f) (b : Track x n d m 0 g) (t : d≤ m) :
    f=taylor 1 g := by
  apply identify (a.1.trans t) (by rw [natDegree_taylor];exact b.1.trans t)
  intro i e
  rw [a.2 i (by omega),taylor_eval,←Nat.cast_succ,b.2 (i+1) (by omega)]
  rw [zero_add,Nat.mul_succ,Nat.add_comm]

lemma Track.active (a : Track x n d m 0 f) (g : x 0< x n) : 0< f.natDegree := by
  by_contra! v
  obtain ⟨z,w⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero v)
  have s := a.2 0 (by omega)
  have t := a.2 1 (by omega)
  simp only [←w,eval_C,mul_zero,mul_one,zero_add] at s t
  exact g.ne (Nat.cast_injective (s.symm.trans t))

#print axioms Chart.step
#print axioms Track.back
#print axioms Track.active
end
end SigmaKite

/-! Explicit obstruction for arbitrary unordered polynomial divisor data over finite intervals. -/

namespace SigmaKite
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p b k d n i j : ℕ} {f g a q : ℚ[X]} {F : ℕ → ℚ[X]}
open SigmaLoon (Part Wide Step Rough)
variable {m t : ℕ} {s : Finset ℚ[X]}
variable {x : ℕ → ℕ}

theorem Chart.threshold (c : Chart x n p b d m) : p≤ n*b := by
  by_contra! t
  choose! F h using c.states
  have a := h 0 (Nat.zero_le _)
  have v : SigmaLoon.Cycle p b n F := by
    refine ⟨(Nat.zero_le _).trans_lt t,a.active c.growing,?_,(h n le_rfl).back a c.high⟩
    exact fun i v => c.step v (h i v.le) (h (i+1) v)
  exact SigmaLoon.impossible v t

theorem no_chart (c : Chart x n (n*b+1) b d m) : False :=
  Nat.not_succ_le_self _ c.threshold

#print axioms Chart.threshold
#print axioms no_chart
end
end SigmaKite
