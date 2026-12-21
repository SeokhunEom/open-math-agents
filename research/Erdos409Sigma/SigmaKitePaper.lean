import SigmaLoonPaper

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
