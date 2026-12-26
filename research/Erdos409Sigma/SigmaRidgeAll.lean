import SigmaScreeAll

/-! An elementary uniform bound for components of a nonnegative real sextic via perturbation and interpolation. -/

/- An elementary degree filtration of real polynomial functions in any set of coordinates. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}

inductive Form : ℕ → ((I → ℝ) → ℝ) → Prop where
  | const (a : ℝ) : Form 0 (fun _ => a)
  | var (i : I) : Form 1 (fun x => x i)
  | add {f g : (I → ℝ) → ℝ} {d : ℕ} : Form d f → Form d g → Form d (fun x => f x+g x)
  | mul {f g : (I → ℝ) → ℝ} {m n : ℕ} : Form m f → Form n g → Form (m+n) (fun x => f x*g x)
  | mono {f : (I → ℝ) → ℝ} {m n : ℕ} : Form m f → m≤ n → Form n f

lemma Form.any (d : ℕ) (a : ℝ) : Form (I:=I) d (fun _ => a) :=
  (Form.const a).mono (Nat.zero_le _)

lemma Form.smul (c : ℝ) (h : Form d f) : Form d (fun x => c*f x) :=
  ((Form.const c).mul h).mono (by omega)

lemma Form.sub (h : Form d f) (k : Form d g) : Form d (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (k.smul (-1))

lemma Form.pow (h : Form d f) (n : ℕ) : Form (d*n) (fun x => f x^n) := by
  induction n with
  | zero => simp only [mul_zero,pow_zero];exact Form.const 1
  | succ n ih => simpa only [Nat.mul_succ,pow_succ] using ih.mul h

lemma Form.sum {κ : Type} (S : Finset κ) {f : κ → (I → ℝ) → ℝ}
    (h : ∀ i∈S,Form d (f i)) : Form d (fun x => ∑ i∈S,f i x) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty];exact Form.any d 0
  | insert i S v ih =>
    simp only [sum_insert v]
    exact (h i (mem_insert_self ..)).add (ih fun j b => h j (mem_insert_of_mem b))

lemma Form.continuous (h : Form d f) : Continuous f := by
  induction h with
  | const _ => exact continuous_const
  | var i => exact continuous_apply _
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | mono _ _ a => exact a

#print axioms Form.any
#print axioms Form.smul
#print axioms Form.sub
#print axioms Form.pow
#print axioms Form.sum
#print axioms Form.continuous

end
end SigmaRidge

/- Low-degree multipliers act on an evaluation space through their monomials. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}
variable [Fintype I] {z : J → I → ℝ} {S : Submodule ℝ (J → ℝ)}

def mon (z : J → I → ℝ) (a : I → ℕ) (j : J) : ℝ := ∏ i,z j i^a i

lemma mon_zero (z : J → I → ℝ) : mon z 0=1 := by ext; simp [mon]

lemma mon_add (z : J → I → ℝ) (a b : I → ℕ) :
    mon z (a+b)=mon z a*mon z b := by
  ext
  simp only [mon,Pi.add_apply,pow_add,prod_mul_distrib,Pi.mul_apply]

def spike (i : I) (k : ℕ) (t : I) := if t=i then k else 0

lemma mon_spike (z : J → I → ℝ) (i : I) (k : ℕ) :
    mon z (spike i k)=fun j => z j i^k := by
  ext j
  rw [mon,prod_eq_single i]
  · simp [spike]
  · intro r _ h
    simp [spike,h]
  simp

lemma weight (i : I) (k : ℕ) : ∑ t,spike i k t=k := by simp [spike]

lemma Form.action (h : Form d f) (w : J → ℝ)
    (a : ∀ e : I → ℕ,(∑ i,e i)≤ d → w*mon z e∈S) :
    w*(fun j => f (z j))∈S := by
  induction h generalizing w with
  | const r =>
    have m : w∈S := by simpa only [mon_zero,mul_one] using a 0 (by simp)
    convert S.smul_mem r m using 1
    ext j;exact mul_comm ..
  | var i =>
    simpa only [mon_spike,pow_one] using a (spike i 1) (by rw [weight])
  | add _ _ i k =>
    convert S.add_mem (i w a) (k w a) using 1
    ext j;exact mul_add ..
  | @mul f g m n _ _ i k =>
    rw [show w*(fun j => f (z j)*g (z j))=w*(fun j => g (z j))*(fun j => f (z j)) by
      ext j;simp only [Pi.mul_apply];ring]
    apply i
    intro b u
    rw [mul_right_comm]
    apply k
    intro c v
    rw [mul_assoc,←mon_add]
    exact a _ (by simp only [Pi.add_apply,sum_add_distrib];omega)
  | mono _ r i => exact i w fun e b => a e (b.trans r)

#print axioms mon_zero
#print axioms mon_add
#print axioms mon_spike
#print axioms weight
#print axioms Form.action

end
end SigmaRidge

/- A system of pure powers equal to lower-degree expressions bounds all evaluations by a finite box of monomials. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}
variable [Fintype I] {z : J → I → ℝ} {S : Submodule ℝ (J → ℝ)}

def basisBox (z : J → I → ℝ) (d : ℕ) (e : I → Fin d) : J → ℝ :=
  mon z (fun i => e i)

def space (z : J → I → ℝ) (d : ℕ) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ (Set.range (basisBox z d))

def Reduced (z : J → I → ℝ) (d : ℕ) :=
  ∀ i : I,∃ p : (I → ℝ) → ℝ,Form d p ∧ ∀ j,(z j i)^(d+1)=p (z j)

lemma reduce (r : Reduced z d) (e : I → ℕ) : mon z e∈space z (d+1) := by
  induction e using WellFounded.induction
    (measure (fun b : I → ℕ => ∑ j,b j)).wf with
  | h e ih =>
    by_cases t : ∀ i,e i< d+1
    · exact Submodule.subset_span ⟨fun i => ⟨e i,t i⟩,rfl⟩
    push Not at t
    obtain ⟨i,b⟩ := t
    let a := e-spike i (d+1)
    have h : a+spike i (d+1)=e := by
      apply tsub_add_cancel_of_le
      intro j
      by_cases w : j=i
      · simpa [spike,w] using b
      simp [spike,w]
    have w : (∑ j,a j)+(d+1)=(∑ j,e j) := by
      simpa only [Pi.add_apply,sum_add_distrib,weight] using
        congrArg (fun f : I → ℕ => ∑ j,f j) h
    obtain ⟨p,q,eq⟩ := r i
    rw [←h,mon_add,mon_spike,show (fun j => z j i^(d+1))=(fun j => p (z j)) from funext eq]
    apply q.action
    intro f v
    rw [←mon_add]
    apply ih
    change (∑ i,(a+f) i)<∑ i,e i
    simp only [Pi.add_apply,sum_add_distrib]
    omega

lemma Reduced.mem (r : Reduced z d) (h : Form n f) :
    (fun j => f (z j))∈space z (d+1) := by
  simpa only [one_mul] using h.action (z:=z) (S:=space z (d+1)) 1
    (fun a _ => by rw [one_mul];exact reduce r a)

#print axioms reduce
#print axioms Reduced.mem

end
end SigmaRidge

/- Interpolation separates every finite collection of distinct solutions. The monomial box therefore bounds their number. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}
variable [Fintype I] {z : J → I → ℝ} {S : Submodule ℝ (J → ℝ)}

omit [Fintype I] in
lemma separate (v : Function.Injective z) (i : J) (A : Finset J) (h : i∉A) :
    ∃ n f,Form n f ∧ f (z i)=1 ∧ ∀ j∈A,f (z j)=0 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,_,Form.const 1,rfl,by simp⟩
  | insert a A _ ih =>
    rw [mem_insert,not_or] at h
    obtain ⟨n,f,k,t,w⟩ := ih h.2
    obtain ⟨b,r⟩ := Function.ne_iff.mp (v.ne h.1)
    have g := ((Form.var b).sub (Form.any 1 (z a b))).smul (z i b-z a b)⁻¹
    refine ⟨_,_,k.mul g,by simp [t,sub_ne_zero.mpr r],?_⟩
    intro j p
    rcases mem_insert.mp p with rfl|p
    · simp
    simp [w j p]

open Module

lemma Reduced.top [Fintype J] (r : Reduced z d) (v : Function.Injective z) :
    space z (d+1)=⊤ := by
  apply top_unique
  rw [←(Pi.basisFun ℝ J).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  obtain ⟨_,f,h,g,k⟩ := separate v j (univ.erase j) (notMem_erase _ _)
  have e : (Pi.basisFun ℝ J) j=(fun i => f (z i)) := by
    ext i
    rw [Pi.basisFun_apply]
    by_cases p : i=j
    · subst i;simp [g]
    simp [p,k i (mem_erase.mpr ⟨p,mem_univ _⟩)]
  rw [e]
  exact r.mem h

theorem Reduced.bound [Fintype J] (r : Reduced z d) (v : Function.Injective z) :
    Fintype.card J≤(d+1)^Fintype.card I := by
  classical
  let b := basisBox z (d+1)
  have h : finrank ℝ (space z (d+1))≤ Fintype.card (Set.range b) := by
    simpa only [Set.toFinset_card] using! finrank_span_le_card (R:=ℝ) (Set.range b)
  rw [r.top v,finrank_top,finrank_pi] at h
  simpa only [Fintype.card_fun,Fintype.card_fin] using h.trans (Fintype.card_range_le b)

#print axioms separate
#print axioms Reduced.top
#print axioms Reduced.bound

end
end SigmaRidge

/- Partial derivatives stay in the same degree filtration. An eighth-power penalty has pure seventh-power partials. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}

def step (x : I → ℝ) (i : I) (t : ℝ) (j : I) := x j+t*(if j=i then 1 else 0)

lemma step_zero (x : I → ℝ) (i : I) : step x i 0=x := by
  ext
  simp [step]

lemma step_cts (x : I → ℝ) (i : I) : Continuous (step x i) := by
  unfold step
  fun_prop

lemma step_diff (x : I → ℝ) (i j : I) :
    HasDerivAt (fun t => step x i t j) (if j=i then 1 else 0) 0 := by
  simpa only [one_mul] using!
    ((hasDerivAt_id' (0:ℝ)).mul_const (if j=i then (1:ℝ) else 0)).const_add (x j)

lemma Form.direction (e : Form d f) (i : I) :
    ∃ g,Form d g ∧ ∀ x,HasDerivAt (fun t => f (step x i t)) (g x) 0 := by
  induction e with
  | const c => exact ⟨_,Form.const 0,fun _ => hasDerivAt_const _ c⟩
  | var j => exact ⟨_,Form.any _ _,fun x => step_diff x i j⟩
  | add _ _ ha hb =>
    obtain ⟨_,p,q⟩ := ha
    obtain ⟨_,r,s⟩ := hb
    exact ⟨_,p.add r,fun x => (q x).add (s x)⟩
  | mul a b ha hb =>
    obtain ⟨_,p,q⟩ := ha
    obtain ⟨_,r,s⟩ := hb
    refine ⟨_,(p.mul b).add (a.mul r),fun x => ?_⟩
    simpa only [step_zero] using (q x).fun_mul (s x)
  | mono _ h a =>
    obtain ⟨_,p,q⟩ := a
    exact ⟨_,p.mono h,q⟩

variable [Fintype I]

def penalty (x : I → ℝ) : ℝ := ∑ i,x i^8

lemma penalty_diff (x : I → ℝ) (i : I) :
    HasDerivAt (fun t => penalty (step x i t)) (8*x i^7) 0 := by
  have h (j : I) (_ : j∈univ) :
      HasDerivAt (fun t => step x i t j^8) (if j=i then 8*x j^7 else 0) 0 := by
    simpa only [step_zero,Pi.pow_def,Nat.cast_ofNat,show 8-1=7 from rfl,
      mul_ite,mul_one,mul_zero] using (step_diff x i j).pow 8
  simpa only [sum_ite_eq',mem_univ,ite_true] using! HasDerivAt.fun_sum h

#print axioms step_zero
#print axioms step_cts
#print axioms step_diff
#print axioms Form.direction
#print axioms penalty_diff

end
end SigmaRidge

/- The eighth-power perturbation bounds all coordinates and gives a monic seventh-power relation. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}
variable [Fintype I] {z : J → I → ℝ} {S : Submodule ℝ (J → ℝ)}

lemma Form.critical {ε : ℝ} (h : Form 6 f) (a : 0<ε)
    (t : ∀ j,IsLocalMin (fun x => f x+ε*penalty x) (z j)) : Reduced z 6 := by
  intro i
  obtain ⟨g,d,v⟩ := h.direction i
  refine ⟨_,d.smul (-(ε*8)⁻¹),fun j => ?_⟩
  have l : IsLocalMin (fun x => f x+ε*penalty x) (step (z j) i 0) := by
    rw [step_zero]
    exact t j
  have c := l.comp_continuous (step_cts (z j) i).continuousAt
  have eq := c.hasDerivAt_eq_zero ((v (z j)).add ((penalty_diff (z j) i).const_mul ε))
  change z j i^7= -(ε*8)⁻¹*g (z j)
  field_simp
  linarith

lemma penalty_cts : Continuous (penalty (I:=I)) := by
  unfold penalty
  fun_prop

lemma penalty_nn (x : I → ℝ) : 0≤ penalty x :=
  sum_nonneg fun _ _ => by positivity

lemma penalty_proper (r : ℝ) : IsCompact {x : I → ℝ | penalty x≤ r} := by
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_le penalty_cts continuous_const,?_⟩
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨|r|+1,?_⟩
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  have e : x i^8≤ r :=
    (single_le_sum (f:=fun j => x j^8) (fun _ _ => by positivity) (mem_univ i)).trans hx
  rcases le_total |x i| 1 with b|b
  · linarith [abs_nonneg r]
  have d := le_self_pow₀ b (by decide : (8:ℕ)≠0)
  rw [(by decide : Even 8).pow_abs] at d
  linarith [le_abs_self r]

#print axioms Form.critical
#print axioms penalty_cts
#print axioms penalty_nn
#print axioms penalty_proper

end
end SigmaRidge

/- Every nonnegative sextic has a bounded number of real zero-set components, including noncompact ones. -/

namespace SigmaRidge
noncomputable section
open Finset
open scoped Classical
variable {I J : Type} {m n d : ℕ} {f g : (I → ℝ) → ℝ}
variable [Fintype I] {z : J → I → ℝ} {S : Submodule ℝ (J → ℝ)}

lemma Form.count [Fintype J] (h : Form 6 f) (p : ∀ x,0≤ f x)
    (a : ∀ j,f (z j)=0)
    (e : ∀ i j,i≠j → z j∉connectedComponentIn {x|f x=0} (z i)) :
    Fintype.card J≤7^Fintype.card I := by
  obtain ⟨ε,y,b,c,d⟩ :=
    SigmaScree.separate h.continuous p penalty_cts penalty_nn penalty_proper z a e
  exact (h.critical b d).bound c

theorem Form.exists_reps (h : Form 6 f) (p : ∀ x,0≤ f x) :
    ∃ Y : Finset (I → ℝ),Y.card≤7^Fintype.card I ∧
      ∀ x,f x=0 → ∃ y∈Y,y∈connectedComponentIn {t | f t=0} x := by
  by_contra! b
  have a (k : ℕ) (l : k≤7^Fintype.card I+1) : ∃ Y : Finset (I → ℝ),
      Y.card=k ∧ (∀ x∈Y,f x=0) ∧ ∀ x∈Y,∀ y∈Y,x≠y →
        y∉connectedComponentIn {t | f t=0} x := by
    induction k with
    | zero => exact ⟨∅,by simp⟩
    | succ k ih =>
      obtain ⟨Y,m,v,r⟩ := ih (by omega)
      obtain ⟨x,t,u⟩ := b Y (by omega)
      have n : x∉Y := fun w => u x w (mem_connectedComponentIn t)
      refine ⟨insert x Y,(card_insert_of_notMem n).trans (by omega),?_,?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl|yy
        · exact t
        exact v _ yy
      intro y hy z hz ne w
      rcases mem_insert.mp hy with rfl|yy <;> rcases mem_insert.mp hz with rfl|zz
      · exact ne rfl
      · exact u _ zz w
      · exact u _ yy (by rw [←connectedComponentIn_eq w];exact mem_connectedComponentIn (v _ yy))
      exact r _ yy _ zz ne w
  obtain ⟨Y,c,m,d⟩ := a _ le_rfl
  have g := h.count (z:=fun y : Y => y.val) p (fun y => m _ y.property)
    (fun x y ne => d _ x.property _ y.property (fun eq => ne (Subtype.ext eq)))
  rw [Fintype.card_coe,c] at g
  omega

#print axioms Form.count
#print axioms Form.exists_reps

end
end SigmaRidge
