import Mathlib

/-! Uniform logarithmic bound for two arbitrary fixed-order rational linear recurrences in a prime chain. Main results: SigmaTranslatedPrimePure.impossible and SigmaRecurrencePure.logarithmic. -/


/-! A linear polynomial taking large prime values at consecutive integers has slope larger in absolute value than the length minus one. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def Large (p : ℕ) (f : ℚ[X]) :=
  ∀ i ≤ p,∃ v : ℕ,v.Prime ∧ p+1<v ∧ f.eval (i:ℚ)=v

lemma Large.positive (v : Large p f) : 1 < f.eval 0 := by
  obtain ⟨n,h,_,e⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at e
  rw [e]
  exact_mod_cast h.one_lt

lemma Large.nonzero (v : Large p f) : f≠0 := by
  intro h
  have t := v.positive
  norm_num [h] at t

lemma Large.obstruction (v : Large p f) (w : 0<k) (t : k ≤ p)
    (e : (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0+k*i) ∨
      (∀ i : ℕ,f.eval (i:ℚ)=f.eval 0-k*i)) : False := by
  obtain ⟨a,_,_,h⟩ := v 0 (Nat.zero_le _)
  rw [Nat.cast_zero] at h
  let M := k+1
  let _ : NeZero M := ⟨Nat.succ_ne_zero _⟩
  have u : (k:ZMod M) = -1 := eq_neg_of_add_eq_zero_left (by
    rw [←Nat.cast_add_one]; exact ZMod.natCast_self M)
  obtain ⟨z,y⟩ : ∃ z : ZMod M,∀ i : ℕ,(i:ZMod M)=z →
      ∀ n : ℕ,f.eval (i:ℚ)=n → (n:ZMod M)=0 := by
    rcases e with l|l
    · refine ⟨a,fun i r n d => ?_⟩
      rw [l,h] at d
      have b : a+k*i=n := by exact_mod_cast d
      rw [←b,Nat.cast_add,Nat.cast_mul,u,r]
      ring
    · refine ⟨-(a:ZMod M),fun i r n d => ?_⟩
      rw [l,h,sub_eq_iff_eq_add] at d
      have b : a=n+k*i := by exact_mod_cast d
      have c := congrArg (fun x : ℕ => (x:ZMod M)) b
      simp only [Nat.cast_add,Nat.cast_mul,u,r] at c
      linear_combination -c
  have d : z.val < k+1 := ZMod.val_lt z
  obtain ⟨n,s,b,c⟩ := v z.val (by omega)
  have j : M∣n := (ZMod.natCast_eq_zero_iff n M).mp (y _ (ZMod.natCast_zmod_val z) _ c)
  have x := s.eq_one_or_self_of_dvd _ j
  unfold M at x
  omega

#print axioms Large.positive
#print axioms Large.nonzero
#print axioms Large.obstruction
end
end SigmaTranslatedPrimePure

/-! An affine coordinate contributes at most the reciprocal of the period to the normalized change in the next coefficient. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma linear (h : f.natDegree=1) (z : ℚ) :
    f.eval z=f.eval 0+f.leadingCoeff*z := by
  have r (y : ℚ) : f.eval y=f.coeff 1*y+f.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one h.le]
    simp
  rw [r,r,leadingCoeff,h]
  ring

def contribution (f : ℚ[X]) : ℚ :=
  if f.natDegree=1 then 1/f.leadingCoeff else 0

lemma Large.limit (v : Large p f) (t : 0 < p) :
    (p:ℚ)*contribution f ≤ 1 := by
  unfold contribution
  split
  next h =>
    have y := leadingCoeff_ne_zero.mpr v.nonzero
    rcases lt_or_gt_of_ne y with b|b
    · have a := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) p)
        (div_nonpos_of_nonneg_of_nonpos zero_le_one b.le)
      exact a.trans zero_le_one
    rw [←mul_div_assoc,mul_one,div_le_iff₀ b,one_mul]
    by_contra! u
    obtain ⟨m,_,_,e⟩ := v 0 (Nat.zero_le _)
    obtain ⟨n,_,_,j⟩ := v 1 t
    rw [Nat.cast_zero] at e
    rw [Nat.cast_one,linear h,e,mul_one] at j
    have g : m < n := by exact_mod_cast (show (m:ℚ) < n by linarith)
    have w : ((n-m:ℕ):ℚ)=f.leadingCoeff := by rw [Nat.cast_sub g.le];linarith
    have c : n-m ≤ p := by exact_mod_cast (w.trans_le u.le)
    apply v.obstruction (by omega : 0<n-m) c
    exact Or.inl (fun i => by rw [linear h,w])
  simp

#print axioms linear
#print axioms Large.limit
end
end SigmaTranslatedPrimePure

/-! Translation by one adds the degree times the leading coefficient in the next slot. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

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

lemma more (h : 0 < f.natDegree) (t : g+1=f) :
    g.natDegree=f.natDegree ∧ g.leadingCoeff=f.leadingCoeff := by
  have v : 0 < g.natDegree := by
    by_contra! k
    obtain ⟨x,b⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero k)
    rw [←t,←b,←map_one C,←map_add,natDegree_C] at h
    omega
  have w : (1:ℚ[X]).natDegree < g.natDegree := by simpa using v
  rw [←t]
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt w).symm,by
    rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree w)]⟩

#print axioms translated
#print axioms more
end
end SigmaTranslatedPrimePure

/-! Adding one to the cofactor and replacing the base square by its cyclotomic sum preserve degrees and increase absolute leading coefficients exactly in degree zero. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def phi (q : ℚ[X]) := q^2+q+1

structure Gains (f g : ℚ[X]) : Prop where
  live : g ≠ 0
  degree : g.natDegree=f.natDegree
  weak : |f.leadingCoeff| ≤ |g.leadingCoeff|
  strict : f.natDegree=0 → |f.leadingCoeff| < |g.leadingCoeff|

lemma Gains.of_degree (h : g.natDegree < f.natDegree) : Gains f (f+g) := by
  have e : (f+g).leadingCoeff=f.leadingCoeff :=
    by rw [add_comm,leadingCoeff_add_of_degree_lt (degree_lt_degree h)]
  exact ⟨leadingCoeff_ne_zero.mp (e ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega))),
    natDegree_add_eq_left_of_natDegree_lt h,by rw [e],fun a => by omega⟩

lemma Large.first (v : Large p a) : Gains a (a+1) := by
  by_cases h : a.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_one C,←map_add]
    refine ⟨C_ne_zero.mpr (by linarith),by simp,?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos (by linarith),abs_of_pos (by linarith)] <;> linarith
  exact Gains.of_degree (by rw [natDegree_one];omega)

lemma Large.second (v : Large p q) : Gains (q^2) (phi q) := by
  unfold phi
  by_cases h : q.natDegree=0
  · obtain ⟨x,rfl⟩ := natDegree_eq_zero.mp h
    have g := v.positive
    rw [eval_C] at g
    rw [←map_pow,←map_add,←map_one C,←map_add]
    have w : 0 < x^2 := by positivity
    refine ⟨C_ne_zero.mpr (by linarith),by simp only [natDegree_C],?_,fun _ => ?_⟩ <;>
      rw [leadingCoeff_C,leadingCoeff_C,abs_of_pos w,abs_of_pos (by linarith)] <;> linarith
  rw [add_assoc]
  apply Gains.of_degree
  rw [natDegree_pow,v.first.degree]
  omega

#print axioms Gains.of_degree
#print axioms Large.first
#print axioms Large.second
end
end SigmaTranslatedPrimePure

/-! For any transition the state degree stays fixed and the absolute leading coefficient is nondecreasing. Equality excludes both constant coordinates. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

def state (a q : ℚ[X]) := a*q^2

lemma degree (h : Large p a) (v : Large p q) :
    (state a q).natDegree=a.natDegree+2*q.natDegree := by
  rw [state,natDegree_mul h.nonzero (pow_ne_zero _ v.nonzero),natDegree_pow]

lemma gain (h : Large p a) (v : Large p q)
    (t : 0 < (state a q).natDegree) (s : f+1=(a+1)*phi q) :
    f.natDegree=(state a q).natDegree ∧
    |(state a q).leadingCoeff| ≤ |f.leadingCoeff| ∧
    (|f.leadingCoeff|=|(state a q).leadingCoeff| →
      0<a.natDegree ∧ 0<q.natDegree) := by
  have e := more (f:=(a+1)*phi q) (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    rwa [← degree h v]) s
  refine ⟨e.1.trans ?_,?_⟩
  · rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow,degree h v]
  rw [e.2,state,leadingCoeff_mul,leadingCoeff_mul,abs_mul,abs_mul]
  refine ⟨mul_le_mul h.first.weak v.second.weak (abs_nonneg _) (abs_nonneg _),fun z => ?_⟩
  have y := abs_pos.mpr (leadingCoeff_ne_zero.mpr h.nonzero)
  have u := abs_pos.mpr (leadingCoeff_ne_zero.mpr (pow_ne_zero 2 v.nonzero))
  constructor
  · by_contra! t
    exact z.not_gt ((mul_lt_mul_of_pos_right (h.first.strict (by omega)) u).trans_le
      (mul_le_mul_of_nonneg_left v.second.weak (abs_nonneg _)))
  by_contra! t
  have g := v.second.strict (by rw [natDegree_pow];omega)
  exact z.not_gt ((mul_lt_mul_of_pos_left g y).trans_le
    (mul_le_mul_of_nonneg_right h.first.weak (abs_nonneg _)))

#print axioms degree
#print axioms gain
end
end SigmaTranslatedPrimePure

/-! Only linear coordinates enter the term of degree one below the state. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma sum_terms (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1) :
    (a*q+a+q^2+q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  rw [degree h v] at e
  rw [coeff_add,coeff_add,coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree < d),
    coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < d),state,leadingCoeff_mul,
    leadingCoeff_pow,add_zero,add_zero,mul_add]
  have r : (a*q).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution q := by
    unfold contribution
    have b := natDegree_mul h.nonzero v.nonzero
    split
    next z =>
      rw [show d=(a*q).natDegree by omega,←leadingCoeff,leadingCoeff_mul]
      have t := leadingCoeff_ne_zero.mpr v.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (a*q).natDegree < d),mul_zero]
  have s : (q^2).coeff d=a.leadingCoeff*q.leadingCoeff^2*contribution a := by
    unfold contribution
    have b := natDegree_pow q 2
    split
    next z =>
      rw [show d=(q^2).natDegree by omega,←leadingCoeff,leadingCoeff_pow]
      have t := leadingCoeff_ne_zero.mpr h.nonzero
      field_simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega : (q^2).natDegree < d),mul_zero]
  rw [r,s,add_comm]

#print axioms sum_terms
end
end SigmaTranslatedPrimePure

/-! A translated cycle with increasing initial state has positive coordinate degrees at every phase. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

structure Cycle (p : ℕ) (A Q : ℕ → ℚ[X]) : Prop where
  pos : 0<p
  big : ∀ i < p,Large p (A i) ∧ Large p (Q i)
  rule : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i)
  back : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))
  active : 0 < (state (A 0) (Q 0)).natDegree

def weight (A Q : ℕ → ℚ[X]) (i : ℕ) := |(state (A i) (Q i)).leadingCoeff|

lemma Cycle.equal_degree (g : Cycle p A Q) (i : ℕ) (h : i≤p) :
    (state (A i) (Q i)).natDegree=(state (A 0) (Q 0)).natDegree := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := g.big i h
    have t := ih (by omega)
    exact (gain a b (by rw [t];exact g.active) (g.rule i h)).1.trans t

lemma Cycle.degrees (g : Cycle p A Q) (h : i < p) :
    0 < (A i).natDegree ∧ 0 < (Q i).natDegree := by
  have t (j : ℕ) (v : j < p) :=
    (gain (g.big j v).1 (g.big j v).2
      (by rw [g.equal_degree j v.le];exact g.active) (g.rule j v)).2
  have m (j k : ℕ) (s : j ≤ k) (r : k ≤ p) : weight A Q j ≤ weight A Q k := by
    induction k, s using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (t k r).1
  have w : weight A Q p = weight A Q 0 := by
    rw [weight,weight,g.back,leadingCoeff_taylor]
  apply (t i h).2
  exact le_antisymm (((m (i+1) p h le_rfl).trans_eq w).trans (m 0 i (by omega) h.le)) (t i h).1

#print axioms Cycle.equal_degree
#print axioms Cycle.degrees
end
end SigmaTranslatedPrimePure

/-! Each phase has the same leading coefficient and the normalized next coefficients differ by the two affine contributions. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma change_state (h : Large p a) (v : Large p q)
    (u : 0<a.natDegree) (w : 0<q.natDegree)
    (e : (state a q).natDegree=d+1)
    (s : f+1=(a+1)*phi q) :
    f.leadingCoeff=(state a q).leadingCoeff ∧
      f.coeff d-(state a q).coeff d=(state a q).leadingCoeff*(contribution a+contribution q) := by
  have l := more (g:=f) (by
    rw [natDegree_mul h.first.live v.second.live,h.first.degree,v.second.degree,natDegree_pow]
    omega) s
  have p : f-state a q=a*q+a+q^2+q := by
    rw [eq_sub_of_add_eq s]
    unfold state phi
    ring
  refine ⟨l.2.trans ?_,?_⟩
  · have t : q.natDegree < (q^2).natDegree := by rw [natDegree_pow];omega
    have r : (q+1).natDegree < (q^2).natDegree := by rw [v.first.degree];exact t
    rw [phi,add_assoc (q^2),state,leadingCoeff_mul,leadingCoeff_mul,add_comm (q^2),
      leadingCoeff_add_of_degree_lt (degree_lt_degree r),add_comm a,
      leadingCoeff_add_of_degree_lt (degree_lt_degree (by simpa using u : (1:ℚ[X]).natDegree < a.natDegree))]
  rw [←coeff_sub,p,sum_terms h v u w e]

#print axioms change_state
end
end SigmaTranslatedPrimePure

/-! Summing the individual prime progression bounds caps the possible translation contribution at two. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.ceiling (c : Cycle p A Q) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) ≤ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℚ) by exact_mod_cast c.pos)
  rw [mul_sum]
  have t : (∑ _i ∈ range p,(2:ℚ)) = p*2 := by simp
  apply le_trans _ t.le
  apply sum_le_sum
  intro i g
  obtain ⟨a,b⟩ := c.big i (mem_range.mp g)
  rw [mul_add]
  exact (add_le_add (a.limit c.pos) (b.limit c.pos)).trans_eq (by norm_num)

#print axioms Cycle.ceiling
end
end SigmaTranslatedPrimePure

/-! The degree equals the sum of reciprocal slopes of the linear coordinates. This rules out translated cycles of any degree with the indicated prime samples. -/

namespace SigmaTranslatedPrimePure
noncomputable section
open Finset Polynomial
open scoped Classical
variable {p m k d i j : ℕ} {a q b r f g : ℚ[X]} {A Q : ℕ → ℚ[X]}

lemma Cycle.identity (c : Cycle p A Q) (e : (state (A 0) (Q 0)).natDegree=d+1) :
    ∑ i ∈ range p,(contribution (A i)+contribution (Q i)) = (d+1:ℕ) := by
  let X i := state (A i) (Q i)
  have t (i : ℕ) (s : i < p) := change_state (c.big i s).1 (c.big i s).2
    (c.degrees s).1 (c.degrees s).2 ((c.equal_degree i s.le).trans e) (c.rule i s)
  have l (i : ℕ) (s : i≤p) : (X i).leadingCoeff=(X 0).leadingCoeff := by
    induction i with
    | zero => rfl
    | succ i ih => exact (t i s).1.trans (ih (by omega))
  have b : (X 0).leadingCoeff≠0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt c.active)
  apply mul_left_cancel₀ b
  rw [mul_sum]
  calc
    _ = ∑ i ∈ range p,((X (i+1)).coeff d-(X i).coeff d) := by
      refine sum_congr rfl fun i g => ?_
      rw [←l i (mem_range.mp g).le]
      exact (t i (mem_range.mp g)).2.symm
    _ = (X p).coeff d-(X 0).coeff d := sum_range_sub (fun i => (X i).coeff d) p
    _ = _ := by rw [show X p=taylor 1 (X 0) from c.back,translated e,mul_comm]

theorem impossible (c : Cycle p A Q) : False := by
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero c.active.ne'
  have z := c.ceiling
  rw [c.identity e] at z
  have l : d+1 ≤ 2 := by exact_mod_cast z
  have p := c.degrees c.pos
  rw [degree (c.big _ c.pos).1 (c.big _ c.pos).2] at e
  omega

#print axioms Cycle.identity
#print axioms impossible
end
end SigmaTranslatedPrimePure

/-! For a monic integer polynomial with coefficients of absolute value at most one, every complex root has norm at most two. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

structure Short (P : ℤ[X]) : Prop where
  monic : P.Monic
  small : ∀ i : ℕ,|P.coeff i| ≤ 1

lemma Short.bound (v : Short P) (h : (P.map (algebraMap ℤ ℂ)).IsRoot z) :
    ‖z‖ ≤ 2 := by
  have e := v.monic.map (algebraMap ℤ ℂ)
  have b := IsRoot.norm_lt_cauchyBound e.ne_zero h
  have a : ‖z‖₊ ≤ 2 := by
    apply b.le.trans
    rw [cauchyBound,e.leadingCoeff,nnnorm_one,div_one,show (2:ℝ≥0)=1+1 from one_add_one_eq_two.symm]
    apply add_le_add_left
    refine Finset.sup_le (fun i _ => ?_)
    have t : ‖(P.coeff i:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast v.small i
    rw [coeff_map,algebraMap_int_eq]
    change ‖(P.coeff i:ℂ)‖₊ ≤ 1
    exact NNReal.coe_le_coe.mp t
  exact_mod_cast a

def Pool (d : ℕ) := {z : ℂ | (∃ f : ℚ[X],f≠0 ∧ f.natDegree ≤ d ∧ aeval z f=0) ∧
    ∃ P : ℤ[X],Short P ∧ aeval z P=0}

lemma low (e : z ∈ Pool d) :
    ∃ p : ℤ[X],p.Monic ∧ p.natDegree ≤ d ∧ aeval z p=0 ∧
      ∀ t ∈ (p.map (algebraMap ℤ ℂ)).roots,‖t‖ ≤ 2 := by
  obtain ⟨⟨f,w,h,r⟩,P,b,s⟩ := e
  have a : IsIntegral ℤ z := ⟨P,b.monic,s⟩
  have c := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a
  refine ⟨minpoly ℤ z,minpoly.monic a,?_,minpoly.aeval ℤ z,?_⟩
  · rw [← (minpoly.monic a).natDegree_map (algebraMap ℤ ℚ),←c]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ z r) w).trans h
  have u := minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans s)
  rw [c] at u
  have m := map_dvd (Polynomial.mapRingHom (algebraMap ℚ ℂ)) u
  change ((minpoly ℤ z).map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) ∣
    (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) at m
  rw [Polynomial.map_map,Polynomial.map_map,←IsScalarTower.algebraMap_eq] at m
  intro t x
  exact b.bound (IsRoot.dvd (mem_roots'.mp x).2 m)

#print axioms Short.bound
#print axioms low
end
end SigmaRecurrencePure

/-! A bounded algebraic degree and a monic relation with coefficients in the signed unit interval leave only finitely many possible complex numbers. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

theorem finite (d : ℕ) : (Pool d).Finite := by
  let K : ℕ := Nat.ceil (max (2:ℝ) 1 ^ d * d.choose (d / 2))
  have b := bUnion_roots_finite (algebraMap ℤ ℂ) d (Set.finite_Icc (-(K:ℤ)) K)
  refine b.subset fun z h => ?_
  obtain ⟨p,g,t,v,r⟩ := low h
  simp only [Set.mem_iUnion]
  refine ⟨p,⟨t,fun i => ?_⟩,?_⟩
  · rw [Set.mem_Icc,←abs_le,←@Int.cast_le ℝ]
    have a := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) g (IsAlgClosed.splits _) t r i
    rw [coeff_map,eq_intCast,Complex.norm_intCast] at a
    rw [Int.cast_abs,Int.cast_natCast]
    exact a.trans (Nat.le_ceil _)
  · exact (mem_rootSet.mpr ⟨g.ne_zero,v⟩ : z ∈ p.rootSet ℂ)

#print axioms finite
end
end SigmaRecurrencePure

/-! If a fixed initial stretch of positive powers all belong to the finite set, a nonzero root has a uniformly bounded period. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

def tests (d : ℕ) := (finite d).toFinset.card+1

def period (d : ℕ) := (tests d).factorial

lemma periodic (u : z≠0) (h : ∀ i : ℕ,0 < i → i ≤ tests d → z^i∈Pool d) :
    z^(period d) = 1 := by
  let s := (finite d).toFinset
  have r : s.card < (range (tests d)).card := by
    rw [card_range]; exact Nat.lt_succ_self _
  obtain ⟨i,m,j,n,t,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f:=fun i => z^(i+1)) r (fun i a => (finite d).mem_toFinset.mpr
      (h _ (Nat.succ_pos i) (mem_range.mp a)))
  have b (k l : ℕ) (a : k < l) (w : l < tests d) (v : z^(k+1)=z^(l+1)) :
      z^(period d)=1 := by
    have x : (l-k) ∣ period d := Nat.dvd_factorial (by omega) (by omega)
    have y : z^(l-k)=1 := by
      apply mul_left_cancel₀ (pow_ne_zero (k+1) u)
      rw [mul_one,←pow_add,show k+1+(l-k)=l+1 by omega,v]
    obtain ⟨c,f⟩ := x
    rw [f,pow_mul,y,one_pow]
  exact (lt_or_gt_of_ne t).elim (fun a => b i j a (mem_range.mp n) e)
    (fun a => b j i a (mem_range.mp m) e.symm)

#print axioms periodic
end
end SigmaRecurrencePure

/-! Control multiplicities by the degree. The extra factor of X handles a possible zero eigenvalue. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

def factor (d : ℕ) : ℚ[X] := X*(X^(period d)-1)

lemma factor_ne (d : ℕ) : factor d ≠ 0 := by
  apply mul_ne_zero X_ne_zero
  simpa using X_pow_sub_C_ne_zero (show 0 < period d from Nat.factorial_pos _) (1:ℚ)

lemma divides (h : f≠0) (v : f.natDegree ≤ d)
    (g : ∀ z : ℂ,aeval z f=0 → ∀ i : ℕ,0 < i → i ≤ tests d → z^i ∈ Pool d) :
    f ∣ factor d ^ d := by
  let a := algebraMap ℚ ℂ
  apply (map_dvd_map' a).mp
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots (map_ne_zero h)
  rw [Polynomial.map_pow,roots_pow,Multiset.le_iff_count]
  intro z
  rw [Multiset.count_nsmul]
  by_cases b : z ∈ (f.map a).roots
  · have e : aeval z f=0 := by
      rw [←eval_map_algebraMap]
      exact (mem_roots'.mp b).2
    have m : z∈((factor d).map a).roots := by
      apply (mem_roots (map_ne_zero (factor_ne _))).mpr
      change eval z ((factor d).map (algebraMap ℚ ℂ))=0
      rw [eval_map_algebraMap,factor,map_mul,aeval_X,map_sub,aeval_X_pow,map_one]
      by_cases t : z=0
      · rw [t,zero_mul]
      rw [periodic t (g z e),sub_self,mul_zero]
    exact (Multiset.count_le_card _ _).trans ((card_roots' _).trans
      (natDegree_map_le.trans (v.trans (Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr m)))))
  rw [Multiset.count_eq_zero.mpr b]
  exact Nat.zero_le _

#print axioms factor_ne
#print axioms divides
end
end SigmaRecurrencePure

/-! A short relation on each tested stride forces the minimal recurrence polynomial to divide a fixed power of a difference polynomial. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}

open IntermediateField in
lemma power_degree (h : f ≠ 0) (v : f.natDegree ≤ d) (t : aeval z f=0) (k : ℕ) :
    ∃ g : ℚ[X],g ≠ 0 ∧ g.natDegree ≤ d ∧ aeval (z^k) g=0 := by
  have a : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨f,h,t⟩
  let B := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let _ : FiniteDimensional ℚ B := IntermediateField.adjoin.finiteDimensional a
  let w : B := ⟨z^k,pow_mem (mem_adjoin_simple_self ℚ z) _⟩
  refine ⟨minpoly ℚ w,minpoly.ne_zero (Algebra.IsIntegral.isIntegral _),?_,?_⟩
  · exact (minpoly.natDegree_le w).trans ((IntermediateField.adjoin.finrank a).le.trans
      ((natDegree_le_of_dvd (minpoly.dvd ℚ z t) h).trans v))
  change aeval (B.val w) _ = _
  rw [aeval_algHom_apply,minpoly.aeval,map_zero]

def stride (P : ℤ[X]) (s : ℕ) : ℚ[X] := (P.map (algebraMap ℤ ℚ)).comp (X^s)

theorem multiple (h : f≠0) (v : f.natDegree ≤ d)
    (g : ∀ i : ℕ,0 < i → i ≤ tests d → ∃ P : ℤ[X],Short P ∧ f ∣ stride P i) :
    f ∣ factor d ^ d := by
  apply divides h v
  intro z t i p q
  obtain ⟨P,u,w⟩ := g i p q
  refine ⟨power_degree h v t i,P,u,?_⟩
  have c : aeval z (stride P i)=0 := by
    obtain ⟨x,e⟩ := w
    rw [e,map_mul,t,zero_mul]
  rwa [stride,aeval_comp,aeval_X_pow,aeval_map_algebraMap] at c

#print axioms power_degree
#print axioms multiple
end
end SigmaRecurrencePure

/-! Apply the polynomial divisibility result to the ideal of rational polynomial relations on one vector. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

def annihilator (T : Module.End ℚ V) (v : V) : Ideal ℚ[X] where
  carrier := {f | (aeval T f) v=0}
  zero_mem' := by change aeval T (0:ℚ[X]) v=0;simp
  add_mem' := by
    intro x y a b
    change aeval T (x+y) v=0
    rw [map_add,LinearMap.add_apply,show aeval T x v=0 from a,show aeval T y v=0 from b,add_zero]
  smul_mem' := by
    intro r x a
    change aeval T (r*x) v=0
    rw [map_mul,Module.End.mul_apply,show aeval T x v=0 from a,map_zero]

def Order (d : ℕ) (T : Module.End ℚ V) (v : V) :=
  ∃ f : ℚ[X],f ≠ 0 ∧ f.natDegree ≤ d ∧ aeval T f v=0

lemma generalized (o : Order d T v)
    (h : ∀ i : ℕ,0 < i → i ≤ tests d → ∃ P : ℤ[X],Short P ∧ aeval T (stride P i) v=0) :
    (T^d * (T^period d-1)^d) v = 0 := by
  let A := annihilator T v
  let f := Submodule.IsPrincipal.generator A
  have y (g : ℚ[X]) : aeval T g v=0 ↔ f ∣ g := by
    change g ∈ A ↔ _
    exact (congrArg (fun J : Ideal ℚ[X] => g ∈ J) (Ideal.span_singleton_generator A).symm).to_iff.trans
      Ideal.mem_span_singleton
  obtain ⟨g,w,t,a⟩ := o
  have b := (y g).mp a
  have r : f≠0 := by intro s;rw [s,zero_dvd_iff] at b;exact w b
  have m := (y _).mpr (multiple r ((natDegree_le_of_dvd b w).trans t)
    (fun i p j => (h i p j).imp fun _ e => ⟨e.1,(y _).mp e.2⟩))
  rwa [factor,mul_pow,map_mul,aeval_X_pow,map_pow,map_sub,aeval_X_pow,map_one] at m

#print axioms generalized
end
end SigmaRecurrencePure

/-! The difference of two unequal subset polynomials can be oriented to make a monic relation with coefficients zero or signed units. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

def mask (S : Finset ℕ) : ℤ[X] := ∑ i ∈ S,X^i

lemma read_mask (S : Finset ℕ) (i : ℕ) :
    (mask S).coeff i = if i∈S then 1 else 0 := by
  rw [mask,finsetSum_coeff]
  simp [coeff_X_pow]

lemma short_or_neg {P : ℤ[X]} (v : P≠0) (s : ∀ i : ℕ,|P.coeff i| ≤ 1) :
    Short P ∨ Short (-P) := by
  have h : |P.leadingCoeff| ≤ 1 := s _
  have t := leadingCoeff_ne_zero.mpr v
  rw [abs_le] at h
  by_cases k : P.leadingCoeff=1
  · exact Or.inl ⟨k,s⟩
  refine Or.inr ⟨?_,fun i => ?_⟩
  · rw [Monic,leadingCoeff_neg]
    omega
  rw [coeff_neg,abs_neg]
  exact s i

lemma choose_sign {S R : Finset ℕ} (t : S≠R) :
    Short (mask S-mask R) ∨ Short (-(mask S-mask R)) := by
  apply short_or_neg
  · intro e
    apply t
    ext i
    have m := congrArg (fun p : ℤ[X] => p.coeff i) (sub_eq_zero.mp e)
    simp only [read_mask] at m
    split_ifs at m <;> tauto
  intro i
  rw [coeff_sub,read_mask,read_mask]
  split_ifs <;> norm_num

#print axioms read_mask
#print axioms short_or_neg
#print axioms choose_sign
end
end SigmaRecurrencePure

/-! A collision of subset sums sampled at stride s produces a short polynomial relation in the operator raised to s. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

lemma stride_eval (T : Module.End ℚ V) (P : ℤ[X]) (s : ℕ) :
    aeval T (stride P s) = aeval (T^s) (P.map (algebraMap ℤ ℚ)) := by
  rw [stride,aeval_comp,aeval_X_pow]

lemma mask_eval (T : Module.End ℚ V) (s : ℕ) (S : Finset ℕ) (v : V) :
    aeval T (stride (mask S) s) v = ∑ i ∈ S,(T^(s*i)) v := by
  rw [stride_eval,mask,Polynomial.map_sum,_root_.map_sum,LinearMap.sum_apply]
  simp only [Polynomial.map_pow,Polynomial.map_X,aeval_X_pow,pow_mul]

lemma relation (T : Module.End ℚ V) (s : ℕ) {S R : Finset ℕ} (w : S≠R)
    (e : ∑ i ∈ S,(T^(s*i)) v = ∑ i ∈ R,(T^(s*i)) v) :
    ∃ P : ℤ[X],Short P ∧ aeval T (stride P s) v=0 := by
  rw [←mask_eval,←mask_eval] at e
  have r : aeval T (stride (mask S-mask R) s) v=0 := by
    rw [stride_eval,Polynomial.map_sub,_root_.map_sub,LinearMap.sub_apply,
      ←stride_eval,←stride_eval,e,sub_self]
  rcases choose_sign w with g|g
  · exact ⟨_,g,r⟩
  refine ⟨_,g,?_⟩
  rw [stride_eval,Polynomial.map_neg,_root_.map_neg,LinearMap.neg_apply,←stride_eval,r,neg_zero]

#print axioms stride_eval
#print axioms mask_eval
#print axioms relation
end
end SigmaRecurrencePure

/-! A bounded integer vector sequence has two equal subset sums as soon as the number of subsets beats the sum box. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}

lemma collision {B : ℕ} (f : ℕ → Fin d → ℕ) (b : ∀ i < m,∀ j,f i j ≤ B)
    (h : (m*B+1)^d < 2^m) :
    ∃ S : Finset ℕ,∃ R : Finset ℕ,S ⊆ range m ∧ R ⊆ range m ∧ S≠R ∧
      ∀ j,∑ i ∈ S,f i j=∑ i ∈ R,f i j := by
  let W := (range m).powerset
  have t (s : ↥W) : s.val ⊆ range m := mem_powerset.mp s.property
  let v : ↥W → (Fin d → Fin (m*B+1)) := fun s j =>
    ⟨∑ i ∈ s.val,f i j,by
      apply Nat.lt_succ_of_le
      apply (sum_le_sum (fun i g => b i (mem_range.mp (t s g)) j)).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (t s)).trans_eq (card_range _))⟩
  have k : Fintype.card (Fin d → Fin (m*B+1)) < Fintype.card ↥W := by
    simpa [W,Fintype.card_fun] using h
  obtain ⟨s,u,r,e⟩ := Fintype.exists_ne_map_eq_of_card_lt v k
  exact ⟨s.val,u.val,t s,t u,fun y => r (Subtype.ext y),
    fun j => congrArg Fin.val (congrFun e j)⟩

#print axioms collision
end
end SigmaRecurrencePure

/-! An orbit of a rational matrix in a small integer box has a fixed power of its difference operator annihilating the tail. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
abbrev Space (d : ℕ) := Fin d → ℚ
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

def Box (M : Module.End ℚ (Space d)) (x : Space d) (m B : ℕ) :=
  ∀ k < m,∀ j,∃ a : ℕ,a ≤ B ∧ ((M^k) x) j = (a:ℚ)

lemma Box.kill (b : Box M x (tests d*m) B)
    (h : (m*B+1)^d < 2^m) :
    (M^d * (M^period d-1)^d) x = 0 := by
  have o : Order d M x := by
    refine ⟨M.charpoly,M.charpoly_monic.ne_zero,?_,?_⟩
    · simp [LinearMap.charpoly_natDegree,Space]
    rw [LinearMap.aeval_self_charpoly,LinearMap.zero_apply]
  apply generalized o
  intro i p v
  have t (k : ℕ) (j : Fin d) :
      ∃ a : ℕ,k < m → a ≤ B ∧ ((M^(i*k)) x) j = (a:ℚ) := by
    by_cases e : k < m
    · obtain ⟨a,r⟩ := b (i*k) ((Nat.mul_lt_mul_of_pos_left e p).trans_le
        (Nat.mul_le_mul_right _ v)) j
      exact ⟨a,fun _ => r⟩
    exact ⟨0,fun w => (e w).elim⟩
  choose f g using t
  obtain ⟨S,R,u,w,y,e⟩ := collision f (fun k a j => (g k j a).1) h
  apply relation M i y
  funext j
  have z (A : Finset ℕ) (k : A ⊆ range m) :
      (∑ l ∈ A,(M^(i*l)) x) j = ((∑ l ∈ A,f l j:ℕ):ℚ) := by
    rw [Finset.sum_apply,Nat.cast_sum]
    exact sum_congr rfl (fun l d => (g l j (mem_range.mp (k d))).2)
  rw [z S u,z R w,e]

#print axioms Box.kill
end
end SigmaRecurrencePure

/-! Interpolate a truncated binomial expansion by rational polynomials of controlled degree. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

def expandAt (d : ℕ) (u : ℕ → ℚ) :=
  ∑ i ∈ range d, C (u i / (i.factorial:ℚ)) * descPochhammer ℚ i

lemma expand_degree (d : ℕ) (u : ℕ → ℚ) : (expandAt d u).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro i h
  exact natDegree_mul_le.trans (by simpa using (mem_range.mp h).le)

lemma expand_eval (d : ℕ) (u : ℕ → ℚ) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range d,u i * n.choose i := by
  rw [expandAt,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma truncate (u : ℕ → ℚ) (h : ∀ i ≥ d,u i=0) (n : ℕ) :
    (expandAt d u).eval (n:ℚ)=∑ i ∈ range (n+1),u i*n.choose i := by
  rw [expand_eval]
  rcases le_total d (n+1) with a|a
  · exact sum_subset (range_mono a) fun i _ v => by
      rw [h i (le_of_not_gt (mt mem_range.mpr v)),zero_mul]
  exact (sum_subset (range_mono a) fun i _ v => by
    have t : n < i := le_of_not_gt (mt mem_range.mpr v)
    rw [Nat.choose_eq_zero_of_lt t,Nat.cast_zero,mul_zero]).symm

#print axioms expand_degree
#print axioms expand_eval
#print axioms truncate
end
end SigmaRecurrencePure

/-! At each residue class the matrix orbit has a Newton expansion, truncated by the operator relation after a bounded initial segment. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

lemma expansion (T : Module.End ℚ (Space d)) (v : Space d) (n : ℕ) (j : Fin d) :
    ((T^n) v) j = ∑ i ∈ range (n+1),(((T-1)^i) v) j*n.choose i := by
  have p := (Commute.one_right (T-1)).add_pow n
  rw [sub_add_cancel] at p
  rw [p,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,Module.End.mul_apply,←nsmul_one,LinearMap.smul_apply,Module.End.one_apply,
    map_nsmul,Pi.smul_apply,nsmul_eq_mul,mul_comm]

lemma tail_zero (u : (M^d * (M^p-1)^d) x = 0) (h : d ≤ k) (w : d ≤ n) :
    ((M^p-1)^n) ((M^k) x) = 0 := by
  have c : Commute (M^p-1) M := ((Commute.refl M).pow_left p).sub_left (Commute.one_left M)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le w
  have t : ((M^p-1)^d) ((M^d) x)=0 := by
    rw [←Module.End.mul_apply,((c.pow_left d).pow_right d).eq,u]
  rw [add_comm d b,pow_add,Module.End.mul_apply,add_comm d l,pow_add,
    Module.End.mul_apply,←Module.End.mul_apply ((M^p-1)^d),((c.pow_left d).pow_right l).eq,
    Module.End.mul_apply,t,map_zero,map_zero]

#print axioms expansion
#print axioms tail_zero
end
end SigmaRecurrencePure

/-! The sequence on any fixed residue class past the initial d entries agrees with a rational polynomial of bounded degree. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}

lemma Box.progression (b : Box M x (tests d*m) B)
    (h : (m*B+1)^d < 2^m) (t : d ≤ k) (j : Fin d) :
    ∃ f : ℚ[X],f.natDegree ≤ d ∧ ∀ n : ℕ,f.eval (n:ℚ)=((M^(k+period d*n)) x) j := by
  let V := M^period d
  let y := (M^k) x
  let u (i : ℕ) := (((V-1)^i) y) j
  refine ⟨_,expand_degree d u,fun n => ?_⟩
  have z (i : ℕ) (g : d ≤ i) : u i=0 := by
    unfold u y V
    rw [tail_zero (b.kill h) t g]
    rfl
  rw [truncate u z,add_comm k,pow_add,pow_mul,Module.End.mul_apply]
  exact (expansion V y n j).symm

#print axioms Box.progression
end
end SigmaRecurrencePure

/-! Realize consecutive windows of a rational linear recurrence as an orbit of a companion operator. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}

def atStep (c : Fin (d+1) → ℚ) (a : ℕ → ℕ) (i : ℕ) :=
  (a (i+(d+1)) : ℚ)=∑ j,c j*(a (i+j.val):ℚ)

def Follows (c : Fin (d+1) → ℚ) (a : ℕ → ℕ) (L : ℕ) :=
  ∀ i < L,atStep c a i

def companion (c : Fin (d+1) → ℚ) : Module.End ℚ (Space (d+1)) where
  toFun x j := if h : j.val < d then x ⟨j.val+1,by omega⟩ else ∑ i,c i*x i
  map_add' x y := by
    funext j
    simp only [Pi.add_apply]
    split
    · rfl
    simp only [mul_add,sum_add_distrib]
  map_smul' r x := by
    funext j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    split
    · rfl
    simp only [mul_sum,mul_left_comm r]

def block (d : ℕ) (a : ℕ → ℕ) (n : ℕ) : Space (d+1) := fun j => a (n+j.val)

lemma Follows.orbit (h : Follows c a L) (t : k ≤ L) :
    ((companion c)^k) (block d a 0)=block d a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih (by omega)]
    funext j
    change (if w : j.val < d then block d a k ⟨j.val+1,by omega⟩ else
      ∑ i,c i*block d a k i) = _
    split
    · simp only [block,show k+1+j.val=k+(j.val+1) by omega]
    next v =>
      have e : k+1+j.val=k+(d+1) := by omega
      simp only [block,e]
      exact (h k t).symm

#print axioms Follows.orbit
end
end SigmaRecurrencePure

/-! Any scalar sequence of sufficiently many bounded nonnegative integers satisfying a rational linear recurrence agrees on the tail with a quasipolynomial of fixed period. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}

lemma Follows.box (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B) (t : n ≤ L) :
    Box (companion c) (block d a 0) n B := by
  intro i g j
  refine ⟨_,b (i+j.val) (by omega),?_⟩
  rw [h.orbit (g.le.trans t)]
  rfl

theorem Follows.pieces (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B)
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m) (k : ℕ) (t : d+1 ≤ k) :
    ∃ f : ℚ[X],f.natDegree ≤ d+1 ∧ ∀ i : ℕ,k+period (d+1)*i ≤ L →
      f.eval (i:ℚ) = (a (k+period (d+1)*i):ℚ) := by
  obtain ⟨f,r,e⟩ := (h.box b u).progression v t 0
  refine ⟨f,r,fun i s => ?_⟩
  rw [e,h.orbit s]
  simp [block]

#print axioms Follows.box
#print axioms Follows.pieces
end
end SigmaRecurrencePure

/-! Sampling sufficiently many consecutive integers certifies a polynomial identity of the degree needed for a whole transition. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma identify (t : F.natDegree ≤ 3*d) (w : G.natDegree ≤ 3*d)
    (h : ∀ n : ℕ,n ≤ 3*d → F.eval (n:ℚ) = G.eval (n:ℚ)) : F=G := by
  apply eq_of_natDegree_lt_card_of_eval_eq F G (f:=fun i : Fin (3*d+1) => (i.val:ℚ))
  · exact Nat.cast_injective.comp Fin.val_injective
  · exact fun i => h _ (Nat.le_of_lt_succ i.isLt)
  simpa using max_le t w

lemma state_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    (state F G).natDegree ≤ 3*d := by
  unfold state
  apply natDegree_mul_le.trans
  rw [natDegree_pow]
  omega

lemma output_cost (g : F.natDegree ≤ d) (w : G.natDegree ≤ d) :
    ((F+1)*phi G).natDegree ≤ 3*d := by
  apply natDegree_mul_le.trans
  have t : (F+1).natDegree ≤ d := natDegree_add_le_of_degree_le g (by simp)
  have y : (phi G).natDegree ≤ 2*d := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    exact natDegree_add_le_of_degree_le (by rw [natDegree_pow]; omega) (by omega)
  omega

#print axioms identify
#print axioms state_cost
#print axioms output_cost
end
end SigmaRecurrencePure

/-! Collect the residue classes of one coordinate on a common bounded square of parameters. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

def horizon (k d p : ℕ) := k+p+p*(p+3*d+1)

structure Table (d p k : ℕ) (a : ℕ → ℕ) (A : ℕ → ℚ[X]) : Prop where
  low : ∀ i,(A i).natDegree ≤ d
  value : ∀ i ≤ p,∀ n ≤ p+3*d+1,(A i).eval (n:ℚ)=a (k+i+p*n)

lemma Follows.table (h : Follows c a L) (b : ∀ i ≤ L+d,a i ≤ B)
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m)
    (t : horizon (d+1) (d+1) (period (d+1)) ≤ L) :
    ∃ A,Table (d+1) (period (d+1)) (d+1) a A := by
  choose A j w using fun i => h.pieces b u v (d+1+i) (Nat.le_add_right _ _)
  refine ⟨A,j,fun i a n r => w i n (le_trans ?_ t)⟩
  exact Nat.add_le_add (Nat.add_le_add_left a _) (Nat.mul_le_mul_left _ r)

lemma Table.big (h : Table d p k a A)
    (s : ∀ i ≤ horizon k d p,(a i).Prime ∧ p+1<a i)
    (t : i ≤ p) : Large p (A i) := by
  intro n r
  have e : k+i+p*n ≤ horizon k d p :=
    Nat.add_le_add (Nat.add_le_add_left t _) (Nat.mul_le_mul_left _ (by omega))
  exact ⟨_,(s _ e).1,(s _ e).2,h.value i t n (by omega)⟩

#print axioms Follows.table
#print axioms Table.big
end
end SigmaRecurrencePure

/-! The recurrence tables satisfy the transition as an identity, with translation by one after a full period. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma Table.state_eval (u : Table d p k a A) (v : Table d p k q Q) (b : i ≤ p)
    (c : n ≤ p+3*d+1) :
    (state (A i) (Q i)).eval (n:ℚ)=(a (k+i+p*n)*q (k+i+p*n)^2:ℕ) := by
  rw [state,eval_mul,eval_pow,u.value i b n c,v.value i b n c,Nat.cast_mul,Nat.cast_pow]

lemma Table.back (u : Table d p k a A) (v : Table d p k q Q) :
    state (A p) (Q p) = taylor 1 (state (A 0) (Q 0)) := by
  apply identify (state_cost (u.low _) (v.low _))
    (by rw [natDegree_taylor];exact state_cost (u.low _) (v.low _))
  intro n e
  rw [u.state_eval v le_rfl (by omega),taylor_eval,←Nat.cast_succ,
    u.state_eval v (Nat.zero_le _) (by omega),Nat.mul_succ,show k+p+p*n=k+0+(p*n+p) by omega]

lemma Table.rule (u : Table d p k a A) (v : Table d p k q Q)
    (s : ∀ j < horizon k d p,a (j+1)*q (j+1)^2+1=(a j+1)*(q j^2+q j+1)) (b : i < p) :
    state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i) := by
  apply identify (natDegree_add_le_of_degree_le (state_cost (u.low _) (v.low _)) (by simp))
    (output_cost (u.low _) (v.low _))
  intro n e
  have h : k+i+p*n < horizon k d p :=
    Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left b _) (Nat.mul_le_mul_left _ (by omega))
  rw [eval_add,eval_one,u.state_eval v b (by omega),eval_mul,eval_add,eval_one,phi,
    eval_add,eval_add,eval_pow,eval_one,u.value i b.le n (by omega),v.value i b.le n (by omega),
    show k+(i+1)+p*n=k+i+p*n+1 by omega]
  exact_mod_cast s _ h

#print axioms Table.state_eval
#print axioms Table.back
#print axioms Table.rule
end
end SigmaRecurrencePure

/-! Positive large prime samples and the phase identities already force the initial state polynomial to be nonconstant. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

lemma active {p : ℕ} (t : 0 < p)
    (h : ∀ i < p,Large p (A i) ∧ Large p (Q i))
    (s : ∀ i < p,state (A (i+1)) (Q (i+1))+1=(A i+1)*phi (Q i))
    (w : state (A p) (Q p)=taylor 1 (state (A 0) (Q 0))) :
    0 < (state (A 0) (Q 0)).natDegree := by
  let x i := (state (A i) (Q i)).eval 0
  have e (i : ℕ) (b : i < p) : x i < x (i+1) := by
    have z := congrArg (fun g : ℚ[X] => g.eval 0) (s i b)
    change (state _ _+1).eval 0=(_*phi _).eval 0 at z
    rw [eval_add,eval_one,eval_mul,eval_add,eval_one,phi,eval_add,eval_add,eval_one,eval_pow] at z
    have a := (h i b).1.positive
    have q := (h i b).2.positive
    change (state _ _).eval 0 < (state _ _).eval 0
    conv_lhs => rw [state,eval_mul,eval_pow]
    nlinarith [mul_pos (zero_lt_one.trans a) (zero_lt_one.trans q)]
  have m : ∀ i,0 < i → i ≤ p → x 0 < x i := by
    intro i b
    induction i with
    | zero => omega
    | succ i ih =>
      intro k
      by_cases v : i=0
      · subst i;exact e _ k
      exact (ih (by omega) (by omega)).trans (e i k)
  have z := m p t le_rfl
  by_contra! g
  obtain ⟨b,k⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero g)
  unfold x at z
  rw [w,←k,taylor_eval,eval_C,eval_C] at z
  exact lt_irrefl _ z

#print axioms active
end
end SigmaRecurrencePure

/-! Two linear recurrences with rational coefficients cannot generate a sufficiently long prime chain in a sufficiently small box. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

def need (d : ℕ) := horizon d d (period d)

theorem reject {b : Fin (d+1) → ℚ} (r : Follows c a L) (t : Follows b q L)
    (z : ∀ i ≤ L+d,a i ≤ B ∧ q i ≤ B)
    (p : ∀ i ≤ L,(a i).Prime ∧ (q i).Prime ∧
      period (d+1)+1 < a i ∧ period (d+1)+1 < q i)
    (s : ∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))
    (u : tests (d+1)*m ≤ L) (v : (m*B+1)^(d+1)<2^m) (g : need (d+1) ≤ L) :
    False := by
  obtain ⟨A,h⟩ := r.table (fun j l => (z j l).1) u v g
  obtain ⟨Q,y⟩ := t.table (fun j l => (z j l).2) u v g
  have e : 0 < period (d+1) := Nat.factorial_pos _
  have c (i : ℕ) (l : i < period (d+1)) : Large (period (d+1)) (A i) ∧
      Large (period (d+1)) (Q i) :=
    ⟨h.big (fun i w => ⟨(p i (w.trans g)).1,(p i (w.trans g)).2.2.1⟩) l.le,
      y.big (fun i w => ⟨(p i (w.trans g)).2.1,(p i (w.trans g)).2.2.2⟩) l.le⟩
  have f := fun j w => h.rule y (fun i r => s i (r.trans_le g)) (i:=j) w
  exact SigmaTranslatedPrimePure.impossible ⟨e,c,f,h.back y,active e c f (h.back y)⟩

#print axioms reject
end
end SigmaRecurrencePure

/-! A logarithmic number of tested shifts suffices for the subset sum argument. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

open Filter

lemma log_small (h : ℕ) :
    ∃ D : ℕ, ∀ N ≥ D, (Nat.log 2 N + 1)^h ≤ N := by
  have t := tendsto_pow_const_div_const_pow_of_one_lt (2*h) (by norm_num : (1:ℝ) < 2)
  obtain ⟨d,e⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨2^(d+2),?_⟩
  intro N hn
  have hN := Nat.log_mono_right (b:=2) hn
  rw [Nat.log_pow (by decide)] at hN
  have a : Nat.log 2 N + 1 ≤ (Nat.log 2 N)^2 := by nlinarith
  apply (Nat.pow_le_pow_left a h).trans
  rw [←pow_mul]
  have p : 0 < N := lt_of_lt_of_le (by positivity) hn
  apply le_trans _ (Nat.pow_log_le_self 2 p.ne')
  have g : (Nat.log 2 N:ℝ)^(2*h)/2^(Nat.log 2 N) < 1 := e _ (by omega)
  have lt := (div_lt_one (by positivity)).mp g
  exact_mod_cast lt.le

#print axioms log_small

def width (d B : ℕ) := 2*d*(Nat.log 2 B+1)

lemma fit_width (d : ℕ) (p : 0 < d) :
    ∀ᶠ B : ℕ in Filter.atTop,(width d B*B+1)^d < 2^width d B := by
  obtain ⟨M,t⟩ := log_small 2
  filter_upwards [Filter.eventually_ge_atTop M,Filter.eventually_ge_atTop (2^(2*d))] with B h v
  have r := Nat.log_mono_right (b:=2) v
  rw [Nat.log_pow (by decide)] at r
  let n := Nat.log 2 B+1
  have m : width d B ≤ B := (Nat.mul_le_mul_right n
    (r.trans (Nat.le_succ _))).trans (by rw [←sq];exact t B h)
  have e : width d B*B+1 < (2^n)^2 := by
    have k : B+1 ≤ 2^n := Nat.lt_pow_succ_log_self (by decide : 1 < 2) B
    have b : 0 < B := lt_of_lt_of_le (by positivity) v
    exact lt_of_lt_of_le (by nlinarith : width d B*B+1 < (B+1)^2) (Nat.pow_le_pow_left k _)
  apply (Nat.pow_lt_pow_left e p.ne').trans_eq
  rw [←pow_mul,←pow_mul,show n*(2*d)=width d B by unfold width n;ring]

#print axioms fit_width
end
end SigmaRecurrencePure

/-! Bounded-order rational linear recurrences for the two prime coordinates last only logarithmically many transitions in the height bound. -/

namespace SigmaRecurrencePure
noncomputable section
open Finset Polynomial Module
open scoped Classical NNReal
variable {d p m n k r : ℕ} {z : ℂ} {f g : ℚ[X]} {P : ℤ[X]}
variable {V : Type} [AddCommGroup V] [Module ℚ V] {T : Module.End ℚ V} {v : V}
variable {B : ℕ} {M : Module.End ℚ (Space d)} {x : Space d}
variable {c : Fin (d+1) → ℚ} {L : ℕ} {a q : ℕ → ℕ}
open SigmaTranslatedPrimePure (state phi Large Cycle)
variable {F G : ℚ[X]} {A Q : ℕ → ℚ[X]} {i j : ℕ}

theorem logarithmic (d : ℕ) : ∃ C : ℕ,0 < C ∧ ∀ᶠ B : ℕ in Filter.atTop,
    ∀ (L : ℕ) (a q : ℕ → ℕ) (c b : Fin (d+1) → ℚ),
      (∀ i ≤ L+d,a i ≤ B ∧ q i ≤ B) →
      (∀ i ≤ L,(a i).Prime ∧ (q i).Prime ∧ C < a i ∧ C < q i) →
      (∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
      Follows c a L → Follows b q L → L < C*(Nat.log 2 B+1) := by
  let r := d+1
  let C := period r+1+tests r*(2*r)+need r
  refine ⟨C,by unfold C;omega,?_⟩
  filter_upwards [fit_width r (Nat.succ_pos d)] with B v
  intro L a q c b z h s u w
  by_contra! t
  have g : C ≤ L := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans t
  refine reject u w z ?_ s ?_ v ?_
  · intro i p
    obtain ⟨a,b,x,y⟩ := h i p
    have e : period (d+1)+1 ≤ C := by unfold C r;omega
    exact ⟨a,b,e.trans_lt x,e.trans_lt y⟩
  · rw [width,←mul_assoc]
    exact (Nat.mul_le_mul_right _ (show tests r*(2*r) ≤ C by unfold C;omega)).trans t
  exact (show need r ≤ C by unfold C;omega).trans g

#print axioms logarithmic
end
end SigmaRecurrencePure
