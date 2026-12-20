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

end
end SigmaRecurrencePure

/-! Shift modes on one-sided sequences and elementary difference identities. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}

def S (K : Type) [Field K] : Module.End K (ℕ → K) where
  toFun f n := f (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma jump (f : ℕ → K) (n : ℕ) : S K f n = f (n+1) := rfl

lemma jump_pow (f : ℕ → K) (n i : ℕ) : (S K ^ i) f n = f (n+i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,jump,ih,show n+1+i=n+i.succ by omega]

abbrev D (x : K) : Module.End K (ℕ → K) := S K - x • 1

lemma step (x : K) (f : ℕ → K) (n : ℕ) :
    D x f n = f (n+1)-x*f n := rfl

abbrev Space (x : K) := (S K).maxGenEigenspace x

lemma mem : f ∈ Space x ↔ ∃ i : ℕ,(D x ^ i) f = 0 := by
  rw [Space,mem_maxGenEigenspace]

lemma back (h : D x f ∈ Space x) : f ∈ Space x := by
  obtain ⟨i,p⟩ := mem.mp h
  exact mem.mpr ⟨i+1,by rw [pow_succ,Module.End.mul_apply,p]⟩

lemma shift (h : f ∈ Space x) : S K f ∈ Space x := by
  obtain ⟨i,p⟩ := mem.mp h
  have c : Commute (D x) (S K) := by
    change D x * S K = S K * D x
    ext u n
    simp only [Module.End.mul_apply,step,jump]
  exact mem.mpr ⟨i,by rw [← Module.End.mul_apply,(c.pow_left i).eq,Module.End.mul_apply,p,map_zero]⟩

lemma diff_mul (x y : K) (f g : ℕ → K) :
    D (x*y) (f*g) = D x f * S K g + x • (f * D y g) := by
  ext n
  simp only [step,Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,jump]
  ring

lemma mode_one : (1 : ℕ → K) ∈ Space (1:K) := by
  apply back
  rw [show D (1:K) 1 = 0 by ext n; simp [step]]
  exact Submodule.zero_mem _

end
end SigmaTone

/-! Finite sums of nonzero modes and multiplicative support bounds. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}

lemma mul_space' (e : (D x ^ i) f=0) (d : (D y ^ j) g=0) : f*g ∈ Space (x*y) := by
  induction i generalizing f j g with
  | zero => simp only [pow_zero, Module.End.one_apply] at e; simp [e]
  | succ i left =>
    induction j generalizing g with
    | zero => simp only [pow_zero, Module.End.one_apply] at d; simp [d]
    | succ j right =>
      apply back
      rw [diff_mul]
      refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (right ?_))
      · obtain ⟨k,p⟩ := mem.mp (shift (mem.mpr ⟨j+1,d⟩))
        exact left (by simpa only [pow_succ,Module.End.mul_apply] using e) p
      · simpa only [pow_succ,Module.End.mul_apply] using d

lemma mul_space (e : f ∈ Space x) (d : g ∈ Space y) : f*g ∈ Space (x*y) := by
  obtain ⟨_,h⟩ := mem.mp e
  obtain ⟨_,r⟩ := mem.mp d
  exact mul_space' h r

inductive Many (P : Kˣ → Prop) : (ℕ → K) → Prop where
  | zero : Many P 0
  | mode {x : Kˣ} {u : ℕ → K} (ok : P x) (h : u ∈ Space (x:K)) : Many P u
  | add {u v : ℕ → K} (l : Many P u) (r : Many P v) : Many P (u+v)

lemma Many.mono (h : Many P f) (z : ∀ a,P a → Q a) : Many Q f := by
  induction h with
  | zero => exact .zero
  | mode p d => exact .mode (z _ p) d
  | add _ _ l r => exact .add l r

lemma Many.smul (h : Many P f) (x : K) : Many P (x • f) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | mode p d => exact .mode p (Submodule.smul_mem _ _ d)
  | add _ _ l r => rw [smul_add]; exact .add l r

lemma Many.next (h : Many P f) : Many P (S K f) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | mode p d => exact .mode p (shift d)
  | add _ _ l r => rw [map_add]; exact .add l r

lemma Many.mul (h : Many P f) (z : Many Q g) (m : ∀ a b,P a → Q b → R (a*b)) :
    Many R (f*g) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | mode p d =>
    induction z with
    | zero => rw [mul_zero]; exact .zero
    | mode q e => exact .mode (m _ _ p q) (mul_space d e)
    | add _ _ l r => rw [mul_add]; exact .add l r
  | add _ _ l r => rw [add_mul]; exact .add l r

lemma Many.ever (h : Many P f) : Many (fun _ => True) f := h.mono fun _ _ => trivial

end
end SigmaTone

/-! A linear symbol which records the value of each generalized mode at its assigned weight. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra

def tag (w : Kˣ →* Γ) (x : K) := if h : x ≠ 0 then w (Units.mk0 x h) else 1

@[simp] lemma unit_tag (w : Kˣ →* Γ) (a : Kˣ) : tag w (a:K) = w a := by
  simp [tag,Units.ne_zero]

def paint (w : Kˣ →* Γ) (n : ℕ) : (ℕ → K) →ₗ[K] MonoidAlgebra K Γ :=
  (toModule K K (MonoidAlgebra K Γ) (fun x : K =>
    (MonoidAlgebra.lsingle (tag w x)).comp
      ((LinearMap.proj n).comp (Space x).subtype))).comp
        (DirectSum.coeLinearMap (Space (K:=K))).leftInverse

lemma paint_mode (w : Kˣ →* Γ) (n : ℕ) (h : f ∈ Space (a:K)) :
    paint w n f = MonoidAlgebra.single (w a) (f n) := by
  have t : LinearMap.ker (DirectSum.coeLinearMap (Space (K:=K))) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (independent_maxGenEigenspace (S K)).dfinsupp_lsum_injective
  let u := DirectSum.lof K K (fun z : K => Space z) (a:K) ⟨f,h⟩
  have e : DirectSum.coeLinearMap (Space (K:=K)) u = f :=
    DirectSum.coeLinearMap_of (Space (K:=K)) (a:K) ⟨f,h⟩
  unfold paint
  rw [LinearMap.comp_apply]
  conv_lhs =>
    arg 2
    rw [← e,LinearMap.leftInverse_apply_of_inj t]
  unfold u
  rw [DirectSum.toModule_lof,LinearMap.comp_apply,unit_tag]
  rfl

lemma paint_one (w : Kˣ →* Γ) (n : ℕ) : paint w n 1 = 1 := by
  rw [paint_mode w n (a:=1) mode_one,map_one]
  rfl

end
end SigmaTone

/-! Multiplication, translation and frequency projections for finite sums of modes. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra

def tone (w : Kˣ →* Γ) (c : Γ) (f : ℕ → K) : ℕ → K := fun i => (paint w i f).coeff c

@[simp] lemma tone_zero (w : Kˣ →* Γ) (c : Γ) : tone w c 0=0 := by
  ext i; simp [tone]

lemma tone_mode (w : Kˣ →* Γ) (c : Γ) (h : f ∈ Space (a:K)) :
    tone w c f = if w a=c then f else 0 := by
  ext i
  simp only [tone,paint_mode w i h,coeff_single,Finsupp.single_apply]
  split <;> rfl

lemma tone_add (w : Kˣ →* Γ) (c : Γ) (f g : ℕ → K) :
    tone w c (f+g)=tone w c f + tone w c g := by
  ext i; simp [tone]

lemma Many.group (h : Many P f) (w : Kˣ →* Γ) (c : Γ) :
    Many (fun x => P x ∧ w x=c) (tone w c f) := by
  induction h with
  | zero => rw [tone_zero]; exact .zero
  | mode p d =>
    rw [tone_mode w c d]
    split
    next e => exact .mode ⟨p,e⟩ d
    exact .zero
  | add _ _ l r => rw [tone_add]; exact .add l r

lemma Many.prod (h : Many P f) (z : Many Q g) (w : Kˣ →* Γ) (n : ℕ) :
    paint w n (f*g) = paint w n f * paint w n g := by
  induction h with
  | zero => simp
  | @mode a v p d =>
    induction z with
    | zero => simp
    | @mode b u q e =>
      rw [paint_mode w n d,paint_mode w n e,paint_mode w n (a:=a * b) (mul_space d e),
        map_mul,single_mul_single]
      rfl
    | add _ _ l r => rw [mul_add,map_add,l,r,map_add,mul_add]
  | add _ _ l r => rw [add_mul,map_add,l,r,map_add,add_mul]

lemma Many.jump (h : Many P f) (w : Kˣ →* Γ) (n : ℕ) :
    paint w n (S K f) = paint w (n+1) f := by
  induction h with
  | zero => simp
  | mode _ d => rw [paint_mode w n (shift d),paint_mode w _ d]; rfl
  | add _ _ l r => rw [map_add,map_add,l,r,map_add]

lemma Many.finite (h : Many P f) (w : Kˣ →* Γ) :
    ∃ s : Finset Γ,∀ i,(paint w i f).coeff.support ⊆ s := by
  induction h with
  | zero => exact ⟨∅,fun i => by simp⟩
  | @mode a u _ d =>
    refine ⟨{w a},fun i => ?_⟩
    rw [paint_mode w i d,coeff_single]
    exact Finsupp.support_single_subset
  | add _ _ l r =>
    obtain ⟨s,e⟩ := l
    obtain ⟨t,g⟩ := r
    exact ⟨s ∪ t,fun i => by
      rw [map_add,coeff_add]
      exact Finsupp.support_add.trans (Finset.union_subset_union (e i) (g i))⟩

end
end SigmaTone

/-! Upper bounds for supports in an ordered group algebra, including the coefficient on the boundary. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}

def Cap (u : MonoidAlgebra K Γ) (c : Γ) := ∀ z,u.coeff z ≠ 0 → z ≤ c

structure Lead (u : MonoidAlgebra K Γ) (c : Γ) : Prop where
  cap : Cap u c
  nz : u.coeff c ≠ 0

omit [CommGroup Γ] [IsOrderedMonoid Γ] in
lemma Cap.vanish (h : Cap u c) (p : c< d) : u.coeff d=0 :=
  of_not_not fun z => p.not_ge (h d z)

omit [CommGroup Γ] [IsOrderedMonoid Γ] in
lemma Cap.raise (h : Cap u c) (p : c ≤ d) : Cap u d :=
  fun z e => (h z e).trans p

omit [IsOrderedMonoid Γ] in
lemma Cap.one : Cap (1 : MonoidAlgebra K Γ) 1 := by
  intro z e
  by_contra l
  have h : (1:Γ) ≠ z := Ne.symm (ne_of_not_le l)
  change (MonoidAlgebra.single 1 (1:K)).coeff z ≠ 0 at e
  exact e (by simp [h])

omit [IsOrderedMonoid Γ] in
lemma Cap.add (h : Cap u c) (g : Cap v c) : Cap (u+v) c := by
  intro z e
  by_contra! l
  exact e (by rw [coeff_add,Finsupp.add_apply,h.vanish l,g.vanish l,add_zero])

omit [IsOrderedMonoid Γ] in
lemma Cap.sub (h : Cap u c) (g : Cap v c) : Cap (u-v) c := by
  intro z e
  by_contra! l
  exact e (by rw [coeff_sub,Finsupp.sub_apply,h.vanish l,g.vanish l,sub_zero])

lemma Cap.mul (h : Cap u c) (g : Cap v d) : Cap (u*v) (c*d) := by
  intro z hz
  by_contra! l
  apply hz
  rw [coeff_mul_apply_left,Finsupp.sum]
  refine sum_eq_zero fun i hi => ?_
  have e := h i (Finsupp.mem_support_iff.mp hi)
  have m : d< i⁻¹*z := lt_inv_mul_iff_mul_lt.mpr ((show i*d ≤ c*d by gcongr).trans_lt l)
  rw [g.vanish m,mul_zero]

lemma Cap.edge (h : Cap u c) (g : Cap v d) :
    (u*v).coeff (c*d)=u.coeff c*v.coeff d := by
  rw [coeff_mul_apply_left,Finsupp.sum,sum_eq_single c]
  · rw [inv_mul_cancel_left]
  · intro i hi ne
    have e := lt_of_le_of_ne (h i (Finsupp.mem_support_iff.mp hi)) ne
    have m : d< i⁻¹*(c*d) := lt_inv_mul_iff_mul_lt.mpr (by gcongr)
    rw [g.vanish m,mul_zero]
  · intro l
    rw [Finsupp.notMem_support_iff.mp l,zero_mul]

lemma Lead.mul (h : Lead u c) (g : Lead v d) : Lead (u*v) (c*d) :=
  ⟨h.cap.mul g.cap,by rw [h.cap.edge g.cap];exact mul_ne_zero h.nz g.nz⟩

omit [CommGroup Γ] [IsOrderedMonoid Γ] in
lemma Lead.unique (h : Lead u c) (g : Lead u d) : c=d :=
  le_antisymm (g.cap c h.nz) (h.cap d g.nz)

end
end SigmaTone

/-! Annihilation by linear factors, without an explicit polynomial basis. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}

inductive Kill (P : Kˣ → Prop) : (ℕ → K) → Prop where
  | zero : Kill P 0
  | down {a : Kˣ} {f : ℕ → K} (h : P a) (u : Kill P (D (a:K) f)) : Kill P f

lemma swap (x y : K) (f : ℕ → K) : D x (D y f)=D y (D x f) := by
  ext i; simp only [step];ring

lemma Kill.diff (h : Kill P f) (x : K) : Kill P (D x f) := by
  induction h with
  | zero => rw [map_zero];exact .zero
  | @down a u p _ r => exact .down p (by rw [swap];exact r)

lemma Kill.add (h : Kill P f) (z : Kill P g) : Kill P (f+g) := by
  induction h generalizing g with
  | zero => rw [zero_add];exact z
  | down p _ r => exact .down p (by rw [map_add];exact r (z.diff _))

lemma kill_power (p : P a) (h : (D (a:K)^i) f=0) : Kill P f := by
  induction i generalizing f with
  | zero => rw [pow_zero,Module.End.one_apply] at h;rw [h]; exact .zero
  | succ i r => exact .down p (r (by simpa only [pow_succ,Module.End.mul_apply] using h))

lemma Many.kill (h : Many P f) : Kill P f := by
  induction h with
  | zero => exact .zero
  | mode p h => obtain ⟨_,e⟩ := mem.mp h; exact kill_power p e
  | add _ _ l r => exact l.add r

lemma Kill.ends (h : Kill P f) (e : ∀ᶠ n in Filter.atTop,f n=0) : f=0 := by
  induction h with
  | zero => rfl
  | @down a f p _ r =>
    obtain ⟨N,u⟩ := Filter.eventually_atTop.1 e
    have d := r (Filter.eventually_atTop.2 ⟨N,fun i z => by
      rw [step,u _ (by omega),u _ z,mul_zero,sub_zero]⟩)
    ext i
    suffices ∀ k : ℕ,N≤ i+k → f i=0 from this N (by omega)
    intro k
    induction k generalizing i with
    | zero => simp only [add_zero];exact u i
    | succ k ih =>
      intro t
      have v := congrFun d i
      rw [step,ih (i+1) (by omega),zero_sub,Pi.zero_apply,neg_eq_zero] at v
      exact (mul_eq_zero.mp v).resolve_left a.ne_zero

lemma Many.pair (h : Many P f) (Q : Kˣ → Prop) :
    ∃ g r,Many (fun a => P a ∧ Q a) g ∧ Many (fun a => P a ∧ ¬Q a) r ∧ f=g+r := by
  induction h with
  | zero => exact ⟨_,_,.zero,.zero,(zero_add _).symm⟩
  | @mode a u p d =>
    by_cases q : Q a
    · exact ⟨_,_,.mode ⟨p,q⟩ d,.zero,(add_zero _).symm⟩
    exact ⟨_,_,.zero,.mode ⟨p,q⟩ d,(zero_add _).symm⟩
  | add _ _ l r =>
    obtain ⟨g,t,h,i,e⟩ := l
    obtain ⟨s,u,j,k,d⟩ := r
    exact ⟨_,_,.add h j,.add i k,by rw [e,d];abel⟩

end
end SigmaTone

/-! A separation bound for the unit part of a recurrence over an arbitrary valued field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {v : Valuation K Λ} {m : Λ}

def radius (v : Valuation K Λ) (x : K) : Λ := max 1 (v x)

lemma rad_pos (v : Valuation K Λ) (x : K) : 0< radius v x :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

lemma rad_ge (v : Valuation K Λ) (x : K) (m : Λ) : m ≤ radius v x*m :=
  by simpa using mul_le_mul_of_nonneg_right (show (1:Λ) ≤ radius v x from le_max_left _ _) (show (0:Λ) ≤ m from zero_le)

lemma unit_diff (h : v x=1) (z : v y ≠ 1) : v (x-y)=radius v y := by
  rcases lt_or_gt_of_ne z with t|t
  · rw [v.map_sub_eq_of_lt_left (t.trans_eq h.symm),radius,max_eq_left t.le,h]
  rw [v.map_sub_eq_of_lt_right (h.trans_lt t),radius,max_eq_right t.le]

lemma bd_diff (h : ∀ n,v (f n) ≤ m) (x : K) :
    ∀ n,v (D x f n) ≤ radius v x*m := by
  intro n
  rw [step]
  refine (v.map_sub _ _).trans (max_le ((h _).trans (rad_ge v x m)) ?_)
  rw [v.map_mul]
  exact mul_le_mul (le_max_right _ _) (h _) zero_le zero_le

lemma bd_unit (h : ∀ n,v (f n) ≤ m) (p : v x=1) : ∀ n,v (D x f n) ≤ m := by
  simpa only [radius,p,max_self,one_mul] using bd_diff h x

lemma Kill.invert (h : Kill (fun a => v (a:K)=1) f) (z : v y≠1)
    (e : ∀ n,v (D y f n) ≤ radius v y*m) : ∀ n,v (f n) ≤ m := by
  induction h with
  | zero => intro n;rw [Pi.zero_apply,map_zero];exact zero_le
  | @down a f p _ r =>
    have d := r (by rw [swap];exact bd_unit e p)
    intro n
    apply (mul_le_mul_iff_right₀ (rad_pos v y)).mp
    conv_lhs => rw [← unit_diff p z,← v.map_mul,
      show ((a:K)-y)*f n=D y f n-D (a:K) f n by simp only [step];ring]
    exact (v.map_sub _ _).trans (max_le (e _) ((d _).trans (rad_ge v y m)))

lemma Kill.split (h : Kill (fun a => v (a:K)=1) f) (z : Kill (fun a => v (a:K)≠1) g)
    (e : ∀ n,v (f n+g n) ≤ m) : ∀ n,v (f n) ≤ m := by
  induction z generalizing f m with
  | zero => simpa only [Pi.zero_apply,add_zero] using e
  | @down a g p _ r =>
    apply h.invert p
    apply r (h.diff _)
    have u := bd_diff (f:=f+g) (v:=v) (m:=m) e (a:K)
    rw [map_add] at u
    exact u

end
end SigmaTone

/-! Keeping or dropping modes by a predicate, and eventual vanishing of a weight component. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra

lemma Many.yes (h : Many P f) (e : ∀ a,P a → w a=c) :
    tone w c f = f := by
  induction h with
  | zero => rw [tone_zero]
  | mode p d => rw [tone_mode w c d];simp [e _ p]
  | add _ _ l r => rw [tone_add,l,r]

lemma Many.no (h : Many P f) (e : ∀ a,P a → w a ≠ c) :
    tone w c f = 0 := by
  induction h with
  | zero => rw [tone_zero]
  | mode p d => rw [tone_mode w c d];simp [e _ p]
  | add _ _ l r => rw [tone_add,l,r,add_zero]

lemma Many.omit (h : Many P f) (w : Kˣ →* Γ) (c : Γ) :
    Many (fun a => P a ∧ w a≠c) (f-tone w c f) := by
  obtain ⟨g,r,u,v,e⟩ := h.pair (fun a => w a=c)
  rw [e,tone_add,u.yes (fun _ t => t.2),v.no (fun _ t => t.2),add_zero,add_sub_cancel_left]
  exact v

lemma Many.gone (h : Many P f) (w : Kˣ →* Γ) (c : Γ)
    (e : ∀ᶠ n in Filter.atTop,(paint w n f).coeff c = 0) : tone w c f=0 :=
  (h.group w c).kill.ends e

lemma Many.recover (h : Many P f) (w : Kˣ →* Γ) (n : ℕ) :
    (paint w n f).coeff.sum (fun _ y => y) = f n := by
  induction h with
  | zero => simp
  | mode _ d => rw [paint_mode w n d,coeff_single,Finsupp.sum_single_index (by rfl)]
  | add _ _ l r =>
    rw [map_add,coeff_add,Finsupp.sum_add_index' (by intros; rfl) (by intros; rfl),l,r]
    rfl

lemma Many.cut (h : Many P f) (w : Kˣ →* Γ) (Q : Γ → Prop)
    (e : ∀ c,¬Q c → ∀ᶠ n in Filter.atTop,(paint w n f).coeff c=0) :
    Many (fun a => P a ∧ Q (w a)) f := by
  obtain ⟨g,r,s,t,d⟩ := h.pair (fun a => Q (w a))
  have b : ∀ c,tone w c r=0 := by
    intro c
    by_cases u : Q c
    · exact t.no fun a z v => z.2 (v.symm ▸ u)
    have m := h.gone w c (e c u)
    rw [d,tone_add,s.no (w:=w) (c:=c) (fun a z v => u (v ▸ z.2)),zero_add] at m
    exact m
  suffices r=0 by rw [d,this,add_zero];exact s
  ext i
  have p : (paint w i r).coeff=0 := by ext c; exact congrFun (b c) i
  rw [← t.recover w i,p,Finsupp.sum_zero_index]
  rfl

end
end SigmaTone

/-! Non-unit frequencies in a bounded sequence eventually contribute strictly less than the bound. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {v : Valuation K Λ} {m : Λ}

lemma Kill.smaller (h : Kill (fun a => v (a:K) ≠ 1) f) (e : ∀ n,v (f n) ≤ m)
    (p : 0< m) : ∀ᶠ n in atTop, v (f n)< m := by
  induction h generalizing m with
  | zero => exact Eventually.of_forall fun i => by simpa using p
  | @down a f h _ r =>
    have t := r (bd_diff e (a:K)) (mul_pos (rad_pos _ _) p)
    obtain ⟨N,u⟩ := eventually_atTop.1 t
    refine eventually_atTop.2 ⟨N+1,fun i d => ?_⟩
    rcases lt_or_gt_of_ne h with b|b
    · obtain _|i := i
      · omega
      have k := u i (by omega)
      rw [radius,max_eq_left b.le,one_mul] at k
      conv_lhs => rw [show f (i+1)=D (a:K) f i+(a:K)*f i by rw [step,sub_add_cancel]]
      apply (v.map_add _ _).trans_lt (max_lt k ?_)
      rw [v.map_mul]
      exact (mul_le_mul_of_nonneg_left (e i) zero_le).trans_lt (mul_lt_of_lt_one_left p b)
    have k := u i (by omega)
    rw [radius,max_eq_right b.le] at k
    apply (mul_lt_mul_iff_right₀ (zero_lt_one.trans b)).mp
    conv_lhs => rw [←v.map_mul,
      show (a:K)*f i=f (i+1)-D (a:K) f i by rw [step,sub_sub_cancel]]
    apply (v.map_sub _ _).trans_lt (max_lt _ k)
    exact (e _).trans_lt (lt_mul_of_one_lt_left p b)

lemma Kill.keep (h : Kill (fun a => v (a:K)=1) f) (z : Kill (fun a => v (a:K)≠1) g)
    (e : ∀ n,v (f n+g n)=1) : ∀ᶠ n in atTop,v (f n)=1 := by
  have i := h.split z fun n => (e n).le
  have d : ∀ n,v (g n) ≤ 1 := by
    intro n
    conv_lhs => rw [← add_sub_cancel_left (f n) (g n)]
    exact (v.map_sub _ _).trans (max_le (e n).le (i n))
  filter_upwards [z.smaller d zero_lt_one] with n hn
  have t := v.map_sub_eq_of_lt_left (hn.trans_eq (e n).symm)
  rw [add_sub_cancel_right,e] at t
  exact t

end
end SigmaTone

/-! Two obstructions for a tail without zeros, using valued differences. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {v : Valuation K Λ} {m : Λ}

def Flat (v : Valuation K Λ) (f : ℕ → K) :=
  ∀ᶠ n in atTop,v (f (n+1)-f n)< v (f n)

def Falls (v : Valuation K Λ) (f : ℕ → K) :=
  ∀ᶠ n in atTop,f n ≠ 0 ∧ v (f (n+1)) ≤ v (f n)

lemma Flat.pres (h : Flat v f) (p : v (1-x)=1) (q : v x ≤ 1) : Flat v (D x f) := by
  unfold Flat at *
  filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with n e d
  have t := v.map_eq_of_sub_lt e
  have r : v (D x f n)=v (f n) := by
    have s : D x f n-(1-x)*f n=f (n+1)-f n := by rw [step];ring
    have j := v.map_eq_of_sub_lt (x:=(1-x)*f n) (y:=D x f n)
      (by rw [s,v.map_mul,p,one_mul];exact e)
    rwa [v.map_mul,p,one_mul] at j
  rw [r,show D x f (n+1)-D x f n=(f (n+1+1)-f (n+1))-x*(f (n+1)-f n) by
    simp only [step];ring]
  apply (v.map_sub _ _).trans_lt
  refine max_lt (d.trans_eq t) ?_
  rw [v.map_mul]
  have w := mul_le_mul_of_nonneg_right q (show 0 ≤ v (f (n+1)-f n) from zero_le)
  rw [one_mul] at w
  exact w.trans_lt e

lemma Falls.pres (h : Falls v f) (p : 1< v x) : Falls v (D x f) := by
  unfold Falls at *
  filter_upwards [h,(tendsto_add_atTop_nat 1).eventually h] with n e d
  have y : 0< v (f n) := lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero v).mpr e.1))
  have i := e.2.trans_lt (lt_mul_of_one_lt_left y p)
  rw [←v.map_mul] at i
  have m : v (D x f n) = v x*v (f n) := by rw [step,v.map_sub_eq_of_lt_right i,v.map_mul]
  refine ⟨fun t => ?_,?_⟩
  · rw [t,map_zero] at m
    exact (mul_pos (zero_lt_one.trans p) y).ne m
  rw [m,step]
  apply (v.map_sub _ _).trans
  rw [v.map_mul]
  exact max_le (d.2.trans (by rw [←v.map_mul];exact i.le)) (mul_le_mul_of_nonneg_left e.2 zero_le)

lemma Kill.not_flat (h : Kill (fun a => v (1-(a:K))=1 ∧ v (a:K) ≤ 1) f) : ¬ Flat v f := by
  induction h with
  | zero => intro t;obtain ⟨n,r⟩ := t.exists;simp at r
  | down p _ r => exact fun t => r (t.pres p.1 p.2)

lemma Kill.not_falls (h : Kill (fun a => 1< v (a:K)) f) : ¬ Falls v f := by
  induction h with
  | zero => intro t;obtain ⟨n,r⟩ := t.exists;exact r.1 rfl
  | down p _ r => exact fun t => r (t.pres p)

end
end SigmaTone

/-! Leading terms in the state and its increment in the ordered group algebra. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}

def raw {R : Type} [Ring R] (u v : R) := (u+1)*(v^2+v+1)-1

lemma rest (h : Cap v d) (z : 1 ≤ d) : Cap (v^2+v+1) (d^2) := by
  have t : d ≤ d^2 := by simpa [sq] using (show d*1 ≤ d*d by gcongr)
  simp only [sq] at t ⊢
  exact ((h.mul h).add (h.raise t)).add (Cap.one.raise (z.trans t))

lemma ceiling (h : Cap u c) (z : 1 ≤ c) (j : Cap v d) (y : 1 ≤ d) :
    Cap (raw u v) (c*d^2) := by
  have t : 1 ≤ c*d^2 := by
    simpa using (show 1*1^2 ≤ c*d^2 by gcongr)
  exact (((h.add (Cap.one.raise z)).mul (rest j y))).sub (Cap.one.raise t)

lemma square_edge (h : Cap v d) : (v^2).coeff (d^2) = (v.coeff d)^2 := by
  simp only [sq,h.edge h]

lemma rest_edge (h : Cap v d) (z : 1 ≤ d) :
    (v^2+v+1).coeff (d^2) =
    (v.coeff d)^2 + (if d=1 then v.coeff d+1 else 0) := by
  rw [coeff_add,Finsupp.add_apply,coeff_add,Finsupp.add_apply,square_edge h]
  rcases z.eq_or_lt with r|r
  · subst d
    simp [add_assoc]
  have t : d< d^2 := by simpa [sq] using (show d*1< d*d by gcongr)
  rw [h.vanish t,Cap.one.vanish (r.trans t)]
  simp [r.ne']

lemma raw_edge (h : Cap u c) (z : 1 ≤ c) (j : Cap v d) (y : 1 ≤ d)
    (t : 1< c*d^2) :
    (raw u v).coeff (c*d^2) =
      (u.coeff c + (if c=1 then 1 else 0)) *
      ((v.coeff d)^2 + (if d=1 then v.coeff d+1 else 0)) := by
  rw [raw,coeff_sub,Finsupp.sub_apply,Cap.one.vanish t,sub_zero,
    (h.add (Cap.one.raise z)).edge (rest j y),rest_edge j y,coeff_add,Finsupp.add_apply]
  rcases z.eq_or_lt with r|r
  · subst c;simp
  rw [Cap.one.vanish r]
  simp [r.ne']

lemma state_edge (h : Cap u c) (j : Cap v d) :
    (u*v^2).coeff (c*d^2)=u.coeff c*(v.coeff d)^2 := by
  simp only [sq,h.edge (j.mul j),j.edge j]

lemma state_lead (h : Lead u c) (j : Lead v d) : Lead (u*v^2) (c*d^2) := by
  simpa only [sq] using h.mul (j.mul j)

end
end SigmaTone

/-! Two valuation estimates for the leading coefficient, allowing either coordinate at weight one. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} 
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {v : Valuation K Λ} {m : Λ}

lemma coef_unit (P Q : Prop) [Decidable P] [Decidable Q]
    (h : P → v x=1) (g : Q → v y=1) :
    v ((x + (if P then 1 else 0)) * (y^2 + (if Q then y+1 else 0))) ≤ v (x*y^2) := by
  rw [v.map_mul,v.map_mul]
  apply mul_le_mul _ _ zero_le zero_le
  · split
    next p => exact (v.map_add _ _).trans (max_le le_rfl (by rw [map_one,h p]))
    rw [add_zero]
  split
  next q =>
    have t : v (y^2)=1 := by rw [map_pow,g q,one_pow]
    apply (v.map_add _ _).trans
    exact max_le le_rfl ((v.map_add _ _).trans (by rw [g q,map_one,t,max_self]))
  rw [add_zero]

lemma close_mul {u t : K} (h : v (u-x)< v x) (z : v (t-y)< v y) :
    v (u*t-x*y)< v (x*y) := by
  have hx : 0 < v x := lt_of_le_of_lt zero_le h
  have hy : 0 < v y := lt_of_le_of_lt zero_le z
  rw [v.map_mul,show u*t-x*y=(u-x)*t+x*(t-y) by ring]
  apply (v.map_add _ _).trans_lt
  rw [v.map_mul,v.map_mul,v.map_eq_of_sub_lt z]
  exact max_lt (mul_lt_mul_of_pos_right h hy) (mul_lt_mul_of_pos_left z hx)

lemma coef_flat (nx : x≠0) (ny : y≠0) (P Q : Prop) [Decidable P] [Decidable Q]
    (h : P → 1< v x) (g : Q → 1< v y) :
    v ((x + (if P then 1 else 0)) * (y^2 + (if Q then y+1 else 0)) - x*y^2) < v (x*y^2) := by
  apply close_mul
  · rw [add_sub_cancel_left]
    split
    next p => rw [map_one];exact h p
    rw [map_zero]
    exact lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero v).mpr nx))
  rw [add_sub_cancel_left]
  split
  next q =>
    apply (v.map_add _ _).trans_lt
    rw [map_one,max_eq_left (g q).le,map_pow,sq]
    exact lt_mul_of_one_lt_right (zero_lt_one.trans (g q)) (g q)
  rw [map_zero]
  exact lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero v).mpr (pow_ne_zero _ ny)))

end
end SigmaTone

/-! The recurrence in the group algebra and monotonicity of its largest exponent. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}
open Filter
variable {H : K → Prop} {X : ℕ → K}

def Links (f g : ℕ → K) :=
  ∀ i,f (i+1)*g (i+1)^2+1=(f i+1)*(g i^2+g i+1)

def Rich (w : Kˣ →* Γ) (H : K → Prop) (f : ℕ → K) (n : ℕ) :=
  ∃ c, 1≤ c ∧ Lead (paint w n f) c ∧ (c=1 → H ((paint w n f).coeff c))

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
lemma Many.slot (h : Many P f) (t : Many P g) (w : Kˣ →* Γ) (n : ℕ) :
    paint w n (f*g^2) = paint w n f * paint w n g ^ 2 := by
  have a := t.mul t (R:=fun _ => True) (fun _ _ _ _ => trivial)
  simp only [sq,h.prod a,t.prod t]

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
lemma Links.push (l : Links f g) (h : Many P f) (t : Many P g) (w : Kˣ →* Γ) (n : ℕ) :
    paint w (n+1) (f*g^2) = raw (paint w n f) (paint w n g) := by
  have j : S K (f*g^2)=raw f g := by
    ext i
    simp only [jump,raw,Pi.mul_apply, Pi.pow_apply,Pi.add_apply,Pi.one_apply,Pi.sub_apply]
    exact eq_sub_of_add_eq (l i)
  have m : Many (fun _ => True) (1 : ℕ → K) := .mode (x:=1) trivial mode_one
  have z := t.mul t (R:=fun _ => True) (fun _ _ _ _ => trivial)
  have y : Many (fun _ => True) (f*g^2) := by
    rw [sq];exact h.mul z (fun _ _ _ _ => trivial)
  rw [← y.jump,j,raw,map_sub,sq,(h.ever.add m).prod ((z.add t.ever).add m),map_add,
    map_add,map_add,t.prod t,paint_one,raw,sq]

lemma Rich.hold (p : Rich w H f n) (q : Rich w H g n) (h : Many P f) (t : Many P g) :
    ∃ c, 1 ≤ c ∧ Lead (paint w n (f*g^2)) c ∧
      Cap (raw (paint w n f) (paint w n g)) c := by
  obtain ⟨a,r,i,_⟩ := p
  obtain ⟨b,y,j,_⟩ := q
  rw [h.slot t]
  exact ⟨a*b^2,by simpa using (show 1*1^2≤ a*b^2 by gcongr),state_lead i j,
    ceiling i.cap r j.cap y⟩

end
end SigmaTone

/-! A top exponent of the state becomes constant on a tail. The argument uses only finite support. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}
open Filter
variable {H : K → Prop} {X : ℕ → K}

lemma Many.state (h : Many P f) (t : Many P g) (z : ∀ a b,P a → P b → P (a*b)) :
    Many P (f*g^2) := by rw [sq];exact h.mul (t.mul t z) z

lemma Links.stable (l : Links f g) (h : Many P f) (t : Many P g)
    (p : ∀ᶠ n in atTop, Rich w H f n) (q : ∀ᶠ n in atTop, Rich w H g n) :
    ∃ c,1 ≤ c ∧ ∀ᶠ n in atTop,Lead (paint w n (f*g^2)) c := by
  obtain ⟨N,Y⟩ := eventually_atTop.1 (p.and q)
  have z (i) (r : N≤ i) := (Y i r).1.hold (Y i r).2 h t
  let A : Set Γ := {c | ∃ i,N≤ i ∧ Lead (paint w i (f*g^2)) c}
  have fin : A.Finite := by
    obtain ⟨s,u⟩ := (h.ever.state t.ever (fun _ _ _ _ => trivial)).finite w
    apply s.finite_toSet.subset
    rintro a ⟨i,_,e⟩
    exact u i (Finsupp.mem_support_iff.mpr e.nz)
  have ne : A.Nonempty := by
    obtain ⟨a,_,e,_⟩ := z N le_rfl
    exact ⟨a,N,le_rfl,e⟩
  obtain ⟨a,⟨i,b,c⟩,d⟩ := Set.exists_min_image A id fin ne
  obtain ⟨_,y,j,_⟩ := z i b
  refine ⟨a,y.trans_eq (j.unique c),eventually_atTop.2 ⟨i,fun n r => ?_⟩⟩
  induction n,r using Nat.le_induction with
  | base => exact c
  | succ n r ih =>
    obtain ⟨k,_,e,u⟩ := z n (b.trans r)
    obtain ⟨m,_,w',_⟩ := z (n+1) (by omega)
    rw [← l.push h t] at u
    have v : a ≤ m := d m ⟨n+1,by omega,w'⟩
    rwa [le_antisymm v ((u m w'.nz).trans_eq (e.unique ih))]

lemma Rich.fixed (p : Rich w H f n) (q : Rich w H g n) (h : Many P f) (t : Many P g)
    (e : Lead (paint w n (f*g^2)) 1) : Cap (paint w n f) 1 ∧ Cap (paint w n g) 1 := by
  obtain ⟨a,r,i,_⟩ := p
  obtain ⟨b,y,j,_⟩ := q
  rw [h.slot t] at e
  have m := (state_lead i j).unique e
  refine ⟨i.cap.raise (le_trans ?_ m.le),j.cap.raise (le_trans ?_ m.le)⟩
  · simpa using (show a*1^2 ≤ a*b^2 by gcongr)
  simpa [sq] using (show 1*(1*b) ≤ a*(b*b) by gcongr)

lemma Links.stop (l : Links f g) (h : Many P f) (t : Many P g)
    (p : ∀ᶠ n in atTop, Rich w H f n) (q : ∀ᶠ n in atTop, Rich w H g n)
    (no : ∀ c,1< c → (∀ᶠ n in atTop,Lead (paint w n (f*g^2)) c) → False) :
    Many (fun a => P a ∧ w a ≤ 1) f ∧ Many (fun a => P a ∧ w a ≤ 1) g := by
  obtain ⟨c,a,e⟩ := l.stable h t p q
  have r := a.eq_or_lt.resolve_right fun z => no c z e
  subst c
  constructor
  · apply h.cut w (fun y => y≤1)
    intro d u
    filter_upwards [p,q,e] with n x y z
    exact (x.fixed y h t z).1.vanish (not_le.mp u)
  apply t.cut w (fun y => y≤1)
  intro d u
  filter_upwards [p,q,e] with n x y z
  exact (x.fixed y h t z).2.vanish (not_le.mp u)

end
end SigmaTone

/-! One-step identity and valuation bounds on a positive leading component. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}
open Filter
variable {H : K → Prop} {X : ℕ → K}
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

lemma Links.edge (l : Links f g) (h : Many P f) (t : Many P g)
    (p : Rich w H f n) (q : Rich w H g n) (s : 1< c) (e : Lead (paint w n (f*g^2)) c) :
    ∃ (a b : Γ) (x y : K), x≠0 ∧ y≠0 ∧ (a=1 → H x) ∧ (b=1 → H y) ∧
      tone w c (f*g^2) n=x*y^2 ∧
      tone w c (f*g^2) (n+1)=
        (x+(if a=1 then 1 else 0))*(y^2+(if b=1 then y+1 else 0)) := by
  obtain ⟨a,r,i,u⟩ := p
  obtain ⟨b,z,j,v⟩ := q
  rw [h.slot t] at e
  have m := (state_lead i j).unique e
  subst c
  exact ⟨a,b,_,_,i.nz,j.nz,u,v,by rw [tone,h.slot t,state_edge i.cap j.cap],
    by rw [tone,l.push h t,raw_edge i.cap r j.cap z s]⟩

lemma Links.flat (l : Links f g) (h : Many P f) (t : Many P g)
    (p : ∀ᶠ n in atTop,Rich w (fun x => 1< V x) f n)
    (q : ∀ᶠ n in atTop,Rich w (fun x => 1< V x) g n)
    (s : 1< c) (e : ∀ᶠ n in atTop,Lead (paint w n (f*g^2)) c) :
    Flat V (tone w c (f*g^2)) := by
  unfold Flat
  filter_upwards [p,q,e] with i u v z
  obtain ⟨a,b,x,y,r,j,m,n,d,k⟩ := l.edge h t u v s z
  rw [d,k]
  exact coef_flat r j _ _ m n

lemma Links.falls (l : Links f g) (h : Many P f) (t : Many P g)
    (p : ∀ᶠ n in atTop,Rich w (fun x => V x=1) f n)
    (q : ∀ᶠ n in atTop,Rich w (fun x => V x=1) g n)
    (s : 1< c) (e : ∀ᶠ n in atTop,Lead (paint w n (f*g^2)) c) :
    Falls V (tone w c (f*g^2)) := by
  unfold Falls
  filter_upwards [p,q,e] with i u v z
  refine ⟨z.nz,?_⟩
  obtain ⟨a,b,x,y,_,_,m,n,d,k⟩ := l.edge h t u v s z
  rw [d,k]
  exact coef_unit _ _ m n

end
end SigmaTone

/-! Producing a leading weight at least one, from the central coefficient or a one-sided bound. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}
open Filter
variable {H : K → Prop} {X : ℕ → K}

omit [CommGroup Γ] [IsOrderedMonoid Γ] in
lemma leading (p : u.coeff c ≠ 0) : ∃ b,c≤ b ∧ Lead u b := by
  have m := Finsupp.mem_support_iff.mpr p
  have h := u.coeff.support.max'_mem ⟨_,m⟩
  exact ⟨_,le_max' _ _ m,⟨fun i r => le_max' _ _ (Finsupp.mem_support_iff.mpr r),
    Finsupp.mem_support_iff.mp h⟩⟩

omit [IsOrderedMonoid Γ] in
lemma rich_of_unit (p : (paint w n f).coeff 1≠0) (e : H ((paint w n f).coeff 1)) :
    Rich w H f n := by
  obtain ⟨a,r,h⟩ := leading p
  exact ⟨a,r,h,fun l => l.symm ▸ e⟩

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
lemma Many.exists_grade (h : Many P f) (w : Kˣ →* Γ) (p : f n≠0) :
    ∃ c,(paint w n f).coeff c≠0 := by
  by_contra! l
  have e : (paint w n f).coeff=0 := by ext c;exact l c
  apply p
  rw [← h.recover w n,e,Finsupp.sum_zero_index]

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
lemma Many.at_one (h : Many P f) (w : Kˣ →* Γ)
    (e : ∀ c,(paint w n f).coeff c≠0 → c=1) :
    (paint w n f).coeff 1=f n := by
  rw [← h.recover w n,Finsupp.sum,sum_eq_single 1]
  · intro b t r;exact (r (e b (Finsupp.mem_support_iff.mp t))).elim
  · intro t;exact Finsupp.notMem_support_iff.mp t

omit [IsOrderedMonoid Γ] in
lemma Many.rich (h : Many P f) (p : f n ≠ 0) (r : H (f n))
    (e : Cap (paint w n f) 1 → ∀ c,(paint w n f).coeff c≠0 → c=1) :
    Rich w H f n := by
  by_cases t : Cap (paint w n f) 1
  · have y := h.at_one w (e t)
    exact rich_of_unit (y ▸ p) (y ▸ r)
  unfold Cap at t
  push Not at t
  obtain ⟨b,m,j⟩ := t
  obtain ⟨a,x,d⟩ := leading m
  exact ⟨a,j.le.trans x,d,fun q => ((j.trans_le x).ne' q).elim⟩

omit [IsOrderedMonoid Γ] in
lemma Many.above (h : Many P f) (p : f n ≠ 0) (r : H (f n))
    (e : ∀ a,P a → 1 ≤ w a) : Rich w H f n := by
  apply h.rich p r
  intro z c hc
  refine le_antisymm (z c hc) ?_
  by_contra l
  have k := h.no (w:=w) (c:=c) fun a u d => l (d ▸ e a u)
  exact hc (congrFun k n)

end
end SigmaTone

/-! The middle weight of a unit sequence has unit coefficients on a tail. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

def shade (V : Valuation K Λ) := Units.map V.toMonoidWithZeroHom.toMonoidHom

lemma shade_val (V : Valuation K Λ) (a : Kˣ) : (shade V a : Λ)=V (a:K) := rfl

lemma shade_one : shade V a=1 ↔ V (a:K)=1 :=
  ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

lemma Many.middle (h : Many P f) (e : ∀ n,V (f n)=1) :
    ∀ᶠ n in atTop, V (tone (shade V) 1 f n)=1 := by
  have t : Many (fun a => V (a:K)=1) (tone (shade V) 1 f) :=
    (h.group _ _).mono fun _ b => shade_one.mp b.2
  have r : Many (fun a => V (a:K)≠1) (f-tone (shade V) 1 f) :=
    (h.omit _ _).mono fun _ b => mt shade_one.mpr b.2
  apply t.kill.keep r.kill
  intro n
  rw [Pi.sub_apply,add_sub_cancel,e]

lemma Many.local_rich (h : Many P f) (e : ∀ n,V (f n)=1) :
    ∀ᶠ n in atTop,Rich (shade V) (fun x => V x=1) f n := by
  filter_upwards [h.middle e] with n y
  apply rich_of_unit _ y
  intro z
  change tone (shade V) 1 f n=0 at z
  rw [z,map_zero] at y
  exact zero_ne_one y

end
end SigmaTone

/-! Positive leading weights are incompatible with a valuation large on both coordinates and trivial on the frequencies. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {Γ : Type} [CommGroup Γ] {w : Kˣ →* Γ} {c : Γ}
open DirectSum MonoidAlgebra
variable [LinearOrder Γ] [IsOrderedMonoid Γ]
variable {u v : MonoidAlgebra K Γ} {d e : Γ}
open Filter
variable {H : K → Prop} {X : ℕ → K}
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

structure Suitable (P : Kˣ → Prop) (V : Valuation K Λ) : Prop where
  mul : ∀ a b,P a → P b → P (a*b)
  unit : ∀ a,P a → a≠1 → V (1-(a:K))=1 ∧ V (a:K)≤1

lemma Links.remove (l : Links f g) (h : Many P f) (t : Many P g) (z : Suitable P V)
    (p : ∀ᶠ n in atTop,Rich w (fun x => 1< V x) f n)
    (q : ∀ᶠ n in atTop,Rich w (fun x => 1< V x) g n) :
    Many (fun a => P a ∧ w a ≤ 1) f ∧ Many (fun a => P a ∧ w a ≤ 1) g := by
  apply l.stop h t p q
  intro c s e
  have d : Many (fun a => V (1-(a:K))=1 ∧ V (a:K)≤1) (tone w c (f*g^2)) := by
    apply ((h.state t z.mul).group w c).mono
    rintro a ⟨r,u⟩
    apply z.unit _ r
    intro b
    rw [b,map_one] at u
    exact s.ne u
  exact d.kill.not_flat (l.flat h t p q s e)

structure Large (V : Valuation K Λ) (f : ℕ → K) : Prop where
  big : ∀ n,1< V (f n)

lemma Large.nz (b : Large V f) (n : ℕ) : f n≠0 := by
  intro u
  have l := b.big n
  rw [u,map_zero] at l
  exact not_lt_of_ge zero_le_one l

omit [IsOrderedMonoid Γ] in
lemma Large.above (b : Large V f) (h : Many P f) (z : ∀ a,P a → 1 ≤ w a) :
    ∀ᶠ n in atTop,Rich w (fun x => 1< V x) f n :=
  Eventually.of_forall fun n => h.above (b.nz n) (b.big n) z

end
end SigmaTone

/-! All visible frequencies have unit value at every valuation where all terms of the two sequences are units. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
open Filter
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

lemma Links.restrict (l : Links f g) (h : Many P f) (t : Many P g)
    (z : ∀ a b,P a → P b → P (a*b))
    (u : ∀ n,V (f n)=1) (y : ∀ n,V (g n)=1) :
    Many (fun a => P a ∧ shade V a ≤ 1) f ∧ Many (fun a => P a ∧ shade V a ≤ 1) g := by
  have p := h.local_rich u
  have q := t.local_rich y
  apply l.stop h t p q
  intro c s e
  have d : Many (fun a => 1< V (a:K)) (tone (shade V) c (f*g^2)) := by
    apply ((h.state t z).group (shade V) c).mono
    intro a r
    exact (s.trans_eq r.2.symm : 1< shade V a)
  exact d.kill.not_falls (l.falls h t p q s e)

variable {Δ : Type} [LinearOrderedCommGroupWithZero Δ] {v : Valuation K Δ}

theorem Links.units (l : Links f g) (h : Many P f) (t : Many P g)
    (z : Suitable P v) (p : Large v f) (q : Large v g)
    (u : ∀ n,V (f n)=1) (y : ∀ n,V (g n)=1) :
    Many (fun a => P a ∧ V (a:K)=1) f ∧ Many (fun a => P a ∧ V (a:K)=1) g := by
  let B : Kˣ → Prop := fun a => P a ∧ shade V a ≤ 1
  have r : Suitable B v := by
    refine ⟨fun a b x y => ⟨z.mul _ _ x.1 y.1,?_⟩,fun a x => z.unit a x.1⟩
    rw [map_mul]
    exact mul_le_one' x.2 y.2
  obtain ⟨j,k⟩ := l.restrict h t z.mul u y
  have b (a : Kˣ) (e : B a) : 1 ≤ (shade V)⁻¹ a := by
    rw [MonoidHom.inv_apply,one_le_inv']
    exact e.2
  obtain ⟨d,e⟩ := l.remove j k r (p.above j b) (q.above k b)
  have m (a : Kˣ) (w : B a ∧ (shade V)⁻¹ a ≤ 1) : P a ∧ V (a:K)=1 := by
    refine ⟨w.1.1,shade_one.mp (le_antisymm w.1.2 ?_)⟩
    have c := w.2
    rwa [MonoidHom.inv_apply,inv_le_one'] at c
  exact ⟨d.mono m,e.mono m⟩

end
end SigmaTone

/-! Construction of a maximal positive cone on an abelian group. -/

namespace SigmaTone
noncomputable section
open scoped Classical
variable {G : Type} [CommGroup G] {C : GroupCone G} {x : G}

def trivialCone (G : Type) [CommGroup G] : GroupCone G where
  toSubmonoid := ⊥
  eq_one_of_mem_of_inv_mem' a _ := Submonoid.mem_bot.mp a

def unionCone {s : Set (GroupCone G)} (t : IsChain (· ≤ ·) s) (h : s.Nonempty) :
    GroupCone G where
  carrier := {a | ∃ c ∈ s, a ∈ c}
  one_mem' := by obtain ⟨c,b⟩ := h; exact ⟨c,b,one_mem _⟩
  mul_mem' := by
    rintro a b ⟨c,x,y⟩ ⟨d,z,u⟩
    rcases t.total x z with l|l
    · exact ⟨d,z,mul_mem (l y) u⟩
    exact ⟨c,x,mul_mem y (l u)⟩
  eq_one_of_mem_of_inv_mem' := by
    rintro a ⟨c,x,y⟩ ⟨d,z,u⟩
    rcases t.total x z with l|l
    · exact eq_one_of_mem_of_inv_mem (l y) u
    exact eq_one_of_mem_of_inv_mem y (l u)

lemma maximalCone (G : Type) [CommGroup G] :
    ∃ C : GroupCone G,∀ D : GroupCone G,C ≤ D → D ≤ C := by
  have w : ∀ s ⊆ (Set.univ : Set (GroupCone G)),IsChain (· ≤ ·) s →
      ∀ d ∈ s, ∃ c ∈ (Set.univ : Set (GroupCone G)),∀ b ∈ s,b ≤ c := by
    intro s _ t d u
    exact ⟨unionCone t ⟨d,u⟩,Set.mem_univ _,fun b hb _ y => ⟨b,hb,y⟩⟩
  obtain ⟨C,_,_,e⟩ := zorn_le_nonempty₀ Set.univ w (trivialCone G) (Set.mem_univ _)
  exact ⟨C,fun D => e (Set.mem_univ D)⟩

def extendCone (h : ∀ i : ℕ,i≠0 → (x^i)⁻¹ ∉ C) : GroupCone G where
  carrier := {a | ∃ i : ℕ,∃ b ∈ C,a = x^i*b}
  one_mem' := ⟨0,1,one_mem _,by simp⟩
  mul_mem' := by
    rintro a b ⟨i,u,z,rfl⟩ ⟨j,v,t,rfl⟩
    exact ⟨i+j,u*v,mul_mem z t,by rw [pow_add];ac_rfl⟩
  eq_one_of_mem_of_inv_mem' := by
    rintro a ⟨i,u,z,d⟩ ⟨j,v,t,e⟩
    have k : u*v=(x^(i+j))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [pow_add]
      calc
        u*v*(x^i*x^j) = x^i*u*(x^j*v) := by ac_rfl
        _ = 1 := by rw [← d,← e,mul_inv_cancel]
    have m : i+j=0 := by
      by_contra r
      exact h (i+j) r (k ▸ mul_mem z t)
    rw [show i=0 by omega,pow_zero,one_mul] at d
    rw [show j=0 by omega,pow_zero,one_mul] at e
    exact eq_one_of_mem_of_inv_mem (d.symm ▸ z : a ∈ C) (e.symm ▸ t)

end
end SigmaTone

/-! Every torsion-free abelian group admits a compatible total order. -/

namespace SigmaTone
noncomputable section
open scoped Classical
variable {G : Type} [CommGroup G] {C : GroupCone G} {x : G}

lemma cone_fill (m : ∀ D : GroupCone G,C ≤ D → D ≤ C)
    (h : ∀ i : ℕ,i≠0 → (x^i)⁻¹ ∉ C) : x ∈ C := by
  have e : C ≤ extendCone h := fun a u => ⟨0,a,u,by simp⟩
  exact m _ e (show x ∈ extendCone h from ⟨1,1,one_mem _,by simp⟩)

variable [IsMulTorsionFree G]

lemma cone_choice (m : ∀ D : GroupCone G,C ≤ D → D ≤ C) (x : G) :
    x∈C ∨ x⁻¹ ∈ C := by
  by_cases r : x=1
  · exact Or.inl (r.symm ▸ one_mem C)
  by_cases h : ∀ i : ℕ,i≠0 → (x^i)⁻¹ ∉ C
  · exact Or.inl (cone_fill m h)
  push Not at h
  obtain ⟨i,z,u⟩ := h
  right
  apply cone_fill m
  intro j f p
  rw [inv_pow,inv_inv] at p
  have l : x^(i*j) ∈ C := by rw [mul_comm,pow_mul];exact pow_mem p i
  have k : (x^(i*j))⁻¹ ∈ C := by rw [pow_mul,← inv_pow];exact pow_mem u j
  exact r (pow_left_injective (mul_ne_zero z f) (by
    change x^(i*j)=1^(i*j);rw [one_pow,eq_one_of_mem_of_inv_mem l k]))

theorem order (G : Type) [CommGroup G] [IsMulTorsionFree G] :
    ∃ i : LinearOrder G,letI := i; IsOrderedMonoid G := by
  obtain ⟨C,m⟩ := maximalCone G
  let : HasMemOrInvMem C := ⟨cone_choice m⟩
  exact ⟨LinearOrder.mkOfGroupCone C,IsOrderedMonoid.mkOfCone C⟩

end
end SigmaTone

/-! A torsion-free weight recording all conjugate ratios. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}

def act (σ : K ≃ₐ[F] K) : Kˣ →* Kˣ := Units.map (σ : K →* K)

@[simp] lemma act_val (σ : K ≃ₐ[F] K) (a : Kˣ) :
    (act σ a : K) = σ (a:K) := rfl

lemma act_mul (σ τ : K ≃ₐ[F] K) (a : Kˣ) :
    act (σ*τ) a = act σ (act τ a) := by ext; rfl

abbrev Grades (F K : Type) [Field F] [Field K] [Algebra F K] :=
  (K ≃ₐ[F] K) → Kˣ ⧸ CommGroup.torsion Kˣ

abbrev free (K : Type) [Field K] := QuotientGroup.mk' (CommGroup.torsion Kˣ)

def traceWeight (F : Type) [Field F] [Algebra F K] : Kˣ →* Grades F K where
  toFun a σ := free K (act σ a) / free K a
  map_one' := by ext; simp
  map_mul' a b := by
    funext σ
    simp only [Pi.mul_apply,map_mul]
    exact mul_div_mul_comm _ _ _ _

lemma equivariant (σ τ : K ≃ₐ[F] K) (a : Kˣ) :
    traceWeight F (act σ a) τ = traceWeight F a (τ*σ) / traceWeight F a σ := by
  change free K (act τ (act σ a)) / free K (act σ a) =
    free K (act (τ*σ) a) / free K a / (free K (act σ a)/free K a)
  rw [act_mul,div_div_div_cancel_right]

lemma transport (σ : K ≃ₐ[F] K) :
    traceWeight F (act σ a)=traceWeight F (act σ b) ↔ traceWeight F a=traceWeight F b := by
  have r (σ : K ≃ₐ[F] K) (a b : Kˣ) (e : traceWeight F a=traceWeight F b) :
      traceWeight F (act σ a)=traceWeight F (act σ b) := by
    ext τ
    rw [equivariant,equivariant,e]
  refine ⟨fun u => ?_,r _ _ _⟩
  have y := r σ⁻¹ _ _ u
  rw [←act_mul,←act_mul,inv_mul_cancel] at y
  exact y

lemma balanced [FiniteDimensional F K] (a : Kˣ) :
    ∏ σ : K ≃ₐ[F] K,traceWeight F (act σ a) = 1 := by
  ext τ
  rw [Finset.prod_apply,Pi.one_apply]
  change ∏ σ : K ≃ₐ[F] K,free K (act τ (act σ a)) / free K (act σ a) = 1
  rw [Finset.prod_div_distrib,div_eq_one]
  exact Fintype.prod_equiv (Equiv.mulLeft τ) _ _ fun σ => by rfl

end
end SigmaTone

/-! Vanishing conjugate ratios force a power down to the base field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}

lemma free_eq (h : free K a=1) : ∃ k : ℕ,0< k ∧ a^k=1 :=
  ((CommGroup.mem_torsion a).mp ((QuotientGroup.eq_one_iff a).mp h)).exists_pow_eq_one

def Rad (F : Type) [Field F] [Algebra F K] (a : Kˣ) :=
  ∃ n : ℕ,0< n ∧ ∃ y : F,algebraMap F K y = (a:K)^n

lemma Rad.mul (p : Rad F a) (q : Rad F b) : Rad F (a*b) := by
  obtain ⟨i,d,x,e⟩ := p
  obtain ⟨j,y,u,z⟩ := q
  refine ⟨i*j,mul_pos d y,x^j*u^i,?_⟩
  rw [map_mul,map_pow,map_pow,e,z,Units.val_mul,mul_pow,←pow_mul,←pow_mul,mul_comm j i]

lemma radical [FiniteDimensional F K] [IsGalois F K] (h : traceWeight F a=1) :
    Rad F a := by
  have r (σ : K ≃ₐ[F] K) : ∃ k : ℕ,0< k ∧ σ ((a:K)^k)=(a:K)^k := by
    have t := congrFun h σ
    have u : free K (act σ a / a)=1 := by rw [map_div];exact t
    obtain ⟨k,d,e⟩ := free_eq u
    rw [div_pow,div_eq_one] at e
    refine ⟨k,d,?_⟩
    rw [map_pow]
    exact congrArg Units.val e
  choose k d e using r
  refine ⟨∏ σ,k σ,Finset.prod_pos fun i _ => d i,?_⟩
  apply (IsGalois.mem_range_algebraMap_iff_fixed (F:=F) _).mpr
  intro σ
  obtain ⟨i,z⟩ := dvd_prod_of_mem k (mem_univ σ)
  rw [z,pow_mul,map_pow,e]

end
end SigmaTone

/-! At each time, conjugation carries the value of a graded component to that of the conjugate component. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}

def twist (σ : K ≃ₐ[F] K) (f : ℕ → K) : ℕ → K := σ ∘ f

lemma twist_diff (σ : K ≃ₐ[F] K) (x : K) (f : ℕ → K) :
    D (σ x) (twist σ f) = twist σ (D x f) := by
  ext n; simp [step,twist]

lemma twist_mode (σ : K ≃ₐ[F] K) (h : f ∈ Space (a:K)) :
    twist σ f ∈ Space (act σ a:K) := by
  obtain ⟨i,e⟩ := mem.mp h
  clear h
  induction i generalizing f with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at e
    subst f
    rw [show twist σ (0:ℕ → K)=0 by ext;simp [twist]]
    exact Submodule.zero_mem _
  | succ i r =>
    apply back
    rw [act_val,twist_diff]
    exact r (by simpa only [pow_succ,Module.End.mul_apply] using e)

lemma Many.twist (h : Many P f) (σ : K ≃ₐ[F] K) (a : Kˣ) :
    tone (traceWeight F) (traceWeight F (act σ a)) (SigmaTone.twist σ f) =
      SigmaTone.twist σ (tone (traceWeight F) (traceWeight F a) f) := by
  induction h with
  | zero =>
    have p : SigmaTone.twist σ (0:ℕ → K)=0 := by ext;simp [SigmaTone.twist]
    rw [p,tone_zero,tone_zero,p]
  | @mode b f _ z =>
    simp only [tone_mode _ _ z,tone_mode _ _ (twist_mode σ z),transport]
    split
    · rfl
    ext;simp [SigmaTone.twist]
  | @add u v _ _ l r =>
    have e (s t : ℕ → K) : SigmaTone.twist σ (s+t)=SigmaTone.twist σ s+SigmaTone.twist σ t := by
      ext;simp [SigmaTone.twist]
    rw [e,tone_add,tone_add,e,l,r]

lemma Many.orbit (h : Many P f) (σ : K ≃ₐ[F] K) (e : ∀ i,σ (f i)=f i)
    (z : (paint (traceWeight F) n f).coeff (traceWeight F a) ≠ 0) :
    (paint (traceWeight F) n f).coeff (traceWeight F (act σ a)) ≠ 0 := by
  have p := h.twist σ a
  rw [show SigmaTone.twist σ f=f from funext e] at p
  change tone (traceWeight F) (traceWeight F (act σ a)) f n ≠ 0
  rw [p]
  exact (map_ne_zero σ).mpr z

end
end SigmaTone

/-! A support consisting entirely of nonpositive weights is concentrated at the identity. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
open Filter
variable [FiniteDimensional F K]
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

def Fixed (F : Type) [Field F] [Algebra F K] (f : ℕ → K) :=
  ∀ σ : K ≃ₐ[F] K,∀ i,σ (f i)=f i

variable [LinearOrder (Grades F K)] [IsOrderedMonoid (Grades F K)]

lemma Many.center (h : Many P f) (e : Fixed F f) (n : ℕ)
    (t : Cap (paint (traceWeight F) n f) 1)
    (c : Grades F K) (z : (paint (traceWeight F) n f).coeff c≠0) : c=1 := by
  obtain ⟨a,d⟩ : ∃ a : Kˣ,traceWeight F a=c := by
    by_contra! u
    exact z (congrFun (h.no (c:=c) (w:=traceWeight F) fun a _ => u a) n)
  subst c
  have b (σ : K ≃ₐ[F] K) : traceWeight F (act σ a) ≤ 1 := t _ (h.orbit σ (e σ) z)
  have y : (fun σ : K ≃ₐ[F] K => traceWeight F (act σ a)) = 1 :=
    (Fintype.prod_eq_one_iff_of_le_one b).mp (balanced (F:=F) a)
  exact congrFun y 1

lemma Many.central (h : Many P f) (e : Fixed F f) (p : Large V f) :
    ∀ᶠ n in atTop,Rich (traceWeight F) (fun x => 1< V x) f n :=
  Eventually.of_forall fun n => h.rich (p.nz n) (p.big n) (h.center e n)

lemma Many.neutral (h : Many (fun a => P a ∧ traceWeight F a≤1) f)
    (e : Fixed F f) : Many (fun a => P a ∧ traceWeight F a=1) f := by
  apply (h.mono (Q:=P) fun _ t => t.1).cut (traceWeight F) (fun x => x=1)
  intro c ne
  refine Eventually.of_forall fun i => of_not_not fun z => ne (h.center e i ?_ c z)
  intro d t
  by_contra j
  have m := h.no (w:=traceWeight F) (c:=d) fun a y k => j (k ▸ y.2)
  exact t (congrFun m i)

end
end SigmaTone

/-! Descent and all local unit restrictions for every contributing frequency. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
open Filter
variable [FiniteDimensional F K]
variable {Λ : Type} [LinearOrderedCommGroupWithZero Λ] {V : Valuation K Λ}

variable [IsGalois F K]

theorem Links.descend (l : Links f g) (h : Many P f) (t : Many P g)
    (z : Suitable P V) (p : Large V f) (q : Large V g) (e : Fixed F f) (d : Fixed F g) :
    Many (fun a => P a ∧ Rad F a) f ∧ Many (fun a => P a ∧ Rad F a) g := by
  obtain ⟨o,b⟩ := order (Grades F K)
  let : LinearOrder (Grades F K) := o
  let : IsOrderedMonoid (Grades F K) := b
  obtain ⟨u,r⟩ := l.remove h t z (h.central e p) (t.central d q)
  exact ⟨(u.neutral e).mono fun a w => ⟨w.1,radical w.2⟩,
    (r.neutral d).mono fun a w => ⟨w.1,radical w.2⟩⟩

def Local (f g : ℕ → K) (a : Kˣ) :=
  ∀ W : ValuationSubring K,(∀ n,W.valuation (f n)=1) →
    (∀ n,W.valuation (g n)=1) → W.valuation (a:K)=1

lemma Many.everywhere {r : ℕ → K} (h : Many P r)
    (v : ∀ W : ValuationSubring K,(∀ n,W.valuation (f n)=1) →
      (∀ n,W.valuation (g n)=1) → Many (fun a => Q a ∧ W.valuation (a:K)=1) r) :
    Many (fun a => P a ∧ Local f g a) r := by
  apply h.cut (MonoidHom.id Kˣ) (Local f g)
  intro a ha
  unfold Local at ha
  push Not at ha
  obtain ⟨W,u,y,e⟩ := ha
  have i := (v W u y).no (w:=MonoidHom.id Kˣ) (c:=a)
    (fun b d k => e ((show b=a from k) ▸ d.2))
  exact Eventually.of_forall fun n => congrFun i n

theorem Links.core (l : Links f g) (h : Many P f) (t : Many P g)
    (z : Suitable P V) (p : Large V f) (q : Large V g) (e : Fixed F f) (d : Fixed F g) :
    Many (fun a => (P a ∧ Rad F a) ∧ Local f g a) f ∧
    Many (fun a => (P a ∧ Rad F a) ∧ Local f g a) g := by
  obtain ⟨r,s⟩ := l.descend h t z p q e d
  exact ⟨r.everywhere (Q:=P) fun W u y => (l.units h t z p q u y).1,
    s.everywhere (Q:=P) fun W u y => (l.units h t z p q u y).2⟩

end
end SigmaTone

/-! Extension of a valuation subring along a field extension, with unit comparisons. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
variable {A : ValuationSubring F} {B : ValuationSubring K}

lemma unit_iff (B : ValuationSubring K) (x : K) (h : x≠0) :
    B.valuation x=1 ↔ x∈B ∧ x⁻¹∈B := by
  rw [← B.valuation_le_one_iff,← B.valuation_le_one_iff,map_inv₀,
    inv_le_one₀ (lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero B.valuation).mpr h)))]
  exact le_antisymm_iff

def Over (A : ValuationSubring F) (B : ValuationSubring K) :=
  ∀ x : F,algebraMap F K x ∈ B ↔ x∈A

lemma Over.over_unit (h : Over A B) (x : F) :
    B.valuation (algebraMap F K x)=1 ↔ A.valuation x=1 := by
  by_cases y : x=0
  · simp [y]
  rw [unit_iff _ _ ((map_ne_zero _).mpr y),unit_iff _ _ y,← map_inv₀,h,h]

lemma Over.big (h : Over A B) {x : F} (e : x ∉ A) : 1 < B.valuation (algebraMap F K x) :=
  not_le.mp (fun p => e ((h x).mp ((B.valuation_le_one_iff _).mp p)))

lemma over_exists (A : ValuationSubring F) (K : Type) [Field K] [Algebra F K] :
    ∃ B : ValuationSubring K,Over A B := by
  let i := (algebraMap F K).comp (algebraMap A F)
  obtain ⟨B,m,t⟩ := IsLocalRing.exists_factor_valuationRing i
  refine ⟨B,fun x => ⟨fun y => ?_,fun z => m ⟨x,z⟩⟩⟩
  by_contra d
  have r : x⁻¹∈A := (A.mem_or_inv_mem x).resolve_left d
  have nz : x≠0 := fun e => d (e.symm ▸ zero_mem A)
  have p := (unit_iff B (algebraMap F K x⁻¹) (by simpa using nz)).mpr
    ⟨m ⟨x⁻¹,r⟩,by rw [← map_inv₀,inv_inv];exact y⟩
  have a := t.map_nonunit ⟨x⁻¹,r⟩ ((B.valuation_eq_one_iff _).mpr p)
  have z := ((unit_iff A _ (inv_ne_zero nz)).mp ((A.valuation_eq_one_iff _).mp a)).2
  rw [inv_inv] at z
  exact d z

end
end SigmaTone

/-! A valuation containing a field is trivial on nonzero elements algebraic over it. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
variable {A : ValuationSubring F} {B : ValuationSubring K}

lemma integral_mem (p : ∀ r : F,algebraMap F K r ∈ B)
    (h : IsAlgebraic F x) : x ∈ B := by
  let u := (algebraMap F K).codRestrict B.toSubring p
  let : Algebra F B := u.toAlgebra
  let : IsScalarTower F B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply (Subring.isIntegrallyClosedIn_iff (S:=B)).mp (by infer_instance)
  exact h.isIntegral.tower_top

lemma trivial_alg (p : ∀ r : F,algebraMap F K r ∈ B)
    (h : IsAlgebraic F x) (z : x≠0) : B.valuation x=1 :=
  (unit_iff B _ z).mpr ⟨integral_mem p h,integral_mem p h.inv⟩

def Alg (F : Type) [Field F] [Algebra F K] (a : Kˣ) := IsAlgebraic F (a:K)

lemma alg_ok (p : ∀ r : F,algebraMap F K r ∈ B) : Suitable (Alg F) B.valuation := by
  constructor
  · intro a b u v
    exact IsAlgebraic.mul u v
  intro a u e
  have d : (a:K)≠1 := fun r => e (Units.ext r)
  exact ⟨trivial_alg p (isAlgebraic_one.sub u) (sub_ne_zero.mpr (Ne.symm d)),
    (trivial_alg p u a.ne_zero).le⟩

end
end SigmaTone

/-! A criterion over the base field for all visible frequencies to be roots of unity. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
variable {A : ValuationSubring F} {B : ValuationSubring K}
variable {E : Type} [Field E] [Algebra E F] [Algebra E K] [IsScalarTower E F K]
variable {r s : ℕ → F}

def base (K : Type) [Field K] [Algebra F K] (r : ℕ → F) : ℕ → K :=
  fun i => algebraMap F K (r i)

lemma base_fixed (r : ℕ → F) : Fixed F (base K r) := fun σ i => σ.commutes (r i)

lemma base_links (l : Links r s) : Links (base K r) (base K s) := by
  intro i
  simpa only [base,map_mul,map_add,map_pow,map_one] using congrArg (algebraMap F K) (l i)

structure Law (E : Type) [Field E] [Algebra E F] (r s : ℕ → F) : Prop where
  far : ∃ A : ValuationSubring F,(∀ y : E,algebraMap E F y ∈ A) ∧
    (∀ n,r n ∉ A) ∧ (∀ n,s n ∉ A)
  close : ∀ x : F,IsAlgebraic E x → (∀ A : ValuationSubring F,
    (∀ n,A.valuation (r n)=1) → (∀ n,A.valuation (s n)=1) → A.valuation x=1) → x^2=1

def Root (a : Kˣ) := ∃ n : ℕ,0< n ∧ (a:K)^n=1

lemma Law.root (p : Law E r s) (e : Alg E a) (d : Rad F a)
    (l : Local (base K r) (base K s) a) : Root a := by
  obtain ⟨n,y,x,u⟩ := d
  have t : IsAlgebraic E x := by
    apply (isAlgebraic_algebraMap_iff (algebraMap F K).injective).mp
    rw [u]
    exact IsAlgebraic.pow e _
  have h : x^2=1 := by
    apply p.close _ t
    intro A tr ts
    obtain ⟨B,v⟩ := over_exists A K
    have m := l B (fun i => (v.over_unit _).mpr (tr i)) (fun i => (v.over_unit _).mpr (ts i))
    rw [← v.over_unit,u,map_pow,m,one_pow]
  exact ⟨n*2,by omega,by rw [pow_mul,←u,←map_pow,h,map_one]⟩

theorem Law.periodic [FiniteDimensional F K] [IsGalois F K] (p : Law E r s)
    (l : Links r s) (h : Many (Alg E) (base K r)) (t : Many (Alg E) (base K s)) :
    Many Root (base K r) ∧ Many Root (base K s) := by
  obtain ⟨A,m,u,v⟩ := p.far
  obtain ⟨B,w⟩ := over_exists A K
  have z : Suitable (Alg E) B.valuation := alg_ok fun y => by
    rw [IsScalarTower.algebraMap_apply E F K,w];exact m _
  have b : Large B.valuation (base K r) := ⟨fun n => w.big (u n)⟩
  have c : Large B.valuation (base K s) := ⟨fun n => w.big (v n)⟩
  obtain ⟨i,j⟩ := (base_links l).core h t z b c (base_fixed _) (base_fixed _)
  exact ⟨i.mono fun _ a => p.root a.1.1 a.1.2 a.2,j.mono fun _ a => p.root a.1.1 a.1.2 a.2⟩

end
end SigmaTone

/-! Selecting an invertible evaluation matrix from a finite set of linearly independent sequences. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
open Submodule
variable {I : Type} [Fintype I] [DecidableEq I] {W : Submodule K (ℕ → K)}

omit [Fintype I] [DecidableEq I] in
lemma pick {V : Type} [AddCommGroup V] [Module K V] (b : Basis I K V)
    {T : Type} (u : T → V) (h : span K (Set.range u) = ⊤) :
    ∃ a : Basis I K V,∀ i,∃ t,u t=a i := by
  obtain ⟨s,p,e,l⟩ := exists_linearIndependent K (Set.range u)
  rw [h] at e
  let r : Basis s K V := .mk l (by rw [Subtype.range_coe,e])
  refine ⟨r.reindex (r.indexEquiv b),fun i => ?_⟩
  rw [Basis.reindex_apply]
  have c (i : s) : r i=i.val := Basis.mk_apply _ _ _
  rw [c]
  exact p (Subtype.property _)

def rows (b : Basis I K W) (r : I → ℕ) : Matrix I I K :=
  Matrix.of fun i j => (b j).val (r i)

lemma select (b : Basis I K W) : ∃ r : I → ℕ,(rows b r).det ≠ 0 := by
  let u (j : I) := (b j).val
  have li : LinearIndependent K u := b.linearIndependent.map' W.subtype W.ker_subtype
  have h := span_flip_eq_top_iff_linearIndependent.mpr li
  obtain ⟨a,y⟩ := pick (Pi.basisFun K I) _ h
  choose r e using y
  refine ⟨r,((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp ?_)).ne_zero⟩
  have t : (rows b r).row = a := funext e
  rw [t]
  exact a.linearIndependent

lemma rows_apply (b : Basis I K W) (r : I → ℕ) (T : Module.End K W) (i j : I) :
    (rows b r * LinearMap.toMatrix b b T) i j = (T (b j)).val (r i) := by
  let l := (LinearMap.proj (r i) : (ℕ → K) →ₗ[K] K).comp W.subtype
  have p := congrArg l (b.sum_repr (T (b j)))
  rw [map_sum] at p
  simp only [map_smul,smul_eq_mul] at p
  rw [Matrix.mul_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) p
  rw [LinearMap.toMatrix_apply,mul_comm];rfl

end
end SigmaTone

/-! An additive filtration with a power test for the constant field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
open Submodule
variable {I : Type} [Fintype I] [DecidableEq I] {W : Submodule K (ℕ → K)}
variable {E : Subfield K} {d k : ℕ}

structure Scale (E : Subfield K) where
  level : ℕ → AddSubgroup K
  one : 1 ∈ level 0
  mul : ∀ {i j : ℕ} {x y : K}, x ∈ level i → y ∈ level j → x*y ∈ level (i+j)
  detect : ∀ {d : ℕ} {x y : K},x ≠ 0 → (∀ n : ℕ,x*y^n ∈ level d) → y ∈ E

variable (L : Scale E)

omit [Fintype I] [DecidableEq I] in
lemma Scale.prod (u : I → K) (t : Finset I) (h : ∀ i,u i ∈ L.level d) :
    ∏ i ∈ t,u i ∈ L.level (t.card*d) := by
  induction t using Finset.induction_on with
  | empty => simpa using L.one
  | @insert i s n p =>
    rw [prod_insert n,card_insert_of_notMem n,add_mul,one_mul]
    rw [mul_comm (u i)]
    exact L.mul p (h i)

lemma Scale.det (M : Matrix I I K) (h : ∀ i j,M i j ∈ L.level d) :
    M.det ∈ L.level (Fintype.card I*d) := by
  rw [Matrix.det_apply]
  refine (L.level _).sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  apply AddSubgroup.zsmul_mem
  simpa only [Finset.card_univ] using L.prod (fun j => M (σ j) j) univ (fun i => h _ _)

lemma matrix_shift (T : Module.End K W) (b : Basis I K W) (c : K) :
    LinearMap.toMatrix b b (c • 1-T) = Matrix.scalar I c - LinearMap.toMatrix b b T := by
  rw [_root_.map_sub (LinearMap.toMatrix b b),_root_.map_smul (LinearMap.toMatrix b b),LinearMap.toMatrix_one,Matrix.smul_one_eq_diagonal,Matrix.scalar_apply]

lemma Scale.test [FiniteDimensional K W] (T : Module.End K W) (b : Basis I K W)
    (r : I → ℕ) (m : (rows b r).det ≠ 0) (c : K)
    (h : ∀ (k : ℕ) (j : I) (n : ℕ), (((c • 1-T)^k) (b j)).val n ∈ L.level d) :
    T.charpoly.eval c ∈ E := by
  rw [← LinearMap.charpoly_toMatrix T b,Matrix.eval_charpoly,← matrix_shift]
  apply L.detect (d:=Fintype.card I*d) m
  intro k
  rw [← Matrix.det_pow,← Matrix.det_mul,LinearMap.toMatrix_pow]
  apply L.det
  intro i j
  rw [rows_apply]
  exact h _ _ _

end
end SigmaTone

/-! The cyclic span and its shift, with generators indexed by time. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
open Submodule
variable {I : Type} [Fintype I] [DecidableEq I] {W : Submodule K (ℕ → K)}

def hull (f : ℕ → K) := span K (Set.range fun n : ℕ => (S K ^ n) f)

lemma gen (f : ℕ → K) (n : ℕ) : (S K ^ n) f ∈ hull f :=
  subset_span ⟨n,rfl⟩

lemma start (f : ℕ → K) : f ∈ hull f := by simpa using gen f 0

lemma push (f : ℕ → K) {g : ℕ → K} (h : g ∈ hull f) : S K g ∈ hull f := by
  unfold hull at h
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    simpa only [pow_succ',Module.End.mul_apply] using gen f (i+1)
  | zero => rw [map_zero];exact zero_mem _
  | add _ _ _ _ x y => rw [map_add];exact add_mem x y
  | smul c _ _ x => rw [map_smul];exact (hull f).smul_mem c x

def T (f : ℕ → K) : Module.End K (hull f) := (S K).restrict (fun _ => push f)

def basisSeq (f : ℕ → K) (n : ℕ) : hull f := ⟨_,gen f n⟩

lemma spans (f : ℕ → K) : span K (Set.range (basisSeq f))=⊤ := by
  apply top_unique
  rintro ⟨g,h⟩ y
  clear y
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact subset_span ⟨i,rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ x y => exact add_mem x y
  | smul c _ _ x => exact Submodule.smul_mem _ c x

lemma pick_shift (f : ℕ → K) [FiniteDimensional K (hull f)] :
    ∃ b : Basis (Fin (finrank K (hull f))) K (hull f),∀ i,∃ n,basisSeq f n=b i :=
  pick (Module.finBasis K (hull f)) _ (spans f)

end
end SigmaTone

/-! All natural evaluations of the shift characteristic polynomial lie in the constant field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
open Submodule
variable {I : Type} [Fintype I] [DecidableEq I] {W : Submodule K (ℕ → K)}
variable {E : Subfield K} {d k : ℕ}

variable (L : Scale E)

lemma Scale.iteration (u : hull f) (h : ∀ i,u.val i ∈ L.level d) (c : ℕ) :
    ∀ k : ℕ,∀ i, ((((c:K) • 1-T f)^k) u).val i ∈ L.level d := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k r =>
    intro i
    rw [pow_succ',Module.End.mul_apply]
    let v := (((c:K) • 1-T f)^k) u
    change (c:K)*v.val i-v.val (i+1) ∈ L.level d
    rw [← nsmul_eq_mul]
    exact (L.level _).sub_mem ((L.level _).nsmul_mem (r _) _) (r _)

lemma Scale.natural [FiniteDimensional K (hull f)] (h : ∀ i,f i ∈ L.level d) (c : ℕ) :
    (T f).charpoly.eval (c:K) ∈ E := by
  obtain ⟨b,p⟩ := pick_shift f
  obtain ⟨r,e⟩ := select b
  apply L.test (d:=d) _ b r e
  intro k j n
  apply L.iteration
  intro i
  obtain ⟨m,l⟩ := p j
  rw [← l]
  change ((S K)^m) f i ∈ L.level d
  rw [jump_pow]
  exact h _

end
end SigmaTone

/-! Determinant sampling and interpolation force the recurrence to descend to the constant field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
open Submodule
variable {I : Type} [Fintype I] [DecidableEq I] {W : Submodule K (ℕ → K)}
variable {E : Subfield K} {d k : ℕ}
open Polynomial

lemma interpolation [CharZero K] (P : K[X]) (h : ∀ n : ℕ,P.eval (n:K) ∈ E) :
    ∃ Q : E[X],Q.map (algebraMap E K)=P := by
  let t := Finset.range (P.natDegree+1)
  let r : ℕ → E := fun n => ⟨_,h n⟩
  have y : Set.InjOn (fun n : ℕ => (n:E)) t := Nat.cast_injective.injOn
  have z : Set.InjOn (fun n : ℕ => (n:K)) t := Nat.cast_injective.injOn
  refine ⟨Lagrange.interpolate t (fun n => (n:E)) r,?_⟩
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq t z
  · exact degree_map_le.trans_lt (Lagrange.degree_interpolate_lt r y)
  · apply degree_le_natDegree.trans_lt
    rw [show t.card=P.natDegree+1 from card_range _]
    exact_mod_cast (Nat.lt_succ_self _)
  intro i e
  rw [← map_natCast (algebraMap E K) i,eval_map_apply,Lagrange.eval_interpolate_at_node r y e,
    map_natCast]
  rfl

lemma Scale.descend [CharZero K] (L : Scale E) [FiniteDimensional K (hull f)]
    (h : ∀ i,f i ∈ L.level d) :
    ∃ Q : E[X],Q.Monic ∧ Q.map (algebraMap E K)=(T f).charpoly := by
  obtain ⟨Q,e⟩ := interpolation _ (L.natural h)
  exact ⟨Q,(monic_of_injective (algebraMap E K).injective)
    (by rw [e];exact LinearMap.charpoly_monic _),e⟩

end
end SigmaTone

/-! Cayley-Hamilton on the cyclic subspace, with scalar extension for the sequence. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
open Polynomial

lemma Tpow (u : hull f) (n : ℕ) :
    ((T f ^ n) u).val = (S K ^ n) u.val := by
  induction n with
  | zero => simp
  | succ n r =>
    rw [pow_succ',Module.End.mul_apply,pow_succ',Module.End.mul_apply,←r]
    rfl

lemma Tate (u : hull f) (P : K[X]) :
    ((aeval (T f) P) u).val = (aeval (S K) P) u.val := by
  induction P using Polynomial.induction_on' with
  | add p q r s => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,Submodule.coe_add,r,s]
  | monomial n a =>
    rw [aeval_monomial,aeval_monomial,Module.End.mul_apply,Module.End.mul_apply,← Tpow]
    rfl

lemma cayley (f : ℕ → K) [FiniteDimensional K (hull f)] :
    (aeval (S K) (T f).charpoly) f=0 := by
  have e := Tate (f:=f) ⟨f,start f⟩ (T f).charpoly
  rw [LinearMap.aeval_self_charpoly] at e
  exact e.symm

lemma lift_eval (r : ℕ → F) (P : F[X]) :
    (aeval (S K) (P.map (algebraMap F K))) (base K r)=
      base K ((aeval (S F) P) r) := by
  induction P using Polynomial.induction_on' with
  | add p q a b =>
    rw [Polynomial.map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,a,b]
    ext n; simp [base]
  | monomial i a =>
    rw [Polynomial.map_monomial,aeval_monomial,aeval_monomial,
      Module.End.mul_apply,Module.End.mul_apply]
    ext n
    change algebraMap F K a * (S K ^ i) (base K r) n =
      algebraMap F K (a*((S F ^ i) r n))
    rw [jump_pow,jump_pow,map_mul];rfl

end
end SigmaTone

/-! A primitive under any linear shift factor can be taken inside the original generalized eigenspace. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}

def primitive (x : K) (f : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => f n + x*primitive x f n

lemma integrate (x : K) (f : ℕ → K) : D x (primitive x f)=f := by
  ext n;rw [step,primitive,add_sub_cancel_right]

lemma preimage (x : K) (h : f∈Space y) : ∃ g,g∈Space y ∧ D x g=f := by
  by_cases e : x=y
  · subst x
    exact ⟨primitive y f,back (by rwa [integrate]),integrate _ _⟩
  obtain ⟨i,u⟩ := mem.mp h
  clear h
  induction i generalizing f with
  | zero =>
    rw [pow_zero,Module.End.one_apply] at u
    exact ⟨0,Submodule.zero_mem _,by rw [u,map_zero]⟩
  | succ i r =>
    obtain ⟨g,p,q⟩ := r (f:=D y f) (by simpa only [pow_succ,Module.End.mul_apply] using u)
    have z := mem.mpr ⟨i+1,u⟩
    refine ⟨(y-x)⁻¹ • (f-g),Submodule.smul_mem _ _ (sub_mem z p),?_⟩
    rw [map_smul,map_sub,q,show D x f-D y f=(y-x) • f by
      ext n; simp only [Pi.sub_apply,step,Pi.smul_apply,smul_eq_mul];ring]
    exact inv_smul_smul₀ (sub_ne_zero.mpr (Ne.symm e)) _

lemma Many.preimage (h : Many P f) (x : K) : ∃ g,Many P g ∧ D x g=f := by
  induction h with
  | zero => exact ⟨_,.zero,map_zero _⟩
  | mode l r =>
    obtain ⟨g,p,q⟩ := SigmaTone.preimage x r
    exact ⟨g,.mode l p,q⟩
  | add _ _ p q =>
    obtain ⟨g,i,j⟩ := p
    obtain ⟨k,u,v⟩ := q
    exact ⟨g+k,.add i u,by rw [map_add,j,v]⟩

end
end SigmaTone

/-! Splitting the annihilator gives algebraic modes plus a finitely supported transient. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
open Polynomial

def Series (F : Type) [Field F] [Algebra F K] (f : ℕ → K) :=
  ∃ h g,h ∈ Space (0:K) ∧ Many (Alg F) g ∧ f=h+g

lemma Series.mode (h : f∈Space x) (e : IsAlgebraic F x) : Series F f := by
  by_cases u : x=0
  · subst x; exact ⟨_,_,h,.zero,(add_zero _).symm⟩
  exact ⟨_,_,Submodule.zero_mem _,.mode (x:=Units.mk0 x u) e h,(zero_add _).symm⟩

lemma Series.add (h : Series F f) (t : Series F g) : Series F (f+g) := by
  obtain ⟨u,v,x,y,z⟩ := h
  obtain ⟨r,s,a,b,c⟩ := t
  exact ⟨_,_,add_mem x a,.add y b,by rw [z,c];abel⟩

lemma Series.restore (h : Series F (D x f)) (p : IsAlgebraic F x) : Series F f := by
  obtain ⟨u,v,a,b,d⟩ := h
  obtain ⟨r,s,e⟩ := preimage x a
  obtain ⟨t,m,j⟩ := b.preimage x
  have z : f-(r+t)∈Space x := back (by rw [map_sub,map_add,e,j,d,sub_self];exact zero_mem _)
  exact (sub_add_cancel f (r+t)) ▸ (Series.mode z p).add ⟨_,_,s,m,rfl⟩

lemma series_of_list (l : Multiset K) (h : ∀ x∈l,IsAlgebraic F x)
    (e : (aeval (S K) (l.map fun x => X-C x).prod) f=0) : Series F f := by
  induction l using Multiset.induction_on generalizing f with
  | empty =>
    simp at e
    exact ⟨_,_,Submodule.zero_mem _,.zero,by rw [e,zero_add]⟩
  | cons a l r =>
    rw [Multiset.map_cons,Multiset.prod_cons,mul_comm,map_mul,Module.End.mul_apply,
      map_sub,aeval_X,aeval_C] at e
    exact (r (fun x u => h x (Multiset.mem_cons_of_mem u)) e).restore (h a (by simp))

lemma series (p : F[X]) (m : p.Monic)
    (h : (p.map (algebraMap F K)).Splits)
    (e : (aeval (S K) (p.map (algebraMap F K))) f=0) : Series F f := by
  have j := m.map (algebraMap F K)
  rw [h.eq_prod_roots_of_monic j] at e
  apply series_of_list _ _ e
  intro x u
  have z := (Polynomial.mem_roots j.ne_zero).mp u
  rw [Polynomial.IsRoot,eval_map_algebraMap] at z
  exact ⟨p,m.ne_zero,z⟩

end
end SigmaTone

/-! Dropping a common transient preserves the link and keeps the valuation hypotheses when they hold on every tail. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
variable {A : ValuationSubring F} {B : ValuationSubring K}
variable {E : Type} [Field E] [Algebra E F] [Algebra E K] [IsScalarTower E F K]
variable {r s : ℕ → F}
open Filter

def slide (f : ℕ → K) (k : ℕ) := fun n => f (n+k)

lemma slide_eq (f : ℕ → K) (k : ℕ) : slide f k=(S K ^ k) f :=
  funext fun n => (jump_pow f n k).symm

lemma Many.later (h : Many P f) (k : ℕ) : Many P ((S K ^ k) f) := by
  induction k with
  | zero => simpa using h
  | succ k r => rw [pow_succ',Module.End.mul_apply];exact r.next

lemma Links.tail (l : Links f g) (k : ℕ) : Links (slide f k) (slide g k) := by
  intro i
  unfold slide
  rw [show i+1+k=i+k+1 by omega]
  exact l (i+k)

lemma Series.tail (h : Series F f) :
    ∀ᶠ k : ℕ in atTop, Many (Alg F) (slide f k) := by
  obtain ⟨t,u,a,b,d⟩ := h
  obtain ⟨j,e⟩ := mem.mp a
  simp only [D,zero_smul,sub_zero] at e
  filter_upwards [eventually_ge_atTop j] with k hk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [d,slide_eq,map_add,show (S K ^ (j+i)) t=0 by
    rw [add_comm,pow_add,Module.End.mul_apply,e,map_zero],zero_add]
  exact b.later _

lemma tail_base (r : ℕ → F) (k : ℕ) : slide (base K r) k=base K (slide r k) := rfl

theorem series_tail [FiniteDimensional F K] [IsGalois F K]
    (p : ∀ k,Law E (slide r k) (slide s k)) (l : Links r s)
    (h : Series E (base K r)) (t : Series E (base K s)) :
    ∃ k,Many Root (base K (slide r k)) ∧ Many Root (base K (slide s k)) := by
  obtain ⟨k,a,b⟩ := (h.tail.and t.tail).exists
  exact ⟨k,(p k).periodic (l.tail k) a b⟩

end
end SigmaTone

/-! A finite Galois splitting field suffices for both recurrences. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {F : Type} [Field F] [Algebra F K] {σ τ : K ≃ₐ[F] K}
open Polynomial
variable {E : Subfield F} {r s : ℕ → F} {d : ℕ}

variable [CharZero F] [FiniteDimensional F (hull r)] [FiniteDimensional F (hull s)]

lemma model (L : Scale E) (h : ∀ n,r n∈L.level d)
    (p : ((T r).charpoly.map (algebraMap F K)).Splits) : Series E (base K r) := by
  obtain ⟨Q,m,y⟩ := L.descend h
  have e := lift_eval (K:=K) r (T r).charpoly
  rw [cayley,show base K (0:ℕ → F)=0 by ext;simp [base]] at e
  rw [←y,Polynomial.map_map,← IsScalarTower.algebraMap_eq] at e p
  exact series Q m p e

theorem split_both (L : Scale E) (h : ∀ n,r n∈L.level d) (t : ∀ n,s n∈L.level d)
    (p : ∀ k,Law E (slide r k) (slide s k)) (l : Links r s) :
    ∃ k,Many Root (base ((T r).charpoly*(T s).charpoly).SplittingField (slide r k)) ∧
      Many Root (base ((T r).charpoly*(T s).charpoly).SplittingField (slide s k)) := by
  let M := ((T r).charpoly*(T s).charpoly).SplittingField
  let : IsGalois F M := {}
  have b := SplittingField.splits ((T r).charpoly*(T s).charpoly)
  rw [Polynomial.map_mul] at b
  have z := ((T r).charpoly_monic.map (algebraMap F M)).ne_zero
  have v := ((T s).charpoly_monic.map (algebraMap F M)).ne_zero
  apply series_tail (K:=M) p l
  · exact model L h (b.of_dvd (mul_ne_zero z v) (dvd_mul_right _ _))
  exact model L t (b.of_dvd (mul_ne_zero z v) (dvd_mul_left _ _))

end
end SigmaTone

/-! A common positive period for any two finite supports of roots of unity. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {p q d k : ℕ}

def Wheel (p : ℕ) (a : Kˣ) := (a:K)^p=1

lemma Wheel.scale (w : Wheel p a) (q : ℕ) : Wheel (p*q) a := by
  unfold Wheel at *
  rw [pow_mul,w,one_pow]

lemma Many.join (h : Many Root f) : ∃ p : ℕ,0< p ∧ Many (Wheel p) f := by
  induction h with
  | zero => exact ⟨1,one_pos,.zero⟩
  | mode h d => obtain ⟨p,z,y⟩ := h;exact ⟨p,z,.mode y d⟩
  | add _ _ l r =>
    obtain ⟨p,a,u⟩ := l
    obtain ⟨q,b,v⟩ := r
    exact ⟨p*q,mul_pos a b,.add (u.mono fun _ z => z.scale _) (v.mono fun x z => by
      rw [mul_comm]; exact z.scale _)⟩

lemma Many.both (h : Many Root f) (t : Many Root g) :
    ∃ p : ℕ,0< p ∧ Many (Wheel p) f ∧ Many (Wheel p) g := by
  obtain ⟨p,a,u⟩ := h.join
  obtain ⟨q,b,v⟩ := t.join
  exact ⟨p*q,mul_pos a b,u.mono fun _ z => z.scale _,v.mono fun x z => by
    rw [mul_comm];exact z.scale _⟩

def turn (K : Type) [Field K] (p : ℕ) := S K ^ p - 1

lemma turn_apply (f : ℕ → K) (p n : ℕ) : turn K p f n=f (n+p)-f n := by
  change (S K ^ p) f n-f n=_
  rw [jump_pow]

lemma eig_apply (h : D x f=0) (p n : ℕ) : f (n+p)=x^p*f n := by
  induction p with
  | zero => simp
  | succ p r =>
    rw [← Nat.add_assoc,pow_succ',mul_assoc,←r]
    exact sub_eq_zero.mp (congrFun h (n+p))

lemma turn_commute (x : K) (p : ℕ) : Commute (D x) (turn K p) := by
  change D x * turn K p = turn K p * D x
  ext f n
  simp only [Module.End.mul_apply,turn_apply,step]
  rw [show n+1+p=n+p+1 by omega]
  ring

lemma turn_zero (w : Wheel p a) (h : (D (a:K)^k) f=0) : (turn K p ^ k) f=0 := by
  induction k generalizing f with
  | zero => simpa using h
  | succ k r =>
    rw [pow_succ',Module.End.mul_apply] at h
    have y : (D (a:K)^k) (turn K p f)=0 := by
      rw [←Module.End.mul_apply,((turn_commute (a:K) p).pow_left k).eq,Module.End.mul_apply]
      ext n
      rw [turn_apply,eig_apply h,w,one_mul,sub_self,Pi.zero_apply]
    rw [pow_succ,Module.End.mul_apply]
    exact r y

end
end SigmaTone

/-! Finite sums of root-of-unity modes become quasipolynomial over the base field. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {a b : Kˣ} {P Q R : Kˣ → Prop}
variable {p q d k : ℕ}
variable {F : Type} [Field F] [Algebra F K]

lemma deeper (h : (turn K p ^ i) f=0) (z : i≤ d) : (turn K p ^ d) f=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le z
  rw [add_comm,pow_add,Module.End.mul_apply,h,map_zero]

lemma Many.pow_zero (h : Many (Wheel p) f) : ∃ i : ℕ,(turn K p ^ i) f=0 := by
  induction h with
  | zero => exact ⟨0,map_zero _⟩
  | mode p y => obtain ⟨_,e⟩ := mem.mp y;exact ⟨_,turn_zero p e⟩
  | add _ _ l r =>
    obtain ⟨i,z⟩ := l
    obtain ⟨j,e⟩ := r
    exact ⟨i+j,by rw [map_add,deeper z (Nat.le_add_right i j),deeper e (Nat.le_add_left j i),add_zero]⟩

lemma down_turn (r : ℕ → F) (p d : ℕ) :
    (turn K p ^ d) (base K r)=base K ((turn F p ^ d) r) := by
  induction d with
  | zero => simp
  | succ d y =>
    rw [pow_succ',Module.End.mul_apply,y,pow_succ',Module.End.mul_apply]
    ext n
    rw [turn_apply]
    simp only [base,turn_apply,map_sub]

lemma revert_zero {r : ℕ → F} (h : (turn K p ^ d) (base K r)=0) :
    (turn F p ^ d) r=0 := by
  rw [down_turn] at h
  ext n
  exact (map_eq_zero (algebraMap F K)).mp (congrFun h n)

def Quasi (f g : ℕ → K) :=
  ∃ k p d : ℕ,0< p ∧ (turn K p ^ d) (slide f k)=0 ∧ (turn K p ^ d) (slide g k)=0

lemma quasi_of {r s : ℕ → F} (h : Many Root (base K (slide r k)))
    (t : Many Root (base K (slide s k))) : Quasi r s := by
  obtain ⟨p,e,x,y⟩ := h.both t
  obtain ⟨i,z⟩ := x.pow_zero
  obtain ⟨j,u⟩ := y.pow_zero
  exact ⟨k,p,i+j,e,revert_zero (deeper z (Nat.le_add_right i j)),
    revert_zero (deeper u (Nat.le_add_left j i))⟩

end
end SigmaTone

/-! Valuative rigidity of two linearly recurrent sequences satisfying the prime-pair update. -/

namespace SigmaTone
noncomputable section
open Module End Finset
open scoped Classical
variable {K : Type} [Field K] {x y : K} {f g : ℕ → K} {i j n : ℕ}
variable {E : Subfield K} {d : ℕ}

theorem rigidity [CharZero K] (L : Scale E) (h : ∀ n,f n ∈ L.level d)
    (t : ∀ n,g n ∈ L.level d) [FiniteDimensional K (hull f)] [FiniteDimensional K (hull g)]
    (p : ∀ k,Law E (slide f k) (slide g k)) (l : Links f g) : Quasi f g := by
  obtain ⟨k,u,v⟩ := split_both L h t p l
  exact quasi_of u v

end
end SigmaTone

/-! Elementary multiplicative and additive estimates for rational height. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}

def ht (x : ℚ) := max x.num.natAbs x.den

lemma ht_mul (p q : ℚ) : ht (p*q) ≤ ht p*ht q := by
  have h := Height.mulHeight₁_mul_le p q
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold ht
  exact_mod_cast h

def inflate := 2 ^ Height.totalWeight ℚ

lemma ht_add (p q : ℚ) : ht (p+q) ≤ inflate*ht p*ht q := by
  have h := Height.mulHeight₁_add_le p q
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold ht inflate
  exact_mod_cast h

lemma ht_pow (p : ℚ) (k : ℕ) : ht (p^k) = ht p ^ k := by
  have h := Height.mulHeight₁_pow p k
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold ht
  exact_mod_cast h

lemma ht_neg (p : ℚ) : ht (-p) = ht p := by simp [ht]

lemma ht_inv (p : ℚ) : ht p⁻¹ = ht p := by
  have h := Height.mulHeight₁_inv p
  simp only [Rat.mulHeight₁_eq_max] at h
  unfold ht
  exact_mod_cast h

lemma ht_abs (p : ℚ) : |p| ≤ (ht p:ℚ) := by
  have d : (1:ℚ) ≤ p.den := by exact_mod_cast p.den_pos
  have a := (show p.num.natAbs ≤ ht p from le_max_left _ _)
  calc
    |p| = |(p.num:ℚ)|/p.den := by rw [←abs_of_nonneg (Nat.cast_nonneg p.den : (0:ℚ)≤_),←abs_div,Rat.num_div_den]
    _ ≤ |(p.num:ℚ)| := div_le_self (abs_nonneg _) d
    _ ≤ _ := by exact_mod_cast (show |p.num| ≤ (ht p:ℤ) by rw [←Int.natCast_natAbs]; exact_mod_cast a)

lemma bound_two (h : a^(2*k)< n) (g : b^(2*k)< n) : (a*b)^k < n := by
  rcases le_total a b with t|t
  · exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_right b t) k)
      (by rwa [← sq,← pow_mul])
  exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left a t) k)
    (by rwa [← sq,← pow_mul])

end
end SigmaTone

/-! The constant field at a diverging scale, in a rational ultrapower. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}

abbrev U (u : Ultrafilter ℕ) := Germ (u : Filter ℕ) ℚ

def Tiny (u : Ultrafilter ℕ) (N : ℕ → ℕ) (r : ℕ → ℚ) :=
  ∀ k : ℕ,∀ᶠ i in u,ht (r i)^k < N i

lemma Tiny.add (h : Tiny u N r) (g : Tiny u N s) (l : Tendsto N u atTop) :
    Tiny u N (r+s) := by
  intro i
  filter_upwards [l.eventually (eventually_gt_atTop (inflate^(2*(2*i)))),
    h (2*(2*i)),g (2*i)] with n t y z
  rw [Pi.add_apply]
  exact (Nat.pow_le_pow_left (ht_add _ _) _).trans_lt (bound_two (bound_two t y) z)

lemma Tiny.mul (h : Tiny u N r) (g : Tiny u N s) : Tiny u N (r*s) := by
  intro i
  filter_upwards [h (2*i),g (2*i)] with n x y
  rw [Pi.mul_apply]
  exact (Nat.pow_le_pow_left (ht_mul _ _) _).trans_lt (bound_two x y)

lemma Tiny.const (l : Tendsto N u atTop) (q : ℚ) : Tiny u N (fun _ => q) :=
  fun _ => l.eventually (eventually_gt_atTop _)

lemma Tiny.neg (h : Tiny u N r) : Tiny u N (-r) := by
  intro i;simpa only [Pi.neg_apply,ht_neg] using h i

lemma Tiny.inv (h : Tiny u N r) : Tiny u N r⁻¹ := by
  intro i;simpa only [Pi.inv_apply,ht_inv] using h i

def little (l : Tendsto N u atTop) : Subfield (U u) where
  carrier := {x | ∃ r : ℕ → ℚ,(r:U u)=x ∧ Tiny u N r}
  zero_mem' := ⟨_,rfl,Tiny.const l 0⟩
  one_mem' := ⟨_,rfl,Tiny.const l 1⟩
  add_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨s,rfl,g⟩
    exact ⟨_,Germ.coe_add _ _,h.add g l⟩
  mul_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨s,rfl,g⟩
    exact ⟨_,Germ.coe_mul _ _,h.mul g⟩
  neg_mem' := by
    rintro _ ⟨r,rfl,h⟩
    exact ⟨_,Germ.coe_neg _,h.neg⟩
  inv_mem' := by
    rintro _ ⟨r,rfl,h⟩
    exact ⟨_,Germ.coe_inv _,h.inv⟩

lemma mem_little {l : Tendsto N u atTop} : (r:U u) ∈ little l ↔ Tiny u N r := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,h⟩ k
  filter_upwards [Germ.coe_eq.mp e,h k] with i v t
  rwa [←v]

end
end SigmaTone

/-! Integer-valued germs with a fixed polynomial bound form the levels of a multiplicative filtration. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}

def Budget (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) (r : ℕ → ℚ) :=
  ∃ C : ℕ,∀ᶠ i in u,∃ z : ℤ,r i=(z:ℚ) ∧ z.natAbs≤ C*N i^d

lemma Budget.add (h : Budget u N d r) (g : Budget u N d s) : Budget u N d (r+s) := by
  obtain ⟨a,t⟩ := h
  obtain ⟨b,y⟩ := g
  refine ⟨a+b,?_⟩
  filter_upwards [t,y] with i j k
  obtain ⟨x,c,e⟩ := j
  obtain ⟨z,f,p⟩ := k
  exact ⟨x+z,by rw [Pi.add_apply,c,f,Int.cast_add],by
    rw [add_mul];exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add e p)⟩

lemma Budget.neg (h : Budget u N d r) : Budget u N d (-r) := by
  obtain ⟨a,t⟩ := h
  refine ⟨a,?_⟩
  filter_upwards [t] with i j
  obtain ⟨x,c,e⟩ := j
  exact ⟨-x,by rw [Pi.neg_apply,c,Int.cast_neg],by rwa [Int.natAbs_neg]⟩

lemma Budget.mul (h : Budget u N d r) (g : Budget u N k s) : Budget u N (d+k) (r*s) := by
  obtain ⟨a,t⟩ := h
  obtain ⟨b,y⟩ := g
  refine ⟨a*b,?_⟩
  filter_upwards [t,y] with i j l
  obtain ⟨x,c,e⟩ := j
  obtain ⟨z,f,p⟩ := l
  exact ⟨x*z,by rw [Pi.mul_apply,c,f,Int.cast_mul],by
    rw [Int.natAbs_mul,pow_add,mul_mul_mul_comm a b];exact Nat.mul_le_mul e p⟩

def level (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) : AddSubgroup (U u) where
  carrier := {x | ∃ r : ℕ → ℚ,(r:U u)=x ∧ Budget u N d r}
  zero_mem' := ⟨fun _ => 0,rfl,0,Eventually.of_forall fun _ => ⟨0,by simp,by simp⟩⟩
  add_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨s,rfl,g⟩
    exact ⟨_,Germ.coe_add _ _,h.add g⟩
  neg_mem' := by
    rintro _ ⟨r,rfl,h⟩
    exact ⟨_,Germ.coe_neg _,h.neg⟩

lemma mem_level : (r:U u) ∈ level u N d ↔ Budget u N d r := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,e,a,h⟩
  refine ⟨a,?_⟩
  filter_upwards [Germ.coe_eq.mp e,h] with i v t
  rwa [←v]

end
end SigmaTone

/-! The height of powers detects the constant field even with an unknown but fixed multiplier. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}

lemma ne_of_germ (nz : (r:U u)≠0) : ∀ᶠ i in u,r i≠0 :=
  Ultrafilter.eventually_not.mpr fun e => nz (Germ.coe_eq.mpr e)

lemma Budget.bound (l : Tendsto N u atTop) (p : Budget u N d r) :
    ∀ᶠ i in u,ht (r i) ≤ N i^(d+1) := by
  obtain ⟨c,h⟩ := p
  filter_upwards [h,l.eventually (eventually_ge_atTop c),l.eventually (eventually_ge_atTop 1)]
    with i e y t
  obtain ⟨z,r,b⟩ := e
  rw [r,ht,Rat.num_intCast,Rat.den_intCast,pow_succ']
  exact max_le (b.trans (Nat.mul_le_mul_right _ y)) (one_le_mul_of_one_le_of_one_le t (one_le_pow₀ t))

lemma test_rat (h : p≠0) (m : 1< n)
    (a : ht p ≤ n^d) (b : ht (p*q^(k*(d+d+1))) ≤ n^d) :
    ht q^k< n := by
  by_contra! r
  have z := ht_mul p⁻¹ (p*q^(k*(d+d+1)))
  rw [inv_mul_cancel_left₀ h,ht_inv,ht_pow,pow_mul] at z
  have e := (Nat.pow_le_pow_left r (d+d+1)).trans (z.trans (Nat.mul_le_mul a b))
  rw [← pow_add] at e
  exact (pow_lt_pow_right₀ m (by omega : d+d< d+d+1)).not_ge e

lemma detect (l : Tendsto N u atTop) (nz : (r:U u) ≠ 0)
    (h : ∀ n : ℕ,(r:U u)*(s:U u)^n ∈ level u N d) : (s:U u)∈little l := by
  apply mem_little.mpr
  intro k
  have y : Budget u N d r := mem_level.mp (by simpa using h 0)
  have b (n : ℕ) : Budget u N d (r*s^n) := mem_level.mp (by rw [Germ.coe_mul,Germ.coe_pow];exact h n)
  filter_upwards [ne_of_germ nz,l.eventually (eventually_gt_atTop 1),y.bound l,
    (b (k*((d+1)+(d+1)+1))).bound l] with i n r t a
  exact test_rat n r t a

def scale (l : Tendsto N u atTop) : Scale (little l) where
  level := level u N
  one := ⟨fun _ => 1,rfl,1,Eventually.of_forall fun _ => ⟨1,by simp,by simp⟩⟩
  mul := by rintro _ _ _ _ ⟨r,rfl,h⟩ ⟨s,rfl,g⟩;exact ⟨_,Germ.coe_mul _ _,h.mul g⟩
  detect := by
    intro d x y
    induction x,y using Germ.inductionOn₂ with
    | _ r s => exact detect l

end
end SigmaTone

/-! The convex hull of the constant field is a valuation subring avoiding all terms above the scale. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}

def arch {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (E : Subfield K) :
    ValuationSubring K where
  carrier := {x | ∃ y ∈ E, |x| ≤ y}
  zero_mem' := ⟨0,zero_mem _,le_of_eq (abs_zero)⟩
  one_mem' := ⟨1,one_mem _,le_of_eq (abs_one)⟩
  add_mem' := by
    rintro a b ⟨x,p,e⟩ ⟨y,q,d⟩
    exact ⟨_,add_mem p q,(abs_add_le a b).trans (add_le_add e d)⟩
  neg_mem' := by
    rintro a ⟨x,p,e⟩; exact ⟨x,p,by rwa [abs_neg]⟩
  mul_mem' := by
    rintro a b ⟨x,p,e⟩ ⟨y,q,d⟩
    exact ⟨_,mul_mem p q,by rw [abs_mul];exact mul_le_mul e d (abs_nonneg _) ((abs_nonneg a).trans e)⟩
  mem_or_inv_mem' := by
    intro x
    rcases le_total |x| 1 with h|h
    · exact Or.inl ⟨_,one_mem _,h⟩
    exact Or.inr ⟨_,one_mem _,by rw [abs_inv];exact inv_le_one_of_one_le₀ h⟩

lemma arch_has {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {E : Subfield K}
    {x : K} (e : x ∈ E) : x ∈ arch E := by
  refine ⟨|x|,?_,le_rfl⟩
  rcases abs_choice x with p|p
  · rwa [p]
  rw [p];exact neg_mem e

lemma arch_out (l : Tendsto N u atTop) (h : ∀ᶠ i in u,(N i:ℚ) ≤ r i) :
    (r:U u) ∉ arch (little l) := by
  rintro ⟨x,⟨s,rfl,t⟩,e⟩
  have b := Germ.coe_le.mp ((le_abs_self _).trans e)
  obtain ⟨i,y,z,d⟩ := (h.and (b.and (t 1))).exists
  rw [pow_one] at d
  have c : (N i:ℚ) ≤ ht (s i) := y.trans (z.trans ((le_abs_self _).trans (ht_abs _)))
  exact d.not_ge (by exact_mod_cast c)

end
end SigmaTone

/-! Every moving rational prime defines a valuation subring on the ultrapower. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}

lemma either_denom (e : n.Prime) (p : ℚ) : ¬n ∣ p.den ∨ ¬n ∣ (p⁻¹).den := by
  by_cases t : n ∣ p.den
  · right
    rw [Rat.den_inv]
    split
    · exact e.not_dvd_one
    intro y
    exact e.not_dvd_one (p.reduced.gcd_eq_one ▸ Nat.dvd_gcd y t)
  exact Or.inl t

def Good (u : Ultrafilter ℕ) (π : ℕ → ℕ) (r : ℕ → ℚ) := ∀ᶠ i in u,¬π i ∣ (r i).den

def place (e : ∀ᶠ i in u,(π i).Prime) : ValuationSubring (U u) where
  carrier := {x | ∃ r : ℕ → ℚ,(r:U u)=x ∧ Good u π r}
  one_mem' := ⟨fun _ => 1,rfl,e.mono fun i h => by simpa using h.not_dvd_one⟩
  zero_mem' := ⟨fun _ => 0,rfl,e.mono fun i h => by simpa using h.not_dvd_one⟩
  neg_mem' := by
    rintro _ ⟨r,rfl,h⟩
    exact ⟨-r,Germ.coe_neg _,by simpa [Good] using h⟩
  add_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨s,rfl,j⟩
    refine ⟨r+s,Germ.coe_add _ _,?_⟩
    unfold Good at *
    filter_upwards [e,h,j] with i a b c
    exact fun t => (a.dvd_mul.mp (t.trans (Rat.add_den_dvd _ _))).elim b c
  mul_mem' := by
    rintro _ _ ⟨r,rfl,h⟩ ⟨s,rfl,j⟩
    refine ⟨r*s,Germ.coe_mul _ _,?_⟩
    unfold Good at *
    filter_upwards [e,h,j] with i a b c
    exact fun t => (a.dvd_mul.mp (t.trans (Rat.mul_den_dvd _ _))).elim b c
  mem_or_inv_mem' := by
    intro x
    induction x using Germ.inductionOn with
    | _ r =>
      by_cases t : Good u π r
      · exact Or.inl ⟨_,rfl,t⟩
      refine Or.inr ⟨r⁻¹,Germ.coe_inv _,?_⟩
      unfold Good at *
      filter_upwards [e,Ultrafilter.eventually_not.mpr t] with i a b
      exact (either_denom a _).resolve_left b

lemma mem_place {e : ∀ᶠ i in u,(π i).Prime} : (r:U u) ∈ place e ↔ Good u π r := by
  refine ⟨?_,fun h => ⟨r,rfl,h⟩⟩
  rintro ⟨s,z,h⟩
  unfold Good at *
  filter_upwards [Germ.coe_eq.mp z,h] with i a b
  rwa [←a]

end
end SigmaTone

/-! A rational germ with square different from one is detected by a finite place. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}

lemma denom_prime (q : ℚ) (h : q^2≠1) :
    ∃ b : ℕ,b.Prime ∧ (q ≠ 0 → b ∣ q.den ∨ b ∣ q⁻¹.den) := by
  by_cases z : q=0
  · exact ⟨2,Nat.prime_two,fun y => (y z).elim⟩
  by_cases e : q.den=1
  · have t : q.num.natAbs≠1 := by
      intro u
      apply h
      have v := (Rat.num_div_den q).symm
      rw [e,Nat.cast_one,div_one] at v
      rcases Int.natAbs_eq_iff.mp u with k|k <;> rw [v,k] <;> norm_num
    obtain ⟨b,w,y⟩ := Nat.exists_prime_and_dvd t
    refine ⟨b,w,fun _ => Or.inr ?_⟩
    rw [Rat.den_inv]
    split
    next m => exact (z (by rwa [←Rat.num_eq_zero])).elim
    exact y
  obtain ⟨b,w,y⟩ := Nat.exists_prime_and_dvd e
  exact ⟨b,w,fun _ => Or.inl y⟩

lemma detect_place (h : (r:U u)^2 ≠ 1) :
    ∃ (π : ℕ → ℕ) (e : ∀ᶠ i in u,(π i).Prime),(place e).valuation (r:U u) ≠ 1 := by
  have t : ∀ᶠ i in u,(r i)^2 ≠ 1 := by
    apply Ultrafilter.eventually_not.mpr
    intro w
    apply h
    rw [←Germ.coe_pow]
    exact Germ.coe_eq.mpr w
  have j (i : ℕ) : ∃ b : ℕ,b.Prime ∧
      ((r i)^2 ≠ 1 → r i ≠ 0 → b ∣ (r i).den ∨ b ∣ (r i)⁻¹.den) := by
    by_cases y : (r i)^2 ≠ 1
    · obtain ⟨b,w,k⟩ := denom_prime _ y;exact ⟨b,w,fun _ => k⟩
    exact ⟨2,Nat.prime_two,fun k => (y k).elim⟩
  choose π p v using j
  let e := Eventually.of_forall (f:=(u : Filter ℕ)) p
  refine ⟨π,e,fun z => ?_⟩
  have y : (r:U u)≠0 := by intro x;rw [x,map_zero] at z;exact zero_ne_one z
  obtain ⟨a,b⟩ := (unit_iff _ _ y).mp z
  rw [← Germ.coe_inv] at b
  obtain ⟨i,k,c,l,m⟩ := (t.and ((ne_of_germ y).and
    ((mem_place.mp a).and (mem_place.mp b)))).exists
  exact (v i k c).elim l m

end
end SigmaTone

/-! A large prime avoids the archimedean ring and is a unit at every smaller moving prime. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}

def ofNat (u : Ultrafilter ℕ) (r : ℕ → ℕ) : U u :=
  ((fun i => (r i:ℚ)) : U u)

def seq (u : Ultrafilter ℕ) (X : ℕ → ℕ → ℕ) (n : ℕ) := ofNat u (fun i => X i n)

def High (u : Ultrafilter ℕ) (N : ℕ → ℕ) (x : U u) :=
  ∃ a : ℕ → ℕ,ofNat u a=x ∧ ∀ᶠ i in u,(a i).Prime ∧ N i < a i

lemma High.far {x : U u} (h : High u N x) (l : Tendsto N u atTop) : x ∉ arch (little l) := by
  obtain ⟨a,rfl,t⟩ := h
  exact arch_out l (t.mono (fun i z => Nat.cast_le.mpr z.2.le))

lemma high_good {a : ℕ → ℕ} (h : ∀ᶠ i in u,(a i).Prime ∧ N i < a i)
    (e : ∀ᶠ i in u,(π i).Prime) (t : ∀ᶠ i in u,π i< N i) :
    (place e).valuation (ofNat u a)=1 := by
  have n : ofNat u a≠0 := by
    intro w
    obtain ⟨i,p,z⟩ := (h.and (Germ.coe_eq.mp w)).exists
    exact p.1.ne_zero (Nat.cast_eq_zero (R:=ℚ) |>.mp z)
  apply (unit_iff _ _ n).mpr
  unfold ofNat
  rw [← Germ.coe_inv]
  constructor
  · apply mem_place.mpr
    unfold Good
    filter_upwards [e] with i p
    rw [Rat.den_natCast];exact p.not_dvd_one
  apply mem_place.mpr
  unfold Good
  filter_upwards [h,e,t] with i p y z
  change ¬π i ∣ (a i:ℚ)⁻¹.den
  rw [Rat.den_inv,Rat.num_natCast]
  split
  · exact y.not_dvd_one
  rw [Int.natAbs_natCast]
  exact fun d => (z.trans p.2).ne' ((p.1.dvd_iff_eq y.ne_one).mp d)

lemma High.local_unit {x : U u} (h : High u N x)
    (e : ∀ᶠ i in u,(π i).Prime) (t : ∀ᶠ i in u,π i< N i) :
    (place e).valuation x=1 := by
  obtain ⟨_,rfl,p⟩ := h
  exact high_good p e t

lemma large_place (l : Tendsto N u atTop) (e : ∀ᶠ i in u,(π i).Prime)
    (t : ∀ᶠ i in u,N i≤π i) (a : little l) :
    algebraMap (little l) (U u) a ∈ place e := by
  obtain ⟨x,⟨r,rfl,z⟩⟩ := a
  apply (mem_place (r:=r)).mpr
  unfold Good
  filter_upwards [t,z 1] with i h u
  rw [pow_one] at u
  exact fun d => (u.trans_le h).not_ge ((Nat.le_of_dvd (r i).den_pos d).trans (le_max_right _ _))

end
end SigmaTone

/-! The valuation tests hold for primes above a diverging scale, hence for each fixed tail. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {p q : ℚ} {a b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}

lemma high_law (l : Tendsto N u atTop) (h : ∀ n,High u N (f n)) (t : ∀ n,High u N (g n)) :
    Law (little l) f g := by
  constructor
  · exact ⟨arch (little l),fun x => arch_has x.property,fun n => (h n).far l,fun n => (t n).far l⟩
  intro x
  induction x using Germ.inductionOn with
  | _ r =>
    intro a p
    by_contra e
    obtain ⟨π,y,b⟩ := detect_place e
    by_cases w : ∀ᶠ i in u,π i< N i
    · exact b (p (place y) (fun n => (h n).local_unit y w) (fun n => (t n).local_unit y w))
    have z : ∀ᶠ i in u,N i≤π i := (Ultrafilter.eventually_not.mpr w).mono (fun _ r => not_lt.mp r)
    have i : (r:U u)≠0 := by
      have k : ∀ᶠ i in u,(2:ℕ)< N i := l.eventually (eventually_gt_atTop 2)
      have d := Eventually.of_forall (f:=(u : Filter ℕ)) fun _ => Nat.prime_two
      have j := p (place (π:=fun _ => 2) d)
        (fun n => (h n).local_unit d k) (fun n => (t n).local_unit d k)
      intro v
      rw [v,map_zero] at j
      exact zero_ne_one j
    exact b (trivial_alg (large_place l y z) a i)

lemma seq_level (h : ∀ᶠ i in u,X i n ≤ N i ^ d) : seq u X n ∈ level u N d := by
  apply mem_level.mpr
  refine ⟨1,h.mono fun i e => ⟨X i n,by simp,by simpa using e⟩⟩

theorem high_quasi (l : Tendsto N u atTop)
    (h : ∀ n,∀ᶠ i in u,(X i n).Prime ∧ N i< X i n ∧ X i n≤ N i^d)
    (t : ∀ n,∀ᶠ i in u,(Y i n).Prime ∧ N i< Y i n ∧ Y i n≤ N i^d)
    [FiniteDimensional (U u) (hull (seq u X))] [FiniteDimensional (U u) (hull (seq u Y))]
    (v : Links (seq u X) (seq u Y)) : Quasi (seq u X) (seq u Y) := by
  apply rigidity (d:=d) (scale l) _ _ _ v
  · intro i;exact seq_level ((h i).mono fun _ a => a.2.2)
  · intro i;exact seq_level ((t i).mono fun _ a => a.2.2)
  intro k
  exact high_law l (fun i => ⟨_,rfl,(h (i+k)).mono fun _ r => ⟨r.1,r.2.1⟩⟩)
    (fun i => ⟨_,rfl,(t (i+k)).mono fun _ r => ⟨r.1,r.2.1⟩⟩)

end
end SigmaTone

/-! Newton interpolation on an individual finite window of rational values. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

lemma newton (f : ℕ → ℚ) (p n j : ℕ) :
    f (j+p*n) = ∑ i ∈ range (n+1),((turn ℚ p ^ i) f) j*n.choose i := by
  let M := S ℚ ^ p
  have t := (Commute.one_right (M-1)).add_pow n
  rw [sub_add_cancel] at t
  have e : f (j+p*n)=(M^n) f j := by rw [←jump_pow f j (p*n),pow_mul]
  rw [e,t,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [one_pow,mul_one,Module.End.mul_apply,←nsmul_one,LinearMap.smul_apply,Module.End.one_apply,
    map_nsmul,Pi.smul_apply,nsmul_eq_mul,mul_comm]
  rfl

lemma local_expand (f : ℕ → ℚ) (p n j d : ℕ)
    (h : ∀ i ≤ n,d≤ i → ((turn ℚ p ^ i) f) j=0) :
    (expandAt d (fun i => ((turn ℚ p ^ i) f) j)).eval (n:ℚ) = f (j+p*n) := by
  rw [expand_eval,newton f p n j]
  rcases le_total d (n+1) with a|a
  · apply sum_subset (range_mono a)
    intro i e l
    rw [h i (Nat.le_of_lt_succ (mem_range.mp e)) (le_of_not_gt (mt mem_range.mpr l)),zero_mul]
  symm
  apply sum_subset (range_mono a)
  intro i _ e
  rw [Nat.choose_eq_zero_of_lt (le_of_not_gt (mt mem_range.mpr e) : n+1≤ i),Nat.cast_zero,mul_zero]

def seqRat (X : ℕ → ℕ → ℕ) (m k : ℕ) := slide (fun i => (X m i:ℚ)) k

lemma turn_eval (u : Ultrafilter ℕ) (X : ℕ → ℕ → ℕ) (p i k j : ℕ) :
    ((turn (U u) p ^ i) (slide (seq u X) k)) j =
      ((fun m => ((turn ℚ p ^ i) (seqRat X m k)) j) : U u) := by
  induction i generalizing j with
  | zero => rw [pow_zero,pow_zero];rfl
  | succ i r =>
    simp only [pow_succ',Module.End.mul_apply,turn_apply,r]
    rfl

end
end SigmaTone

/-! Quasipolynomiality in the limit supplies polynomial tables in a fixed finite window. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

lemma through {P : ℕ → ℕ → Prop} (k : ℕ) (h : ∀ i≤ k,∀ᶠ n in u,P i n) :
    ∀ᶠ n in u,∀ i≤ k,P i n := by
  simpa only [Finset.mem_range,Nat.lt_succ_iff] using
    (eventually_all_finset (Finset.range (k+1)) (l:=(u:Filter ℕ)) (p:=P)).mpr
      (fun i e => h i (Nat.le_of_lt_succ (mem_range.mp e)))

lemma positive_table (h : (turn (U u) p ^ d) (slide (seq u X) k)=0) :
    ∀ᶠ m in u,∃ A, Table d p k (X m) A := by
  have s : ∀ᶠ m in u,∀ j≤ p,∀ i≤ p+3*d+1,d≤ i → ((turn ℚ p ^ i) (seqRat X m k)) j=0 := by
    apply through
    intro j _
    apply through
    intro i _
    by_cases e : d≤ i
    · have v := congrFun (deeper h e) j
      rw [turn_eval] at v
      exact (Germ.coe_eq.mp v).mono fun _ z _ => z
    exact Eventually.of_forall fun _ a => (e a).elim
  filter_upwards [s] with m r
  let A (j : ℕ) := expandAt d (fun i => ((turn ℚ p^i) (seqRat X m k)) j)
  refine ⟨A,fun _ => expand_degree _ _,fun j z n e => ?_⟩
  have w := local_expand (seqRat X m k) p n j d (fun i y => r j z i (y.trans e))
  unfold A
  rw [w]
  unfold seqRat slide
  rw [show j+p*n+k=k+j+p*n by omega]

lemma tables {A Q : ℕ → Polynomial ℚ} (w : 0< p)
    (h : Table d p k a A) (y : Table d p k q Q)
    (r : ∀ i≤ horizon k d p,(a i).Prime ∧ (q i).Prime ∧ p+1< a i ∧ p+1< q i)
    (s : ∀ i< horizon k d p,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) : False := by
  have c (i : ℕ) (l : i < p) : SigmaTranslatedPrimePure.Large p (A i) ∧
      SigmaTranslatedPrimePure.Large p (Q i) :=
    ⟨h.big (fun i w => ⟨(r i w).1,(r i w).2.2.1⟩) l.le,
      y.big (fun i w => ⟨(r i w).2.1,(r i w).2.2.2⟩) l.le⟩
  have f := fun j z => h.rule y s (i:=j) z
  exact SigmaTranslatedPrimePure.impossible
    ⟨w,c,f,h.back y,SigmaRecurrencePure.active w c f (h.back y)⟩

end
end SigmaTone

/-! No pair of recurrent sequences in the ultrapower can realize an infinite prime chain of bounded log-height ratio. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

def Pair (a q : ℕ → ℕ) (i : ℕ) :=
  a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)

def Track (u : Ultrafilter ℕ) (N : ℕ → ℕ) (d : ℕ) (X : ℕ → ℕ → ℕ) :=
  ∀ n,∀ᶠ i in u,(X i n).Prime ∧ N i< X i n ∧ X i n≤ N i^d

lemma link (r : ∀ n,∀ᶠ i in u,Pair (X i) (Y i) n) : Links (seq u X) (seq u Y) := by
  intro n
  apply (Germ.coe_eq (f:=fun i => (X i (n+1):ℚ)*(Y i (n+1):ℚ)^2+1)
    (g:=fun i => ((X i n:ℚ)+1)*((Y i n:ℚ)^2+(Y i n:ℚ)+1))).mpr
  filter_upwards [r n] with i t
  unfold Pair at t
  exact_mod_cast t

theorem impossible (l : Tendsto N u atTop)
    (h : Track u N d X) (t : Track u N d Y)
    (v : ∀ n,∀ᶠ i in u,Pair (X i) (Y i) n)
    [FiniteDimensional (U u) (hull (seq u X))]
    [FiniteDimensional (U u) (hull (seq u Y))] : False := by
  obtain ⟨k,p,j,e,x,y⟩ := high_quasi l h t (link v)
  have r : ∀ᶠ m in u,∀ n≤ horizon k j p,
      (X m n).Prime ∧ (Y m n).Prime ∧ p+1< X m n ∧ p+1< Y m n ∧ Pair (X m) (Y m) n := by
    apply through
    intro n _
    filter_upwards [h n,t n,v n,l.eventually (eventually_ge_atTop (p+1))] with i a b c d
    exact ⟨a.1,b.1,d.trans_lt a.2.1,d.trans_lt b.2.1,c⟩
  obtain ⟨m,⟨A,z⟩,⟨Q,w⟩,b⟩ := ((positive_table x).and ((positive_table y).and r)).exists
  exact tables e z w (fun i s => ⟨(b i s).1,(b i s).2.1,(b i s).2.2.1,(b i s).2.2.2.1⟩)
    (fun i p => (b i p.le).2.2.2.2)

end
end SigmaTone

/-! Fixed-order rational recurrences transfer to finite-dimensional shift spans. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

def Recur {K : Type} [Field K] (a : Fin d → K) (x : ℕ → K) :=
  ∀ i, x (i+d)=∑ j,a j*x (i+j.val)

lemma Recur.span {K : Type} [Field K] {a : Fin d → K} {x : ℕ → K} (h : Recur a x) :
    FiniteDimensional K (hull x) := by
  let v : Fin d → ℕ → K := fun j => (S K ^ j.val) x
  let W := Submodule.span K (Set.range v)
  have b (n : ℕ) : (S K ^ n) x∈W := by
    induction n using Nat.strong_induction_on with
    | h n r =>
      by_cases c : n< d
      · exact Submodule.subset_span ⟨⟨n,c⟩,rfl⟩
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp c)
      have y : (S K ^ (d+i)) x=∑ j,a j • ((S K ^ (i+j.val)) x) := by
        ext k
        rw [jump_pow,show k+(d+i)=k+i+d by omega,h,Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Pi.smul_apply,smul_eq_mul,jump_pow,Nat.add_assoc]
      rw [y]
      exact W.sum_mem fun j _ => W.smul_mem _ (r _ (by have := j.isLt;omega))
  have eq : hull x=W := by
    apply le_antisymm
    · exact Submodule.span_le.mpr (by rintro _ ⟨m,rfl⟩;exact b m)
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact gen x i.val)
  rw [eq]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

lemma germ_sum {I : Type} (u : Ultrafilter ℕ) (s : Finset I) (x : I → ℕ → ℚ) :
    ((fun i => ∑ j∈s,x j i) : U u) = ∑ j∈s,(x j : U u) := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert a s e y =>
    simp only [sum_insert e,←y]
    rfl

def coeffs (u : Ultrafilter ℕ) (c : ℕ → Fin d → ℚ) (j : Fin d) : U u :=
  ((fun i => c i j) : U u)

lemma recur_of {c : ℕ → Fin (d+1) → ℚ}
    (h : ∀ n,∀ᶠ i in u, atStep (c i) (X i) n) : Recur (coeffs u c) (seq u X) := by
  intro n
  have p : seq u X (n+(d+1)) =
      ((fun i => ∑ j,c i j*(X i (n+j.val):ℚ)) : U u) := Germ.coe_eq.mpr (h n)
  rw [p,germ_sum u univ (fun j i => c i j*(X i (n+j.val):ℚ))]
  rfl

end
end SigmaTone

/-! A fixed horizon, independent of the size of the box and of all recurrence coefficients. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

def PrimeBox (D N L : ℕ) (a : ℕ → ℕ) :=
  ∀ i ≤ L,(a i).Prime ∧ N < a i ∧ a i ≤ N^D

theorem threshold (D d b : ℕ) : ∃ L : ℕ,∀ N ≥ L,
    ∀ (a q : ℕ → ℕ) (c : Fin (d+1) → ℚ) (e : Fin (b+1) → ℚ),
      PrimeBox D N L a → PrimeBox D N L q → (∀ i< L,Pair a q i) →
      Follows c a L → Follows e q L → False := by
  by_contra! v
  choose N z X Y c e h t l r s using v
  let u := hyperfilter ℕ
  have high (n : ℕ) : ∀ᶠ i in u,n< i :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop n)
  have w : Tendsto N u atTop := tendsto_atTop.2 fun n =>
    (high n).mono fun i y => y.le.trans (z i)
  have a := recur_of (u:=u) (X:=X) (c:=c) fun n => (high n).mono fun i y => r i n y
  have q := recur_of (u:=u) (X:=Y) (c:=e) fun n => (high n).mono fun i y => (s i).1 n y
  let : FiniteDimensional (U u) (hull (seq u X)) := a.span
  let : FiniteDimensional (U u) (hull (seq u Y)) := q.span
  exact impossible (X:=X) (Y:=Y) (d:=D) w
    (fun n => (high n).mono fun i y => h i n y.le)
    (fun n => (high n).mono fun i y => t i n y.le)
    (fun n => (high n).mono fun i y => l i n y)

lemma short_box {D N L : ℕ} (h : PrimeBox D N L a) (t : PrimeBox D N L q)
    (l : ∀ i< L,Pair a q i) : L≤ N^D*(N^D)^2 := by
  have e (i : ℕ) (p : i≤ L) : i ≤ a i*(q i)^2 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i r =>
      have z := l i p
      unfold Pair at z
      nlinarith [r (Nat.le_of_succ_le p),(h i (by omega)).1.pos,Nat.zero_le (a i*q i)]
  exact (e L le_rfl).trans (Nat.mul_le_mul (h L le_rfl).2.2
    (Nat.pow_le_pow_left (t L le_rfl).2.2 2))

end
end SigmaTone

/-! Uniform constant length bound for two prime recurrences, of arbitrary fixed orders, in an arbitrary polynomial box. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

theorem bound (D d b : ℕ) : ∃ M : ℕ,∀ (N L : ℕ) (a q : ℕ → ℕ)
    (c : Fin (d+1) → ℚ) (e : Fin (b+1) → ℚ),
    (∀ i ≤ L,(a i).Prime ∧ N < a i ∧ a i ≤ N^D) →
    (∀ i ≤ L,(q i).Prime ∧ N < q i ∧ q i ≤ N^D) →
    (∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    (∀ i < L,(a (i+(d+1)) : ℚ)=∑ j,c j*(a (i+j.val):ℚ)) →
    (∀ i < L,(q (i+(b+1)) : ℚ)=∑ j,e j*(q (i+j.val):ℚ)) →
    L ≤ M := by
  obtain ⟨k,u⟩ := threshold D d b
  refine ⟨max k (k^D*(k^D)^2),?_⟩
  intro N L a q c e h t z r s
  rcases le_total N k with y|y
  · have m := Nat.pow_le_pow_left y D
    exact (short_box h t z).trans
      ((Nat.mul_le_mul m (Nat.pow_le_pow_left m 2)).trans (le_max_right _ _))
  rcases le_total L k with w|w
  · exact w.trans (le_max_left _ _)
  exact (u N y a q c e (fun i m => h i (m.trans w)) (fun i m => t i (m.trans w))
    (fun i m => z i (m.trans_le w)) (fun i m => r i (m.trans_le w))
    (fun i m => s i (m.trans_le w))).elim

end
end SigmaTone

/-! No terms outside the interval are needed. The two coefficients lists may vary with the chain. -/

namespace SigmaTone
noncomputable section
open Filter Finset
open scoped Classical
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ}  {b c d k n : ℕ}
variable {r s : ℕ → ℚ}
variable {π : ℕ → ℕ}
variable {X Y : ℕ → ℕ → ℕ} {f g : ℕ → U u}
open SigmaRecurrencePure (expandAt expand_degree expand_eval Table horizon Follows atStep)
open Module
variable {p i j : ℕ} {a q : ℕ → ℕ}

theorem fixed (D d b : ℕ) : ∃ M : ℕ,∀ (N L : ℕ) (a q : ℕ → ℕ)
    (c : Fin (d+1) → ℚ) (e : Fin (b+1) → ℚ),
    (∀ i ≤ L,(a i).Prime ∧ N < a i ∧ a i ≤ N^D) →
    (∀ i ≤ L,(q i).Prime ∧ N < q i ∧ q i ≤ N^D) →
    (∀ i < L,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    (∀ i,i+d < L → (a (i+(d+1)) : ℚ)=∑ j,c j*(a (i+j.val):ℚ)) →
    (∀ i,i+b < L → (q (i+(b+1)) : ℚ)=∑ j,e j*(q (i+j.val):ℚ)) →
    L ≤ M := by
  obtain ⟨M,p⟩ := bound D d b
  refine ⟨M+max d b,?_⟩
  intro N L a q c e h t z r s
  have u := p N (L-max d b) a q c e
    (fun i m => h i (by omega)) (fun i m => t i (by omega))
    (fun i m => z i (by omega)) (fun i m => r i (by omega)) (fun i m => s i (by omega))
  omega

end
end SigmaTone

#print axioms SigmaTone.fixed
