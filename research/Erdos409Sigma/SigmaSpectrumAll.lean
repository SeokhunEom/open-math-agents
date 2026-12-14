import SigmaWeightAll

/-! Generalized eigenvectors in a differential field, with the last nonzero derivative recorded explicitly. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

abbrev shift (D : Derivation F K K) (p : F) : Module.End F K :=
  D.toLinearMap - p • 1

abbrev part (D : Derivation F K K) (p : F) := Module.End.maxGenEigenspace D.toLinearMap p

lemma apply_shift (D : Derivation F K K) (p : F) (x : K) :
    shift D p x = D x-p • x := rfl

lemma product (D : Derivation F K K) (p q : F) (x y : K) :
    shift D (p+q) (x*y) = (shift D p x)*y+x*shift D q y := by
  simp only [apply_shift,D.leibniz,smul_eq_mul,Algebra.smul_def,map_add]
  ring

structure Depth (D : Derivation F K K) (p : F) (x : K) (n : ℕ) (u : K) : Prop where
  formula : (shift D p^n) x=u
  stop : shift D p u=0
  nonzero : u≠0

lemma Depth.start (h : Depth D p x 0 u) : x=u := by simpa using h.formula

lemma Depth.step (h : Depth D p x (n+1) u) : Depth D p (shift D p x) n u := by
  refine ⟨?_,h.stop,h.nonzero⟩
  simpa only [pow_succ,Module.End.mul_apply] using h.formula

lemma Depth.mem (h : Depth D p x n u) : x∈part D p := by
  rw [part,mem_maxGenEigenspace]
  refine ⟨n+1,?_⟩
  change (shift D p^(n+1)) x=0
  rw [pow_succ',Module.End.mul_apply,h.formula,h.stop]

lemma depth (h : x∈part D p) (nx : x≠0) : ∃ n u, Depth D p x n u := by
  obtain ⟨j,hj⟩ := (mem_maxGenEigenspace _ _ _).mp h
  change (shift D p ^ j) x=0 at hj
  rw [Module.End.pow_apply] at hj
  obtain ⟨l,nl,hl⟩ := SigmaWeight.last_nonzero nx hj
  exact ⟨l,_,⟨Module.End.pow_apply _ _ _,hl,nl⟩⟩

lemma Depth.vanish (h : Depth D p x n u) (l : n< m) : (shift D p^m) x=0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show n+1≤ m by omega)
  rw [hk,add_comm,pow_add,Module.End.mul_apply,pow_succ',Module.End.mul_apply,
    h.formula,h.stop,map_zero]

lemma Depth.same (h : Depth D p x n u) (k : Depth D p x m v) : n=m := by
  rcases lt_trichotomy n m with l|l|l
  · exact (k.nonzero (k.formula.symm.trans (h.vanish l))).elim
  · exact l
  exact (h.nonzero (h.formula.symm.trans (k.vanish l))).elim

#print axioms product
#print axioms Depth.start
#print axioms Depth.step
#print axioms Depth.mem
#print axioms depth
#print axioms Depth.vanish
#print axioms Depth.same
end
end SigmaSpectrum

/-! In a field, multiplying two generalized eigenvectors adds the depths exactly. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

lemma shift_eigen (h : shift D p x=0) (q : F) (y : K) (m : ℕ) :
    (shift D (p+q)^m) (x*y) = x*(shift D q^m) y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply,product,h,zero_mul,zero_add,ih,
      pow_succ,Module.End.mul_apply]

lemma Depth.lead (h : Depth D p x n u) (g : Depth D q y m v) :
    (shift D (p+q)^(n+m)) (x*y) = ((n+m).choose n:K)*u*v := by
  induction n generalizing x m y with
  | zero =>
    rw [h.start,zero_add,shift_eigen h.stop,g.formula,show m.choose 0 = 1 by simp,Nat.cast_one,one_mul]
  | succ n left =>
    induction m generalizing y with
    | zero =>
      rw [g.start,add_zero,add_comm p q,mul_comm x v,shift_eigen g.stop,h.formula,
        Nat.choose_self,Nat.cast_one,one_mul,mul_comm]
    | succ m right =>
      rw [show n.succ+m.succ=(n+m.succ).succ by omega,pow_succ,Module.End.mul_apply,
        product,map_add,left h.step g,show n+m.succ=n.succ+m by omega,
        right g.step,Nat.choose_succ_succ,Nat.cast_add]
      rw [show n.succ+m=n+m.succ by omega]
      ring

variable [CharZero F]
lemma Depth.mul (h : Depth D p x n u) (g : Depth D q y m v) :
    Depth D (p+q) (x*y) (n+m) (((n+m).choose n:K)*u*v) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  refine ⟨h.lead g,?_,?_⟩
  · rw [mul_assoc,←nsmul_eq_mul,map_nsmul,product,h.stop,g.stop]
    simp
  exact mul_ne_zero (mul_ne_zero (by exact_mod_cast (Nat.choose_pos
    (show n≤ n+m by omega)).ne') h.nonzero) g.nonzero

lemma pair_mem (h : x∈part D p) (g : y∈part D q) : x*y∈part D (p+q) := by
  by_cases nx : x=0
  · simp [nx]
  by_cases ny : y=0
  · simp [ny]
  obtain ⟨_,_,u⟩ := depth h nx
  obtain ⟨_,_,v⟩ := depth g ny
  exact (u.mul v).mem

#print axioms shift_eigen
#print axioms Depth.lead
#print axioms Depth.mul
#print axioms pair_mem
end
end SigmaSpectrum

/-! A strict cutoff in the sum of generalized eigenspaces, graded by an additive map. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {o : F →+ ℚ} {a b : ℚ}

def lower (D : Derivation F K K) (o : F →+ ℚ) (a : ℚ) :=
  ⨆ p ∈ {p : F | o p< a}, part D p

lemma lower_mem (h : x∈part D p) (l : o p< a) : x∈lower D o a :=
  Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem l h)

lemma lower_induct {motive : K → Prop} (h : x∈lower D o a)
    (e : ∀ p, o p< a → ∀ t∈part D p,motive t)
    (z : motive 0) (add : ∀ u v, motive u → motive v → motive (u+v)) : motive x := by
  unfold lower at h
  refine Submodule.iSup_induction (motive := motive) _ h (fun p t ht => ?_) z add
  exact Submodule.iSup_induction (motive := motive) _ ht (e p) z add

lemma lower_move (h : x∈lower D o a) (l : a≤ b) : x∈lower D o b := by
  apply lower_induct (motive := fun u => u∈lower D o b) h
  · exact fun _ v _ e => lower_mem e (v.trans_le l)
  · exact Submodule.zero_mem _
  exact fun _ _ e f => Submodule.add_mem _ e f

lemma part_map (h : x∈part D p) : D x∈part D p :=
  mapsTo_maxGenEigenspace_of_comm (Commute.refl D.toLinearMap) p h

lemma lower_map (h : x∈lower D o a) : D x∈lower D o a := by
  apply lower_induct (motive := fun u => D u∈lower D o a) h
  · exact fun _ v _ e => lower_mem (part_map e) v
  · simp
  intro u v e f
  rw [map_add]
  exact Submodule.add_mem _ e f

variable [CharZero F]
lemma lower_right (h : x∈part D p) (l : y∈lower D o b) : x*y∈lower D o (o p+b) := by
  apply lower_induct (motive := fun t => x*t∈lower D o (o p+b)) l
  · intro q v z e
    exact lower_mem (pair_mem h e) (by rw [map_add];gcongr)
  · simp
  intro u v e f
  rw [mul_add]
  exact Submodule.add_mem _ e f

lemma lower_mul (h : x∈lower D o a) (l : y∈lower D o b) : x*y∈lower D o (a+b) := by
  apply lower_induct (motive := fun t => t*y∈lower D o (a+b)) h
  · intro p v z e
    exact lower_move (lower_right e l) (by gcongr)
  · simp
  intro u v e f
  rw [add_mul]
  exact Submodule.add_mem _ e f

#print axioms lower_mem
#print axioms lower_induct
#print axioms lower_move
#print axioms part_map
#print axioms lower_map
#print axioms lower_right
#print axioms lower_mul
end
end SigmaSpectrum

/-! A leading generalized eigencomponent is unique, even when the chosen grading has ties outside the given support. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {o : F →+ ℚ} {a b : ℚ}

structure Head (D : Derivation F K K) (o : F →+ ℚ) (x : K) (p : F) (u : K) : Prop where
  member : u ∈ part D p
  ne : u ≠ 0
  rest : x-u ∈ lower D o (o p)

lemma separate {S : Set F} (h : u∈part D p) (out : p∉S)
    (cover : u∈⨆ q∈S,part D q) : u=0 :=
  Submodule.disjoint_def.mp
    ((independent_maxGenEigenspace D.toLinearMap).disjoint_biSup out) _ h cover

lemma Head.lt (h : Head D o x p u) (c : x∈lower D o a) : o p< a := by
  by_contra! l
  apply h.ne
  apply separate (S := {q | o q< o p}) h.member (by simp)
  have e := (lower D o (o p)).sub_mem (lower_move c l) h.rest
  simpa only [lower,sub_sub_cancel] using e

lemma Head.below (h : Head D o x p u) (l : o p< a) : x∈lower D o a := by
  have t := (lower D o a).add_mem (lower_move h.rest l.le) (lower_mem h.member l)
  simpa using t

lemma Head.score (h : Head D o x p u) (k : Head D o x q v) : o p=o q := by
  exact le_antisymm (le_of_not_gt fun l => (lt_irrefl _ (h.lt (k.below l))))
    (le_of_not_gt fun l => (lt_irrefl _ (k.lt (h.below l))))

lemma Head.same (h : Head D o x p u) (k : Head D o x q v) : p=q ∧ u=v := by
  have e := h.score k
  have r := k.rest
  rw [←e] at r
  have d : u-v∈lower D o (o p) := by
    convert (lower D o (o p)).sub_mem r h.rest using 1
    abel
  have w : p=q := by
    by_contra ne
    apply h.ne
    apply separate (S := {t | p≠t}) h.member (by simp)
    have dv : v∈⨆ t∈{t | p≠t},part D t :=
      Submodule.mem_iSup_of_mem q (Submodule.mem_iSup_of_mem ne k.member)
    have dd : u-v∈⨆ t∈{t | p≠t},part D t := by
      refine (show lower D o (o p) ≤ ⨆ t∈{t | p≠t},part D t from ?_) d
      refine iSup_le fun t => iSup_le fun b => le_iSup₂_of_le t ?_ le_rfl
      exact fun f => (lt_irrefl _ ((show o t< o p from b).trans_eq (congrArg o f)))
    simpa using Submodule.add_mem _ dd dv
  subst q
  exact ⟨rfl,sub_eq_zero.mp (separate (S := {q | o q< o p})
    (Submodule.sub_mem _ h.member k.member) (by simp) d)⟩

#print axioms separate
#print axioms Head.lt
#print axioms Head.below
#print axioms Head.score
#print axioms Head.same
end
end SigmaSpectrum

/-! Leading components of products and derivatives. At nonzero weight taking the derivative preserves the exact depth. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {o : F →+ ℚ} {a b : ℚ}

lemma Depth.base (h : Depth D p x n u) : D u=p • u := sub_eq_zero.mp h.stop

lemma Depth.der (h : Depth D p x n u) (hp : p≠0) : Depth D p (D x) n (p • u) := by
  have move : Commute (shift D p) (D.toLinearMap : Module.End F K) :=
    (Commute.refl _).sub_left ((Commute.one_left _).smul_left p)
  refine ⟨?_,?_,smul_ne_zero hp h.nonzero⟩
  · rw [show D x=(D.toLinearMap : Module.End F K) x from rfl,
      ←Module.End.mul_apply,(move.pow_left n).eq,Module.End.mul_apply,h.formula]
    exact h.base
  rw [map_smul,h.stop,smul_zero]

lemma Depth.input_ne (h : Depth D p x n u) : x≠0 := by
  rintro rfl
  exact h.nonzero (h.formula.symm.trans (map_zero _))

lemma Head.der (h : Head D o x p u) (hp : p≠0) : Head D o (D x) p (D u) := by
  obtain ⟨_,_,g⟩ := depth h.member h.ne
  refine ⟨part_map h.member,(g.der hp).input_ne,?_⟩
  rw [←map_sub]
  exact lower_map h.rest

lemma Head.der_below (h : Head D o x p u) (l : o p< a) : D x∈lower D o a :=
  lower_map (h.below l)

variable [CharZero F]
lemma Head.mul (h : Head D o x p u) (k : Head D o y q v) :
    Head D o (x*y) (p+q) (u*v) := by
  refine ⟨pair_mem h.member k.member,mul_ne_zero h.ne k.ne,?_⟩
  rw [map_add,show x*y-u*v=(x-u)*(y-v)+u*(y-v)+v*(x-u) by ring]
  have e := lower_right k.member h.rest
  rw [add_comm (o q)] at e
  exact Submodule.add_mem _ (Submodule.add_mem _ (lower_mul h.rest k.rest)
    (lower_right h.member k.rest)) e

omit [CharZero F] in
lemma constant (o : F →+ ℚ) (k : D x=0) (n : x≠0) : Head D o x 0 x := by
  have e : Depth D 0 x 0 x :=
    ⟨by simp,by rw [apply_shift,k,zero_smul,sub_zero],n⟩
  exact ⟨e.mem,n,by simp⟩

#print axioms Depth.base
#print axioms Depth.der
#print axioms Depth.input_ne
#print axioms Head.der
#print axioms Head.der_below
#print axioms Head.mul
#print axioms constant
end
end SigmaSpectrum

/-! Balancing a differentiated product at a nonzero leading weight gives an opposite pair of ordinary eigenvectors. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {o : F →+ ℚ} [CharZero F]

lemma balance (h : Head D o x p u) (k : Head D o y q v)
    (c : D z=0) (nz : z≠0) (e : D (x*x*y)=z*x) (ne : p+p+q≠0) :
    q= -p ∧ D u=p • u ∧ D v=(-p) • v ∧ u*(p • v)=z := by
  have a := ((h.mul h).mul k).der ne
  have b := (constant o c nz).mul h
  rw [e] at a
  rw [zero_add] at b
  obtain ⟨l,t⟩ := a.same b
  obtain ⟨n,w,i⟩ := depth h.member h.ne
  obtain ⟨m,f,j⟩ := depth k.member k.ne
  have o1 := ((i.mul i).mul j).der ne
  have z0 : Depth D 0 z 0 z := ⟨by simp,by rw [apply_shift,c,zero_smul,sub_zero],nz⟩
  have o2 := z0.mul i
  rw [t,l] at o1
  rw [zero_add] at o2
  have nm := o1.same o2
  have eu := i.base
  have ev := j.base
  have ni : n=0 := by omega
  have mj : m=0 := by omega
  subst n m
  rw [←i.start] at eu
  rw [←j.start] at ev
  have qp : q= -p := by linear_combination l
  subst q
  refine ⟨rfl,eu,ev,?_⟩
  apply mul_right_cancel₀ h.ne
  rw [D.leibniz,D.leibniz,eu,ev,neg_smul] at t
  simp only [smul_eq_mul] at t
  simp only [Algebra.smul_def] at t ⊢
  linear_combination t

lemma positive (h : Head D o x p u) (k : Head D o y q v)
    (c : D z=0) (nz : z≠0) (e : D (x*x*y)=z*x) (pos : 0< o p) :
    q= -p ∧ D u=p • u ∧ D v=(-p) • v ∧ u*(p • v)=z := by
  apply balance h k c nz e
  intro f
  have low := ((h.mul h).mul k).der_below (a := o p) (by rwa [f,map_zero])
  have b := (constant o c nz).mul h
  rw [e] at low
  rw [zero_add] at b
  exact lt_irrefl _ (b.lt low)

#print axioms balance
#print axioms positive
end
end SigmaSpectrum

/-! Spectral decomposition with coefficients in the original invariant subspace. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K}

structure Packet (D : Derivation F K K) (V : Submodule F K) (x : K) where
  support : Finset F
  piece : F → K
  sum : ∑ p∈support,piece p=x
  ne : ∀ p∈support,piece p≠0
  mem : ∀ p∈support,piece p∈V
  spec : ∀ p∈support,piece p∈part D p

lemma from_subspace (c : ∀ w∈V,D w∈V) (u : V)
    (hu : u∈maxGenEigenspace (D.toLinearMap.restrict c) p) : (u:K)∈part D p := by
  let T : Module.End F V := D.toLinearMap.restrict c
  obtain ⟨n,e⟩ := (mem_maxGenEigenspace _ _ _).mp hu
  refine (mem_maxGenEigenspace _ _ _).mpr ⟨n,?_⟩
  have move (k : ℕ) : (shift D p^k) (u:K)=(((T-p • 1)^k) u:K) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ' (T-p • 1),Module.End.mul_apply,Module.End.mul_apply,ih]
      rfl
  exact (move n).trans (congrArg Subtype.val e)

theorem packet [IsAlgClosed F] [FiniteDimensional F V]
    (c : ∀ w∈V,D w∈V) (hx : x∈V) : Nonempty (Packet D V x) := by
  let T : Module.End F V := D.toLinearMap.restrict c
  let w := (⟨x,hx⟩ : V)
  have h : w∈⨆ p,T.maxGenEigenspace p := by rw [iSup_maxGenEigenspace_eq_top]; trivial
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp h
  obtain ⟨f,ef⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let val (p : F) : K := (f p).val.val
  refine ⟨⟨s.filter (fun p => val p≠0),val,?_,fun p hp => (mem_filter.mp hp).2,
    fun p _ => (f p).val.property,fun p _ => from_subspace c _ (f p).property⟩⟩
  rw [sum_filter_of_ne (fun _ _ h => h)]
  have z := congrArg V.subtype ef
  rw [map_sum] at z
  exact z

lemma Packet.nonempty (c : Packet D V x) (nx : x≠0) : c.support.Nonempty := by
  by_contra! h
  apply nx
  rw [←c.sum,h,sum_empty]

#print axioms from_subspace
#print axioms packet
#print axioms Packet.nonempty
end
end SigmaSpectrum

/-! One rational linear functional orders every weight occurring in two finite decompositions. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}

lemma grading [CharZero F] (S : Finset F) :
    ∃ o : F →+ ℚ, Set.InjOn o S := by
  let T := (S ×ˢ S).filter (fun x => x.1≠x.2)
  let atdiff (i : T) := Dual.eval ℚ F (i.val.1-i.val.2)
  have sep (i : T) : ∃ f ∈ (⊤ : Submodule ℚ (Dual ℚ F)), atdiff i f ≠ 0 := by
    obtain ⟨f,nf⟩ := Projective.exists_dual_ne_zero ℚ
      (sub_ne_zero.mpr (mem_filter.mp i.property).2)
    exact ⟨f,Submodule.mem_top,nf⟩
  obtain ⟨f,_,hf⟩ := Dual.exists_forall_mem_ne_zero_of_forall_exists _ _ sep
  refine ⟨f.toAddMonoidHom,?_⟩
  intro p hp q hq eq
  by_contra n
  apply hf (⟨(p,q),mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,n⟩⟩ : T)
  change f (p-q)=0
  exact (map_sub f p q).trans (sub_eq_zero.mpr eq)

lemma Packet.big (c : Packet D V x) (nx : x≠0) (inj : Set.InjOn o c.support) :
    ∃ p∈c.support, Head D o x p (c.piece p) ∧ ∀ q∈c.support,o q≤ o p := by
  obtain ⟨p,hp,top⟩ := exists_max_image c.support o (c.nonempty nx)
  refine ⟨p,hp,⟨c.spec p hp,c.ne p hp,?_⟩,top⟩
  have erased := sum_erase_eq_sub (f := c.piece) hp
  rw [c.sum] at erased
  rw [←erased]
  apply Submodule.sum_mem
  intro r hr
  obtain ⟨ne,mem⟩ := mem_erase.mp hr
  exact lower_mem (c.spec _ mem) ((top r mem).lt_of_ne fun e => ne (inj mem hp e))

lemma Packet.small (c : Packet D V x) (nx : x≠0) (inj : Set.InjOn o c.support) :
    ∃ p∈c.support, Head D (-o) x p (c.piece p) ∧ ∀ q∈c.support,o p≤ o q := by
  have h : Set.InjOn (⇑(-o)) c.support := by
    intro p hp q hq e
    exact inj hp hq (neg_injective e)
  simpa using c.big nx h

lemma Packet.only (c : Packet D V x) (hp : p∈c.support) (one : ∀ q∈c.support,q=p) :
    x=c.piece p := c.sum.symm.trans (sum_eq_single_of_mem p hp fun q h n => (n (one q h)).elim)

#print axioms grading
#print axioms Packet.big
#print axioms Packet.small
#print axioms Packet.only
end
end SigmaSpectrum

/-! If any weight has positive grade, all weights of the squared factor have positive grade. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma all_positive (a : Packet D V x) (b : Packet D V y)
    (ha : Set.InjOn o a.support) (hb : Set.InjOn o b.support)
    (nx : x ≠ 0) (ny : y ≠ 0) (c : D z=0) (nz : z≠0)
    (e : D (x*x*y)=z*x) (top : p∈a.support) (pos : 0< o p) :
    ∀ j∈a.support,0< o j := by
  obtain ⟨m,_,hx,mx⟩ := a.big nx ha
  obtain ⟨n,hn,hy,_⟩ := b.big ny hb
  have mpos := pos.trans_le (mx p top)
  have eq := (positive hx hy c nz e mpos).1
  obtain ⟨i,_,l,mi⟩ := a.small nx ha
  obtain ⟨k,_,r,mk⟩ := b.small ny hb
  have neg : o k<0 := (mk n hn).trans_lt (by rw [eq,map_neg];exact neg_neg_of_pos mpos)
  intro j hj
  apply lt_of_lt_of_le _ (mi j hj)
  by_contra! bad
  have v : i+i+k≠0 := by
    intro u
    have t := congrArg o u
    rw [map_add,map_add,map_zero] at t
    linarith
  have t := (balance l r c nz e v).1
  rw [t,map_neg] at neg
  linarith

omit [CharZero F] in
lemma terminal (c : ∀ w∈V,D w∈V) (h : u∈V) (m : Depth D p u n w) : w∈V := by
  rw [←m.formula]
  clear m
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply,apply_shift]
    exact V.sub_mem (c _ ih) (V.smul_mem _ ih)

omit [CharZero F] in
lemma Packet.ordinary (a : Packet D V x) (c : ∀ w∈V,D w∈V) (hp : p∈a.support) :
    ∃ w∈V,w≠0 ∧ D w=p • w := by
  obtain ⟨_,_,h⟩ := depth (a.spec p hp) (a.ne p hp)
  exact ⟨_,terminal c (a.mem p hp) h,h.nonzero,h.base⟩

#print axioms all_positive
#print axioms terminal
#print axioms Packet.ordinary
end
end SigmaSpectrum

/-! Separable product rigidity rules out every intermediate positive weight, leaving an ordinary eigenvector. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeight
variable {L : SigmaWeight.Bracket F K} [FiniteDimensional F V] {P : F[X]}

lemma derivative_constant (L : SigmaWeight.Bracket F K) (w : K) (P : F[X]) :
    L.act w (aeval w P)=0 := by
  rw [Derivation.map_aeval,L.self,smul_zero]

lemma collapse (l : stable L V) (vw : w∈V)
    (a : Packet (L.act w) V x) (b : Packet (L.act w) V y)
    (ha : Set.InjOn o a.support) (hb : Set.InjOn o b.support)
    (nx : x≠0) (ny : y≠0) (nz : aeval w P≠0)
    (sep : P.Separable) (deg : 0< P.natDegree)
    (e : L.act w (x*x*y)=aeval w P*x) (hl : p∈a.support) (pos : 0< o p) :
    ∃ s : F,L.act w x=s • x := by
  have c := derivative_constant L w P
  have low := all_positive a b ha hb nx ny c nz e hl pos
  obtain ⟨s,hs,ex,mx⟩ := a.big nx ha
  obtain ⟨t,ht,ey,_⟩ := b.big ny hb
  obtain ⟨_,du,dv,prod⟩ := positive ex ey c nz e (low s hs)
  have ns : s≠0 := by
    intro es
    have g := low s hs
    rw [es,map_zero] at g
    exact lt_irrefl _ g
  have dv' : L.act w (s • b.piece t)=(-s) • (s • b.piece t) := by
    rw [Derivation.map_smul,dv,smul_comm]
  have one : ∀ q∈a.support,q=s := by
    intro q hq
    by_contra n
    have lt := (mx q hq).lt_of_ne fun r => n (ha hq hs r)
    obtain ⟨u,vu,nu,eu⟩ := a.ordinary (l _ vw) hq
    exact l.no_middle vw (a.mem _ hs) (V.smul_mem _ (b.mem _ ht)) vu
      du dv' eu ns (smul_ne_zero ns ey.ne) nu prod sep deg o (low _ hq) lt
  exact ⟨s,by rw [a.only hs one];exact du⟩

#print axioms derivative_constant
#print axioms collapse
end
end SigmaSpectrum

/-! If the squared factor has weight zero, both factors are generalized eigenvectors of weight zero. The degree drop leaves one of them invariant. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma nil_right (b : Packet D V y) (hb : Set.InjOn o b.support)
    (hx : x∈part D 0) (nx : x≠0) (ny : y≠0) (c : D z=0) (nz : z≠0)
    (e : D (x*x*y)=z*x) : y∈part D 0 := by
  have go {g : F →+ ℚ} {s : F} {w : K} (h : Head D g y s w) : s=0 := by
    have l : Head D g x 0 x := ⟨hx,nx,by simp⟩
    by_contra n
    have ne : (0:F)+0+s≠0 := by simpa
    exact n (by simpa using (balance l h c nz e ne).1)
  obtain ⟨p,hp,mx,hi⟩ := b.big ny hb
  obtain ⟨q,_,mn,lo⟩ := b.small ny hb
  have qp : q=p := (go mn).trans (go mx).symm
  have one (t) (ht : t∈b.support) := hb ht hp
    (le_antisymm (hi t ht) (by rw [←qp];exact lo t ht))
  have h := mx.member
  rw [←b.only hp one,go mx] at h
  exact h

omit [CharZero F] in
lemma Depth.zero_step (h : Depth D 0 x (n+1) u) : Depth D 0 (D x) n u := by
  simpa only [apply_shift,zero_smul,sub_zero] using h.step

lemma nil_case (hx : x∈part D 0) (hy : y∈part D 0)
    (nx : x≠0) (ny : y≠0) (c : D z=0) (nz : z≠0)
    (e : D (x*x*y)=z*x) : D x=0 ∨ D y=0 := by
  obtain ⟨n,w,h⟩ := depth hx nx
  obtain ⟨m,f,k⟩ := depth hy ny
  have u := (h.mul h).mul k
  have v : Depth D 0 z 0 z := ⟨by simp,by rw [apply_shift,c,zero_smul,sub_zero],nz⟩
  have a := v.mul h
  rw [zero_add,zero_add] at u
  rw [zero_add] at a
  cases n with
  | zero =>
    left
    rw [h.start,h.base,zero_smul]
  | succ n =>
    rw [show n.succ+n.succ+m=(n+n.succ+m)+1 by omega] at u
    have r := u.zero_step
    rw [e] at r
    have l := r.same a
    obtain rfl : m=0 := by omega
    right
    rw [k.start,k.base,zero_smul]

#print axioms nil_right
#print axioms Depth.zero_step
#print axioms nil_case
end
end SigmaSpectrum

/-! A finite-dimensional bracket algebra cannot support a genuinely mixed differentiated square transition. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeight
variable {L : SigmaWeight.Bracket F K} [FiniteDimensional F V] {P : F[X]}

theorem rigidity [IsAlgClosed F] (l : stable L V) (vw : w∈V) (vx : x∈V) (vy : y∈V)
    (nx : x≠0) (ny : y≠0) (nz : aeval w P≠0)
    (sep : P.Separable) (deg : 0< P.natDegree)
    (e : L.act w (x*x*y)=aeval w P*x) :
    (∃ p : F,L.act w x=p • x) ∨ L.act w y=0 := by
  obtain ⟨a⟩ := packet (D := L.act w) (l _ vw) vx
  obtain ⟨b⟩ := packet (D := L.act w) (l _ vw) vy
  obtain ⟨g,hg⟩ := grading (insert 0 (a.support ∪ b.support))
  have ha : Set.InjOn g a.support :=
    hg.mono (fun _ h => mem_insert_of_mem (mem_union_left _ h))
  have hb : Set.InjOn g b.support :=
    hg.mono (fun _ h => mem_insert_of_mem (mem_union_right _ h))
  by_cases other : ∃ p∈a.support,p≠0
  · obtain ⟨p,hp,np⟩ := other
    have s : g p≠0 := fun f => np (hg (mem_insert_of_mem (mem_union_left _ hp))
      (mem_insert_self ..) (f.trans (map_zero g).symm))
    left
    rcases lt_or_gt_of_ne s with h|h
    · exact collapse (o := -g) l vw a b
        (fun _ u _ v f => ha u v (neg_injective f))
        (fun _ u _ v f => hb u v (neg_injective f))
        nx ny nz sep deg e hp (neg_pos.mpr h)
    exact collapse l vw a b ha hb nx ny nz sep deg e hp h
  push Not at other
  obtain ⟨p,hp⟩ := a.nonempty nx
  obtain rfl := other p hp
  have hx := a.spec _ hp
  rw [←a.only hp other] at hx
  have c := derivative_constant L w P
  have hy := nil_right b hb hx nx ny c nz e
  rcases nil_case hx hy nx ny c nz e with h|h
  · exact Or.inl ⟨0,by rwa [zero_smul]⟩
  exact Or.inr h

#print axioms rigidity
end
end SigmaSpectrum

/-! For a square transition at least one output must already be invertible in the algebra generated by the finite-dimensional space. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeight
variable {L : SigmaWeight.Bracket F K} [FiniteDimensional F V] {P : F[X]}

lemma action (L : SigmaWeight.Bracket F K) (row : x*x*y+1=(u+1)*aeval w P)
    (pair : L.act w u=x) :
    L.act w (x*x*y)=aeval w P*x := by
  have h := congrArg (L.act w) row
  rwa [map_add,Derivation.map_one_eq_zero,add_zero,(L.act w).leibniz (u+1),derivative_constant,
    smul_zero,zero_add,map_add,pair,Derivation.map_one_eq_zero,add_zero,smul_eq_mul] at h

omit [CharZero F] in
lemma divide (nx : x≠0) (e : D (x*x*y)=z*x) :
    z=x*D y+(D x+D x)*y := by
  rw [D.leibniz,D.leibniz] at e
  simp only [smul_eq_mul] at e
  apply mul_right_cancel₀ nx
  linear_combination -e

theorem inverse [IsAlgClosed F] (l : stable L V)
    (vw : w∈V) (vu : u∈V) (vx : x∈V) (vy : y∈V)
    (nx : x≠0) (ny : y≠0) (nz : aeval w P≠0)
    (sep : P.Separable) (deg : 0< P.natDegree)
    (row : x*x*y+1=(u+1)*aeval w P) (pair : L.act w u=x)
    (A : Subalgebra F K) (contain : ∀ f∈V,f∈A) :
    x⁻¹∈A ∨ y⁻¹∈A := by
  have e := action L row pair
  have a := divide nx e
  have xx := contain x vx
  have yy := contain y vy
  have uv := A.add_mem (contain u vu) A.one_mem
  rcases rigidity l vw vx vy nx ny nz sep deg e with ⟨p,h⟩|h
  · left
    rw [h,Algebra.smul_def] at a
    let k := algebraMap F K p
    have eq : x*((u+1)*(L.act w y+(k+k)*y)-x*y)=1 := by
      unfold k
      linear_combination -row - (u+1)*a
    rw [inv_eq_of_mul_eq_one_right eq]
    have mk := A.algebraMap_mem p
    exact A.sub_mem (A.mul_mem uv (A.add_mem (contain _ (l w vw _ vy))
      (A.mul_mem (A.add_mem mk mk) yy))) (A.mul_mem xx yy)
  right
  rw [h,mul_zero,zero_add] at a
  have eq : y*((u+1)*(L.act w x+L.act w x)-x*x)=1 := by
    linear_combination -row - (u+1)*a
  rw [inv_eq_of_mul_eq_one_right eq]
  have vok := contain _ (l w vw _ vx)
  exact A.sub_mem (A.mul_mem uv (A.add_mem vok vok)) (A.mul_mem xx xx)

#print axioms action
#print axioms divide
#print axioms inverse
end
end SigmaSpectrum

/-! The square transition of the sigma problem cannot occur in a finite-dimensional stable space with both outputs nonunits. -/

namespace SigmaSpectrum
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeight
variable {L : SigmaWeight.Bracket F K} [FiniteDimensional F V] {P : F[X]}

omit [CharZero F] in
lemma active (pair : L.act w u=x) (nx : x≠0) (sep : P.Separable) :
    aeval w P≠0 := by
  intro e
  have t := (L.act u).map_aeval P w
  rw [e,Derivation.map_zero,L.skew u w,pair,smul_eq_mul] at t
  exact (mul_ne_zero (sep.aeval_derivative_ne_zero e) (neg_ne_zero.mpr nx)) t.symm

def third (F : Type) [Field F] : F[X] := X^2+X+1

lemma third_separable : (third F).Separable := by
  let d : F := (3:F)⁻¹
  have e : (3:F[X])*C d=1 := by
    have u : (3:F)*d=1 := mul_inv_cancel₀ (by norm_num)
    have t := congrArg (C : F →+* F[X]) u
    rw [map_mul,map_one,show (3:F)=1+1+1 by norm_num,map_add,map_add,map_one] at t
    linear_combination t
  rw [Polynomial.separable_def]
  refine ⟨4*C d,-(2*X+1)*C d,?_⟩
  unfold third
  simp only [pow_two,map_add,derivative_mul,derivative_X,derivative_one]
  linear_combination e

omit [CharZero F] in
lemma third_degree : 0<(third F).natDegree := by
  have e := natDegree_add_eq_left_of_natDegree_lt
    (show (X : F[X]).natDegree<(X^2 : F[X]).natDegree by simp)
  rw [third,natDegree_add_eq_left_of_natDegree_lt (by rw [e];simp),e]
  simp

theorem transition [IsAlgClosed F] (l : stable L V)
    (vw : w∈V) (vu : u∈V) (vx : x∈V) (vy : y∈V)
    (nx : x≠0) (ny : y≠0)
    (row : y*x^2+1=(u+1)*(w^2+w+1)) (pair : L.act w u=x) :
    x⁻¹ ∈ Algebra.adjoin F (V : Set K) ∨ y⁻¹ ∈ Algebra.adjoin F (V : Set K) := by
  have eq : x*x*y+1=(u+1)*aeval w (third F) := by
    simp only [third,map_add,map_pow,aeval_X,map_one]
    linear_combination row
  exact inverse l vw vu vx vy nx ny (active pair nx third_separable)
    third_separable third_degree eq pair _ (fun _ v => Algebra.subset_adjoin v)

#print axioms active
#print axioms third_separable
#print axioms third_degree
#print axioms transition
end
end SigmaSpectrum
