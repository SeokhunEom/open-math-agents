import Mathlib

/-! Obstruction to two scaled cyclotomic transitions. See SigmaForkFlowPure.Model.impossible. -/

/-! Iterated derivatives of an element whose logarithmic derivative is a scalar multiple of that of a separable polynomial. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

def num (P : F[X]) (s : F) : ℕ → F[X]
  | 0 => 1
  | n+1 => C (s-n)*derivative P*num P s n + P*derivative (num P s n)

omit [CharZero F] in
lemma cop {P : F[X]} (hp : P.Separable) {s : F} {n : ℕ}
    (h : ∀ i : ℕ, i< n → s≠i) : IsCoprime (num P s n) P := by
  induction n with
  | zero => exact ⟨1,0,by simp [num]⟩
  | succ n ih =>
    have u : IsCoprime (C (s-n)) P := by
      refine ⟨C ((s-n)⁻¹),0,?_⟩
      rw [zero_mul,add_zero,←map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr (h n (by omega))),map_one]
    rw [num]
    have pp : IsCoprime P (derivative P) := hp
    exact ((u.mul_left pp.symm).mul_left
      (ih fun i b => h i (by omega))).add_mul_left_left _

lemma free {D : Derivation F K K} {x : K} (dx : D x = 1) : Transcendental F x := by
  intro h
  have e := ((minpoly.irreducible h.isIntegral).separable).aeval_derivative_ne_zero
    (minpoly.aeval F x)
  have c := D.map_aeval (minpoly F x) x
  rw [minpoly.aeval,map_zero,dx,smul_eq_mul,mul_one] at c
  exact e c.symm

omit [CharZero F] in
lemma scaled_pow (D : Derivation F K K) (u : K) (n : ℕ) :
    u*D (u^n) = (n:K)*u^n*D u := by
  cases n with
  | zero => simp
  | succ n =>
    rw [D.leibniz_pow,Nat.succ_sub_one,nsmul_eq_mul,smul_eq_mul,pow_succ]
    ring

#print axioms cop
#print axioms free
#print axioms scaled_pow
end
end SigmaWeightPure

/-! A polynomial orbit forces the coefficient of a logarithmic derivative to be a nonnegative integer. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

variable {D : Derivation F K K} {x w : K} {P : F[X]} {s : F}

omit [CharZero F] in
lemma iterate_eq (dx : D x=1)
    (eq : aeval x P*D w = algebraMap F K s*aeval x (derivative P)*w)
    (n : ℕ) : (aeval x P)^n*D^[n] w = aeval x (num P s n)*w := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have t := congrArg D ih
    rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,smul_eq_mul,D.map_aeval,dx,smul_eq_mul,mul_one] at t
    have p := scaled_pow D (aeval x P) n
    rw [D.map_aeval,dx,smul_eq_mul,mul_one] at p
    rw [Function.iterate_succ_apply',num]
    simp only [map_add,map_mul,aeval_C,map_sub,map_natCast,pow_succ]
    linear_combination (aeval x P)*t - (D^[n] w)*p +
      aeval x (num P s n)*eq - (n:K)*aeval x (derivative P)*ih

theorem integral (dx : D x=1) (hw : w ≠ 0)
    (eq : aeval x P*D w = algebraMap F K s*aeval x (derivative P)*w)
    (hp : P.Separable) (deg : 0< P.natDegree) {n : ℕ} (stop : D^[n] w=0) :
    ∃ i : ℕ, i< n ∧ s=i := by
  by_contra! h
  have u := iterate_eq dx eq n
  rw [stop,mul_zero] at u
  have z := transcendental_iff.mp (free dx) (num P s n) ((mul_eq_zero.mp u.symm).resolve_right hw)
  have e := cop hp h
  rw [z,isCoprime_zero_left] at e
  exact not_isUnit_of_natDegree_pos _ deg e

#print axioms iterate_eq
#print axioms integral
end
end SigmaWeightPure

/-! Hamiltonian brackets add weights. Iterating a bracket of nonzero weight terminates on an eigenvector in a finite-dimensional stable space. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

structure Bracket (F K : Type) [Field F] [Field K] [Algebra F K] where
  act : K → Derivation F K K
  skew : ∀ u v, act u v = -act v u
  jac : ∀ u v w, act u (act v w) = act (act u v) w + act v (act u w)

def stable (L : Bracket F K) (V : Submodule F K) :=
  ∀ u ∈ V, ∀ v ∈ V, L.act u v ∈ V

variable {L : Bracket F K} {x y u v f g w : K} {p t s : F} {V : Submodule F K}

omit [CharZero F] in
lemma Bracket.shift (h : L.act x f = p • f) (b : L.act x w = s • w) :
    L.act x (L.act f w) = (p+s) • L.act f w := by
  rw [L.jac,h,b,L.skew (p • f),Derivation.map_smul,L.skew w f,Derivation.map_smul,add_smul]
  simp

omit [CharZero F] in
lemma stable.ladder (c : stable L V) (vf : f∈V) (vw : w∈V)
    (h : L.act x f = p • f) (b : L.act x w = s • w) (n : ℕ) :
    (L.act f)^[n] w ∈ V ∧
    L.act x ((L.act f)^[n] w) = (s+n*p) • (L.act f)^[n] w := by
  induction n with
  | zero => simpa using And.intro vw b
  | succ n ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,show s+((n:F)+1)*p = p+(s+n*p) by ring]
    exact ⟨c _ vf _ ih.1,Bracket.shift h ih.2⟩

lemma stable.stop [FiniteDimensional F V] (c : stable L V) (vx : x∈V)
    (vf : f∈V) (vw : w∈V) (h : L.act x f = p • f) (b : L.act x w = s • w) (hp : p≠0) :
    ∃ n : ℕ, (L.act f)^[n] w = 0 := by
  let D : Module.End F V := (L.act x).toLinearMap.restrict (c _ vx)
  have inj : Function.Injective (fun n : ℕ => s+n*p) := by
    intro i j e
    exact_mod_cast (mul_right_cancel₀ hp (add_left_cancel e) : (i:F)=(j:F))
  by_contra! all
  apply Set.infinite_range_of_injective inj
  apply D.finite_hasEigenvalue.subset
  rintro _ ⟨n,rfl⟩
  obtain ⟨hv,e⟩ := c.ladder vf vw h b n
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := (⟨_,hv⟩ : V)) ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext e),?_⟩
  exact fun eq => all n (congrArg Subtype.val eq)

#print axioms Bracket.shift
#print axioms stable.ladder
#print axioms stable.stop
end
end SigmaWeightPure

/-! The last nonzero iterate, and the effect of dividing a derivation by a constant of that derivation. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

variable {L : Bracket F K} {x y u v f g w : K} {p t s : F} {V : Submodule F K}

lemma last_nonzero {Y : Type} [Zero Y] {D : Y → Y} {a : Y}
    (ha : a≠0) {m : ℕ} (e : D^[m] a=0) :
    ∃ j : ℕ, D^[j] a≠0 ∧ D (D^[j] a)=0 := by
  induction m with
  | zero => exact (ha e).elim
  | succ m ih =>
    by_cases b : D^[m] a=0
    · exact ih b
    · exact ⟨m,b,by simpa only [Function.iterate_succ_apply'] using e⟩

lemma stable.top [FiniteDimensional F V] (c : stable L V) (vx : x∈V)
    (vf : f∈V) (vw : w∈V) (h : L.act x f = p • f) (b : L.act x w = s • w) (hp : p≠0)
    (hw : w≠0) :
    ∃ (n : ℕ) (u : K), u∈V ∧ u≠0 ∧ L.act f u=0 ∧ L.act x u=(s+n*p) • u := by
  obtain ⟨n,e⟩ := c.stop vx vf vw h b hp
  obtain ⟨j,u,d⟩ := last_nonzero hw e
  obtain ⟨l,t⟩ := c.ladder vf vw h b j
  exact ⟨j,_,l,u,d,t⟩

omit [CharZero F] in
lemma iterate_scaled (D : Derivation F K K) (c : K) (hc : D c=0) (w : K) (n : ℕ) :
    (c • D : Derivation F K K)^[n] w = c^n*D^[n] w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',
      Derivation.smul_apply,D.leibniz,D.leibniz_pow,hc]
    simp [smul_eq_mul,pow_succ,mul_comm,mul_assoc]

lemma Bracket.self (L : Bracket F K) (x : K) : L.act x x=0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  apply mul_left_cancel₀ (two_ne_zero : (2:K)≠0)
  linear_combination L.skew x x

omit [CharZero F] in
lemma inverse_const (D : Derivation F K K) (t : K) (nt : t≠0) (e : D t=0) :
    D t⁻¹ = 0 := by
  have h := D.leibniz t t⁻¹
  rw [mul_inv_cancel₀ nt,Derivation.map_one_eq_zero,e,smul_zero,add_zero,smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left nt

#print axioms last_nonzero
#print axioms stable.top
#print axioms iterate_scaled
#print axioms Bracket.self
#print axioms inverse_const
end
end SigmaWeightPure

/-! A pair of opposite weights with separable product forces every other weight to be an integral multiple. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

variable {L : Bracket F K} {x y u v f g w : K} {p t s : F} {V : Submodule F K}

variable {P : F[X]} [FiniteDimensional F V]

lemma stable.integer_top (c : stable L V) (vx : x∈V) (vg : g∈V) (vu : u∈V)
    (eg : L.act x g = (-p) • g) (eu : L.act x u = s • u)
    (hp : p≠0) (ng : g≠0) (nu : u≠0) (kill : L.act f u=0)
    (pair : f*g = aeval x P) (sep : P.Separable) (deg : 0< P.natDegree) :
    ∃ i : ℕ, s/p=i := by
  let m := algebraMap F K
  have mp : m p≠0 := fun z => hp (m.injective (z.trans (map_zero m).symm))
  have pn := mul_ne_zero mp ng
  let d : Derivation F K K := (m p*g)⁻¹ • L.act g
  have dx : d x=1 := by
    unfold d
    rw [Derivation.smul_apply,smul_eq_mul,L.skew g x,eg,neg_smul,neg_neg,
      Algebra.smul_def,inv_mul_cancel₀ pn]
  have diff : f*L.act g u=m s*aeval x (derivative P)*u := by
    have t := congrArg (L.act u) pair
    rw [Derivation.leibniz,L.skew u g,L.skew u f,kill,neg_zero,smul_zero,add_zero,
      Derivation.map_aeval,L.skew u x,eu,smul_eq_mul,smul_eq_mul,Algebra.smul_def s u] at t
    unfold m
    linear_combination -t
  have e : aeval x P*d u = m (s/p)*aeval x (derivative P)*u := by
    unfold d
    rw [←pair,Derivation.smul_apply,smul_eq_mul,map_div₀]
    field_simp
    exact diff
  have k : L.act g (m p*g)=0 := by
    unfold m
    rw [Derivation.leibniz,L.self,Derivation.map_algebraMap,smul_zero,smul_zero,add_zero]
  obtain ⟨n,hn⟩ := c.stop vx vg vu eg eu (neg_ne_zero.mpr hp)
  have zn : d^[n] u=0 := by
    rw [show d=(m p*g)⁻¹ • L.act g from rfl,iterate_scaled _ _ (inverse_const _ _ pn k),hn,mul_zero]
  obtain ⟨j,_,a⟩ := integral dx nu e sep deg zn
  exact ⟨j,a⟩

#print axioms stable.integer_top
end
end SigmaWeightPure

/-! In a finite-dimensional bracket algebra a separable opposite pair rules out all intervening weights. -/

namespace SigmaWeightPure
noncomputable section
open Polynomial
open scoped Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

variable {L : Bracket F K} {x y u v f g w : K} {p t s : F} {V : Submodule F K}

variable {P : F[X]} [FiniteDimensional F V]

theorem stable.integer (c : stable L V) (vx : x∈V) (vf : f∈V) (vg : g∈V) (vw : w∈V)
    (ef : L.act x f=p • f) (eg : L.act x g=(-p) • g) (ew : L.act x w=s • w)
    (hp : p≠0) (ng : g≠0) (nw : w≠0)
    (pair : f*g=aeval x P) (sep : P.Separable) (deg : 0< P.natDegree) :
    ∃ i : ℤ, s=(i:F)*p := by
  obtain ⟨n,u,vu,nu,top,eu⟩ := c.top vx vf vw ef ew hp nw
  obtain ⟨j,je⟩ := c.integer_top vx vg vu eg eu hp ng nu top pair sep deg
  refine ⟨(j:ℤ)-n,?_⟩
  push_cast
  linear_combination (div_eq_iff hp).mp je

theorem stable.no_middle (c : stable L V) (vx : x∈V) (vf : f∈V) (vg : g∈V) (vw : w∈V)
    (ef : L.act x f=p • f) (eg : L.act x g=(-p) • g) (ew : L.act x w=s • w)
    (hp : p≠0) (ng : g≠0) (nw : w≠0)
    (pair : f*g=aeval x P) (sep : P.Separable) (deg : 0< P.natDegree)
    (ord : F →+ ℚ) (lo : 0< ord s) (hi : ord s< ord p) : False := by
  obtain ⟨i,rfl⟩ := c.integer vx vf vg vw ef eg ew hp ng nw pair sep deg
  have e : ord ((i:F)*p) = (i:ℚ)*ord p := by
    rw [←zsmul_eq_mul,map_zsmul,zsmul_eq_mul]
  rw [e] at hi lo
  have pos := lo.trans hi
  rcases le_or_gt i 0 with h|h
  · exact lo.not_ge (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) pos.le)
  · exact hi.not_ge (le_mul_of_one_le_left pos.le (by exact_mod_cast (show 1≤ i by omega)))

#print axioms stable.integer
#print axioms stable.no_middle
end
end SigmaWeightPure

/-! Generalized eigenvectors in a differential field, with the last nonzero derivative recorded explicitly. -/

namespace SigmaSpectrumPure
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
  obtain ⟨l,nl,hl⟩ := SigmaWeightPure.last_nonzero nx hj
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
end SigmaSpectrumPure

/-! In a field, multiplying two generalized eigenvectors adds the depths exactly. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! A strict cutoff in the sum of generalized eigenspaces, graded by an additive map. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! A leading generalized eigencomponent is unique, even when the chosen grading has ties outside the given support. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! Leading components of products and derivatives. At nonzero weight taking the derivative preserves the exact depth. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! Balancing a differentiated product at a nonzero leading weight gives an opposite pair of ordinary eigenvectors. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! Spectral decomposition with coefficients in the original invariant subspace. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! One rational linear functional orders every weight occurring in two finite decompositions. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! If any weight has positive grade, all weights of the squared factor have positive grade. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! Separable product rigidity rules out every intermediate positive weight, leaving an ordinary eigenvector. -/

namespace SigmaSpectrumPure
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeightPure
variable {L : SigmaWeightPure.Bracket F K} [FiniteDimensional F V] {P : F[X]}

lemma derivative_constant (L : SigmaWeightPure.Bracket F K) (w : K) (P : F[X]) :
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
end SigmaSpectrumPure

/-! If the squared factor has weight zero, both factors are generalized eigenvectors of weight zero. The degree drop leaves one of them invariant. -/

namespace SigmaSpectrumPure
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
end SigmaSpectrumPure

/-! A finite-dimensional bracket algebra cannot support a genuinely mixed differentiated square transition. -/

namespace SigmaSpectrumPure
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeightPure
variable {L : SigmaWeightPure.Bracket F K} [FiniteDimensional F V] {P : F[X]}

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
end SigmaSpectrumPure

/-! For a square transition at least one output must already be invertible in the algebra generated by the finite-dimensional space. -/

namespace SigmaSpectrumPure
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeightPure
variable {L : SigmaWeightPure.Bracket F K} [FiniteDimensional F V] {P : F[X]}

lemma action (L : SigmaWeightPure.Bracket F K) (row : x*x*y+1=(u+1)*aeval w P)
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
end SigmaSpectrumPure

/-! The square transition of the sigma problem cannot occur in a finite-dimensional stable space with both outputs nonunits. -/

namespace SigmaSpectrumPure
noncomputable section
open scoped Classical
open Module End Finset

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y u v w z : K} {p q t s : F} {m n : ℕ}

variable {V : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open Polynomial SigmaWeightPure
variable {L : SigmaWeightPure.Bracket F K} [FiniteDimensional F V] {P : F[X]}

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
end SigmaSpectrumPure

/-! A weighted two-variable determinant of commuting derivations defines a Poisson bracket. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

def coord (c : K) (P Q : Derivation F K K) (u : K) : Derivation F K K :=
  (c * P u) • Q - (c * Q u) • P

lemma eval_coord (c : K) (P Q : Derivation F K K) (u v : K) :
    coord c P Q u v = c * (P u * Q v - Q u * P v) := by
  simp only [coord,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
def plane (c : K) (h : Function.Commute P Q) : SigmaWeightPure.Bracket F K where
  act := coord c P Q
  skew u v := by rw [eval_coord,eval_coord]; ring
  jac u v w := by
    simp only [eval_coord,map_sub,Derivation.leibniz,smul_eq_mul,h u,h v,h w]
    ring

lemma plane_act (c : K) (h : Function.Commute P Q) (u v : K) :
    (plane c h).act u v = c * (P u * Q v - Q u * P v) :=
  eval_coord c P Q u v

#print axioms plane
#print axioms plane_act
end
end SigmaJacobianPlanePure

/-! Over a characteristic-zero field, lift derivations along any algebraic field extension. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E : Type} [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [CharZero K] [Algebra.IsAlgebraic K E]

theorem lift_derivation (E : Type) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
    [Algebra.IsAlgebraic K E] (P : Derivation F K K) :
    ∃ d : Derivation F E E, ∀ x : K, d (algebraMap K E x) = algebraMap K E (P x) := by
  have := Algebra.FormallyEtale.of_isSeparable K E
  let e := tensorKaehlerEquivOfFormallyEtale F K E
  let g := (Algebra.linearMap K E).comp P.liftKaehlerDifferential
  let f := (LinearMap.liftBaseChange E g).comp e.symm.toLinearMap
  refine ⟨f.compDer (D F E),fun x => ?_⟩
  change LinearMap.liftBaseChange E g (e.symm (D F E (algebraMap K E x))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,one_smul]
  change algebraMap K E (P.liftKaehlerDifferential (D F K x)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

#print axioms lift_derivation
end
end SigmaJacobianPlanePure

/-! Algebraic constants have zero derivative, and commuting derivations still commute after lifting. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra H E]

def raiseBase (H : Type) [Field H] [Algebra H E] (d : Derivation F E E)
    (hd : ∀ x : H, d (algebraMap H E x)=0) : Derivation H E E where
  toFun := d
  map_add' := map_add d
  map_smul' t x := by
    rw [RingHom.id_apply,Algebra.smul_def,Algebra.smul_def]
    rw [d.leibniz,hd,smul_zero,add_zero,smul_eq_mul]
  map_one_eq_zero' := d.map_one_eq_zero
  leibniz' := d.leibniz

lemma zero_alg [CharZero F] (d : Derivation F E E) {x : E} (hx : IsAlgebraic F x) :
    d x = 0 := by
  have hs := (minpoly.irreducible hx.isIntegral).separable
  have m := d.map_aeval (minpoly F x) x
  rw [minpoly.aeval,map_zero,smul_eq_mul] at m
  exact (mul_eq_zero.mp m.symm).resolve_left (hs.aeval_derivative_ne_zero (minpoly.aeval ..))

lemma commute_lift [Algebra K E] [CharZero K] [Algebra.IsAlgebraic K E]
    (h : Function.Commute P Q) (d e : Derivation F E E)
    (hd : ∀ x, d (algebraMap K E x)=algebraMap K E (P x))
    (he : ∀ x, e (algebraMap K E x)=algebraMap K E (Q x)) :
    Function.Commute d e := by
  have z (x : K) : ⁅d,e⁆ (algebraMap K E x)=0 := by
    rw [Derivation.commutator_apply,he,hd,hd,he,h x,sub_self]
  intro x
  exact sub_eq_zero.mp (zero_alg (raiseBase K ⁅d,e⁆ z) (Algebra.IsAlgebraic.isAlgebraic x))

#print axioms raiseBase
#print axioms zero_alg
#print axioms commute_lift
end
end SigmaJacobianPlanePure

/-! Lift the weighted bracket and change its field of constants at the same time. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem lift_plane (E H : Type) [Field E] [Field H] [Algebra F E] [Algebra K E]
    [IsScalarTower F K E] [Algebra F H] [Algebra H E] [IsScalarTower F H E]
    [CharZero K] [CharZero F] [Algebra.IsAlgebraic K E] [Algebra.IsAlgebraic F H]
    (c : K) (h : Function.Commute P Q) :
    ∃ L : SigmaWeightPure.Bracket H E, ∀ x y : K,
      L.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E ((plane c h).act x y) := by
  obtain ⟨d,hd⟩ := lift_derivation E P
  obtain ⟨e,he⟩ := lift_derivation E Q
  have z (g : Derivation F E E) (x : H) : g (algebraMap H E x)=0 :=
    zero_alg g (Algebra.IsAlgebraic.isAlgebraic x).algebraMap
  have w : Function.Commute (raiseBase H d (z d)) (raiseBase H e (z e)) :=
    commute_lift h d e hd he
  refine ⟨plane (algebraMap K E c) w,fun x y => ?_⟩
  rw [plane_act,plane_act]
  have e' (g : Derivation F E E) (x : E) : raiseBase H g (z g) x=g x := rfl
  simp only [e',hd,he,map_mul,map_sub]

#print axioms lift_plane
end
end SigmaJacobianPlanePure

/-! Taking linear combinations preserves closure under the bracket. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

lemma span_right {S : Set K} {x : K} (L : SigmaWeightPure.Bracket F K)
    (h : ∀ y∈S, L.act x y ∈ Submodule.span F S) :
    ∀ y∈Submodule.span F S, L.act x y ∈ Submodule.span F S := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y m => exact h y m
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add];exact Submodule.add_mem _ hy hz
  | smul t y _ hy => rw [Derivation.map_smul];exact Submodule.smul_mem _ t hy

lemma span_stable {S : Set K} (L : SigmaWeightPure.Bracket F K)
    (h : ∀ x∈S, ∀ y∈S, L.act x y ∈ Submodule.span F S) :
    stable L (Submodule.span F S) := by
  intro x hx
  apply span_right
  intro y hy
  rw [L.skew]
  exact Submodule.neg_mem _ (span_right L (h y hy) x hx)

#print axioms span_right
#print axioms span_stable
end
end SigmaJacobianPlanePure

/-! A finite-dimensional space remains finite-dimensional after taking its span over a larger field. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem finite_span [FiniteDimensional F V] :
    FiniteDimensional H (Submodule.span H (algebraMap K E '' (V : Set K))) := by
  obtain ⟨S,hs,e⟩ := Submodule.fg_def.mp ((Submodule.fg_iff_finiteDimensional V).mpr inferInstance)
  let W := Submodule.span H (algebraMap K E '' S)
  have sub : Submodule.span H (algebraMap K E '' (V : Set K)) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ V at hx
    rw [←e] at hx
    change algebraMap K E x ∈ W
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x,h,rfl⟩
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ xw yw => rw [map_add]; exact W.add_mem xw yw
    | smul t x _ xw =>
      rw [Algebra.smul_def,map_mul,← IsScalarTower.algebraMap_apply F K E,
        IsScalarTower.algebraMap_apply F H E,←Algebra.smul_def]
      exact W.smul_mem _ xw
  have : FiniteDimensional H W := Module.Finite.span_of_finite H (hs.image _)
  exact Submodule.finiteDimensional_of_le sub

#print axioms finite_span
end
end SigmaJacobianPlanePure

/-! If the inverse of an element is integral over a subalgebra containing the element, the inverse already belongs to the subalgebra. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

lemma recover (A : Subalgebra F K) {x : K} (hx : x∈A) (nx : x≠0)
    (hi : IsIntegral A x⁻¹) : x⁻¹ ∈ A := by
  let C := integralClosure A K
  let u : A := ⟨x,hx⟩
  let v : C := ⟨x⁻¹,(mem_integralClosure_iff A K).mpr hi⟩
  have e : algebraMap A C u * v = 1 := Subtype.ext (mul_inv_cancel₀ nx)
  have it : (algebraMap A C).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have : IsLocalHom (algebraMap A C) :=
    it.isLocalHom (fun _ _ h => Subtype.ext (congrArg (fun t : C => (t : K)) h))
  have hu := isUnit_of_map_unit (algebraMap A C) u (isUnit_iff_exists_inv.mpr ⟨v,e⟩)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  have eq : x * (y : K) = 1 := congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right eq]
  exact y.property

#print axioms recover
end
end SigmaJacobianPlanePure

/-! Inverting an original generator after an algebraic extension of constants gives an inverse in the original algebra. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

lemma descend [Algebra.IsAlgebraic F H] {x : K} {S : Set K} (hx : x∈S) (nx : x≠0)
    (hi : (algebraMap K E x)⁻¹ ∈
      Algebra.adjoin H (Submodule.span H (algebraMap K E '' S) : Set E)) :
    x⁻¹ ∈ Algebra.adjoin F S := by
  let A := Algebra.adjoin F S
  apply recover A (Algebra.subset_adjoin hx) nx
  have s : Submodule.span H (algebraMap K E '' S) ≤
      (Algebra.adjoin H (algebraMap K E '' S)).toSubmodule :=
    Submodule.span_le.mpr (fun _ h => Algebra.subset_adjoin h)
  have m := Algebra.adjoin_le (S := Algebra.adjoin H (algebraMap K E '' S))
    (s := (Submodule.span H (algebraMap K E '' S) : Set E)) (fun _ h => s h) hi
  apply (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K E) (algebraMap K E).injective).mp
  change IsIntegral A (algebraMap K E x⁻¹)
  rw [map_inv₀]
  generalize (algebraMap K E x)⁻¹ = t at m ⊢
  induction m using Algebra.adjoin_induction with
  | mem y h =>
    obtain ⟨z,hz,rfl⟩ := h
    have hz' : IsIntegral A z := isIntegral_algebraMap (x := (⟨z,Algebra.subset_adjoin hz⟩ : A))
    exact hz'.algebraMap
  | algebraMap u =>
    have hm : IsIntegral F (algebraMap H E u) :=
      (Algebra.IsAlgebraic.isAlgebraic u).isIntegral.algebraMap
    exact hm.tower_top
  | add _ _ _ _ h g => exact h.add g
  | mul _ _ _ _ h g => exact h.mul g

#print axioms descend
end
end SigmaJacobianPlanePure

/-! The square transition obstruction descends through a bracket-preserving field extension. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem pull [Algebra.IsAlgebraic F H] [IsAlgClosed H] [CharZero H]
    [FiniteDimensional F V] (L : SigmaWeightPure.Bracket H E)
    (B : SigmaWeightPure.Bracket F K)
    (compat : ∀ x y : K, L.act (algebraMap K E x) (algebraMap K E y) =
      algebraMap K E (B.act x y))
    (l : stable B V)
    (vq : q∈V) (va : a∈V) (vr : r∈V) (vb : b∈V) (nr : r≠0) (nb : b≠0)
    (row : b*r^2+1=(a+1)*(q^2+q+1)) (pair : B.act q a = r) :
    r⁻¹ ∈ Algebra.adjoin F (V : Set K) ∨ b⁻¹ ∈ Algebra.adjoin F (V : Set K) := by
  let I := algebraMap K E
  let W := Submodule.span H (I '' (V : Set K))
  have : FiniteDimensional H W := finite_span
  have m (x : K) (hx : x∈V) : I x∈W := Submodule.subset_span ⟨x,hx,rfl⟩
  have s : stable L W := by
    apply span_stable
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [compat]
    exact m _ (l _ hx _ hy)
  have row' : I b*I r^2+1=(I a+1)*(I q^2+I q+1) := by
    simpa only [map_add,map_mul,map_pow,map_one] using congrArg I row
  have pair' : L.act (I q) (I a)=I r := (compat q a).trans (congrArg I pair)
  rcases SigmaSpectrumPure.transition s (m q vq) (m a va) (m r vr) (m b vb)
      ((map_ne_zero_iff I I.injective).mpr nr)
      ((map_ne_zero_iff I I.injective).mpr nb)
      row' pair' with h|h
  · exact Or.inl (descend vr nr h)
  exact Or.inr (descend vb nb h)

#print axioms pull
end
end SigmaJacobianPlanePure

/-! For a weighted Jacobian bracket it suffices that the field of constants have characteristic zero. -/

namespace SigmaJacobianPlanePure
noncomputable section
open scoped Classical
open SigmaWeightPure KaehlerDifferential

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {P Q : Derivation F K K} {c q a r b : K} {V : Submodule F K}

theorem transition [CharZero F] [FiniteDimensional F V]
    (h : Function.Commute P Q) (l : stable (plane c h) V)
    (vq : q∈V) (va : a∈V) (vr : r∈V) (vb : b∈V) (nr : r≠0) (nb : b≠0)
    (row : b*r^2+1=(a+1)*(q^2+q+1))
    (pair : c * (P q * Q a - Q q * P a) = r) :
    r⁻¹ ∈ Algebra.adjoin F (V : Set K) ∨ b⁻¹ ∈ Algebra.adjoin F (V : Set K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  have : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨L,u⟩ := lift_plane E H c h
  exact pull L (plane c h) u l vq va vr vb nr nb row ((plane_act ..).trans pair)

#print axioms transition
end
end SigmaJacobianPlanePure

/-! The sum of all generalized eigenspaces forms a differential algebra. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

abbrev pool (D : Derivation F K K) := ⨆ p : F, part D p

lemma include_part (h : x ∈ part D p) : x ∈ pool D :=
  (le_iSup (part D) p) h

lemma closed (h : x ∈ pool D) : D x ∈ pool D := by
  refine Submodule.iSup_induction (motive := fun u => D u ∈ pool D) _ h
    (fun _ _ hx => include_part (part_map hx)) (by simp) ?_
  intro u v a b
  rw [map_add]
  exact Submodule.add_mem _ a b

variable [CharZero F]

lemma product_mem (h : x ∈ pool D) (g : y ∈ pool D) : x*y ∈ pool D := by
  refine Submodule.iSup_induction (motive := fun u => u*y ∈ pool D) _ h ?_ (by simp) ?_
  · intro i a hx
    refine Submodule.iSup_induction (motive := fun v => a*v ∈ pool D) _ g
      (fun _ _ hy => include_part (pair_mem hx hy)) (by simp) ?_
    intro u v e f
    rw [mul_add]
    exact Submodule.add_mem _ e f
  intro u v e f
  rw [add_mul]
  exact Submodule.add_mem _ e f

omit [CharZero F] in
lemma fixed (e : D x=0) : x ∈ pool D := by
  by_cases u : x=0
  · simp [u]
  exact include_part (constant 0 e u).member

def ringOf (D : Derivation F K K) : Subalgebra F K where
  carrier := ↑(pool D)
  add_mem' := (pool D).add_mem
  algebraMap_mem' := fun t => fixed (D.map_algebraMap t)
  one_mem' := fixed D.map_one_eq_zero
  mul_mem' := product_mem

lemma mem_ring : x ∈ ringOf D ↔ x ∈ pool D := Iff.rfl

omit [CharZero F] in
lemma contains [IsAlgClosed F] [FiniteDimensional F V]
    (c : ∀ z∈V,D z∈V) (hx : x ∈ V) : x ∈ pool D := by
  obtain ⟨s⟩ := packet c hx
  rw [←s.sum]
  exact Submodule.sum_mem _ fun p hp => include_part (s.spec p hp)

#print axioms include_part
#print axioms closed
#print axioms product_mem
#print axioms fixed
#print axioms mem_ring
#print axioms contains
end
end SigmaOrbitPure

/-! Finite spectral decompositions and the single weight forced by an inverse. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma expansion (c : x ∈ pool D) : Nonempty (Packet D ⊤ x) := by
  obtain ⟨s,hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp c
  obtain ⟨f,hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  let v (p : F) : K := (f p).val
  refine ⟨⟨s.filter (fun p => v p≠0),v,?_,fun p hp => (mem_filter.mp hp).2,
    fun p _ => Submodule.mem_top,fun p _ => (f p).property⟩⟩
  rw [sum_filter_of_ne (fun _ _ h => h)]
  exact hf

variable [CharZero F]

lemma ends (hx : x∈pool D) (hy : y∈pool D) (e : x*y=1) :
    ∃ p : F,x∈part D p ∧ y∈part D (-p) := by
  obtain ⟨u⟩ := expansion hx
  obtain ⟨v⟩ := expansion hy
  obtain ⟨o,l⟩ := grading (u.support ∪ v.support)
  have i : Set.InjOn o u.support := l.mono (fun _ h => mem_union_left _ h)
  have j : Set.InjOn o v.support := l.mono (fun _ h => mem_union_right _ h)
  obtain ⟨p,hp,a,b⟩ := u.big (left_ne_zero_of_mul_eq_one e) i
  obtain ⟨q,hq,c,d⟩ := v.big (right_ne_zero_of_mul_eq_one e) j
  obtain ⟨r,hr,f,g⟩ := u.small (left_ne_zero_of_mul_eq_one e) i
  obtain ⟨s,hs,h,k⟩ := v.small (right_ne_zero_of_mul_eq_one e) j
  have z := a.mul c
  have w := f.mul h
  rw [e] at z w
  have m := (z.same (constant o D.map_one_eq_zero one_ne_zero)).1
  have n := (w.same (constant (-o) D.map_one_eq_zero one_ne_zero)).1
  have o₁ := congrArg o m
  have o₂ := congrArg o n
  rw [map_add,map_zero] at o₁ o₂
  have u₁ : ∀ t∈u.support,t=p := fun t ht => i ht hp (by linarith [b t ht,g t ht,d s hs])
  have u₂ : ∀ t∈v.support,t=q := fun t ht => j ht hq (by linarith [d t ht,k t ht,b r hr])
  have qq : q = -p := eq_neg_of_add_eq_zero_right m
  exact ⟨p,by rw [u.only hp u₁]; exact a.member,
    by rw [←qq,v.only hq u₂]; exact c.member⟩

#print axioms expansion
#print axioms ends
end
end SigmaOrbitPure

/-! Units in the differential algebra are eigenvectors. Translating a nonconstant eigenvector by a scalar gives a nonunit. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma eigen (hx : x ∈ pool D) (hy : y ∈ pool D) (e : x*y=1) :
    ∃ p : F,D x=p • x := by
  obtain ⟨p,g,h⟩ := ends hx hy e
  obtain ⟨m,u,b⟩ := depth g (left_ne_zero_of_mul_eq_one e)
  obtain ⟨n,v,c⟩ := depth h (right_ne_zero_of_mul_eq_one e)
  have f := b.mul c
  rw [e,add_neg_cancel] at f
  have t : Depth D 0 1 0 1 := ⟨by simp,by simp,one_ne_zero⟩
  have z := f.same t
  have i : m=0 := by omega
  subst m
  exact ⟨p,b.start.symm ▸ b.base⟩

lemma translated (h : D x=p • x) (nx : x ≠ 0) (np : p≠0) (k : D y=0)
    (ny : y≠0) (v : z∈pool D) : (x+y)*z ≠ 1 := by
  intro e
  have b : Depth D p x 0 x :=
    ⟨by simp,by rw [apply_shift,h,sub_self],nx⟩
  have m : x+y∈pool D := Submodule.add_mem _ (include_part b.mem) (fixed k)
  obtain ⟨q,t⟩ := eigen m v e
  rw [map_add,k,add_zero,h] at t
  have j := congrArg D t
  rw [D.map_smul,D.map_smul,map_add,h,k,add_zero] at j
  have a : p=q := (smul_left_injective F (smul_ne_zero np nx)) j
  subst q
  rw [smul_add] at t
  exact smul_ne_zero np ny (add_left_cancel (show p • x + p • y = p • x+0 from
    t.symm.trans (add_zero _).symm))

omit [CharZero F] in
lemma inv_eigen (h : D x=p • x) : D (x⁻¹)=(-p) • x⁻¹ := by
  by_cases u : x=0
  · simp [u]
  apply mul_left_cancel₀ u
  have a := D.leibniz x (x⁻¹)
  rw [mul_inv_cancel₀ u,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul,h,
    Algebra.smul_def] at a
  rw [Algebra.smul_def,map_neg]
  linear_combination -a

#print axioms eigen
#print axioms translated
#print axioms inv_eigen
end
end SigmaOrbitPure

/-! Use maximal ideals of the algebra of finite spectral sums in the ambient field. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

structure Place (D : Derivation F K K) (P : K → Prop) : Prop where
  zero : P 0
  proper : ¬ P 1
  add : ∀ {x y}, P x → P y → P (x+y)
  sub : ∀ {x y}, P x → P y → P (x-y)
  mul : ∀ {x y}, x∈pool D → P y → P (x*y)
  prime : ∀ {x y}, x∈pool D → y∈pool D → P (x*y) → P x ∨ P y

lemma place [CharZero F] (hx : x ∈ pool D) (h : ∀ y∈pool D,x*y ≠ 1) :
    ∃ P : K → Prop, Place D P ∧ P x := by
  let R := ringOf D
  let v : R := ⟨x,hx⟩
  have n : v ∈ nonunits R := by
    intro e
    obtain ⟨z,t⟩ := e.exists_right_inv
    exact h z z.property (congrArg Subtype.val t)
  obtain ⟨I,m,e⟩ := exists_max_ideal_of_mem_nonunits n
  let P (a : K) := ∃ l : a ∈ R, (⟨a,l⟩ : R)∈I
  refine ⟨P,⟨⟨R.zero_mem,I.zero_mem⟩,?_,?_,?_,?_,?_⟩,⟨hx,e⟩⟩
  · rintro ⟨_,o⟩
    exact (I.ne_top_iff_one.mp m.ne_top) o
  · rintro a b ⟨i,j⟩ ⟨k,l⟩
    exact ⟨R.add_mem i k,I.add_mem j l⟩
  · rintro a b ⟨i,j⟩ ⟨k,l⟩
    exact ⟨R.sub_mem i k,I.sub_mem j l⟩
  · rintro a b i ⟨k,l⟩
    exact ⟨R.mul_mem i k,I.mul_mem_left ⟨a,i⟩ l⟩
  · rintro a b i j ⟨_,u⟩
    have z : (⟨a,i⟩ : R)*⟨b,j⟩∈I := u
    exact (m.isPrime.mem_or_mem z).imp (fun h => ⟨i,h⟩) (fun h => ⟨j,h⟩)

#print axioms place
end
end SigmaOrbitPure

/-! Produce stable finite-dimensional subspaces and a nonzero eigenvector in each nonzero one. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma combine {U V : Submodule F K} (u : ∀ z∈U,D z∈U) (v : ∀ z∈V,D z∈V) :
    ∀ z∈U ⊔ V,D z∈U ⊔ V := by
  intro z h
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp h
  exact Submodule.mem_sup.mpr ⟨D x,u x hx,D y,v y hy,(map_add D x y).symm⟩

def Held (D : Derivation F K K) (x : K) :=
  ∃ V : Submodule F K,FiniteDimensional F V ∧ x∈V ∧ ∀ t∈V,D t∈V

lemma held_zero (D : Derivation F K K) : Held D 0 :=
  ⟨⊥,inferInstance,by simp,by simp⟩

lemma held_shift (d : Held D (shift D p x)) : Held D x := by
  obtain ⟨V,t,b,c⟩ := d
  let U := Submodule.span F ({x} : Set K)
  have l : FiniteDimensional F U := FiniteDimensional.span_singleton F x
  have i : x∈U := Submodule.subset_span (Set.mem_singleton x)
  refine ⟨V ⊔ U,inferInstance,Submodule.mem_sup_right i,?_⟩
  intro y hy
  obtain ⟨a,ha,z,hz,rfl⟩ := Submodule.mem_sup.mp hy
  obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hz
  rw [map_add,D.map_smul]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (c a ha)) (Submodule.smul_mem _ s ?_)
  exact Submodule.mem_sup.mpr ⟨_,b,_,U.smul_mem p i,sub_add_cancel _ _⟩

lemma held_piece (h : Depth D p x n y) : Held D x := by
  induction n generalizing x with
  | zero =>
    rw [h.start]
    apply held_shift (p:=p)
    rw [h.stop]
    exact held_zero _
  | succ n ih => exact held_shift (ih h.step)

lemma held (e : x∈pool D) : Held D x := by
  refine Submodule.iSup_induction (motive := Held D) _ e ?_ (held_zero _) ?_
  · intro p w f
    by_cases b : w=0
    · rw [b]; exact held_zero _
    obtain ⟨n,v,h⟩ := depth f b
    exact held_piece h
  rintro a b ⟨U,i,m,p⟩ ⟨V,j,n,q⟩
  exact ⟨U ⊔ V,inferInstance,Submodule.mem_sup.mpr ⟨_,m,_,n,rfl⟩,combine p q⟩

lemma find_eigen [IsAlgClosed F] [FiniteDimensional F V] (v : x∈V) (u : x≠0)
    (c : ∀ y∈V,D y∈V) : ∃ p : F,∃ y∈V,y≠0 ∧ D y=p • y := by
  obtain ⟨t⟩ := packet c v
  obtain ⟨p,hp⟩ := t.nonempty u
  obtain ⟨n,y,g⟩ := depth (t.spec p hp) (t.ne p hp)
  exact ⟨p,y,terminal c (t.mem p hp) g,g.nonzero,g.base⟩

#print axioms combine
#print axioms held_zero
#print axioms held_shift
#print axioms held_piece
#print axioms held
#print axioms find_eigen
end
end SigmaOrbitPure

/-! At every prime ideal each nonzero element has a first derivative outside the ideal. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {P : K → Prop}

omit [CharZero F] in
lemma eigen_mem (h : D x=p • x) : x∈pool D := by
  by_cases u : x=0
  · simp [u]
  exact include_part (show Depth D p x 0 x from
    ⟨by simp,by rw [apply_shift,h,sub_self],u⟩).mem

omit [CharZero F] in
lemma Place.unit (t : Place D P) (e : D x=p • x) (u : x≠0) : ¬P x := by
  intro v
  have k := t.mul (eigen_mem (inv_eigen e)) v
  rw [inv_mul_cancel₀ u] at k
  exact t.proper k

omit [CharZero F] in
lemma Place.scalar (t : Place D P) (k : D x=0) (b : x≠0) : ¬P x :=
  t.unit (p:=0) (by rw [k,zero_smul]) b

omit [CharZero F] in
lemma Place.smul (t : Place D P) (a : F) (h : P x) : P (a • x) := by
  rw [Algebra.smul_def]
  exact t.mul (fixed (D.map_algebraMap a)) h

def Vanishes (D : Derivation F K K) (P : K → Prop) (x : K) (n : ℕ) :=
  (∀ i < n,P (D^[i] x)) ∧ ¬P (D^[n] x)

omit [CharZero F] in
theorem Place.first [IsAlgClosed F] (t : Place D P) (h : x ∈ pool D) (u : x≠0) :
    ∃ n, Vanishes D P x n := by
  by_cases a : ∃ n : ℕ, ¬P (D^[n] x)
  · exact ⟨Nat.find a,fun i hi => not_not.mp (Nat.find_min a hi),Nat.find_spec a⟩
  obtain ⟨V,l,v,c⟩ := held h
  let W : Submodule F K := {
    carrier := {y | y∈V ∧ ∀ n : ℕ,P (D^[n] y)}
    zero_mem' := ⟨V.zero_mem,fun n => by rw [Function.iterate_fixed D.map_zero]; exact t.zero⟩
    add_mem' := by
      rintro y z ⟨m,e⟩ ⟨k,f⟩
      refine ⟨V.add_mem m k,fun n => ?_⟩
      rw [←show ⇑(D.toLinearMap^n) = D^[n] from Module.End.coe_pow _ _]
      rw [map_add,Module.End.coe_pow]
      exact t.add (e n) (f n)
    smul_mem' := by
      rintro a y ⟨m,e⟩
      refine ⟨V.smul_mem _ m,fun n => ?_⟩
      rw [←show ⇑(D.toLinearMap^n) = D^[n] from Module.End.coe_pow _ _]
      rw [map_smul,Module.End.coe_pow]
      exact t.smul a (e n) }
  have b : W ≤ V := fun _ w => w.1
  have j : FiniteDimensional F W := Submodule.finiteDimensional_of_le b
  have r : x∈W := ⟨v,fun n => not_not.mp fun g => a ⟨n,g⟩⟩
  have s : ∀ z∈W,D z∈W := fun z e =>
    ⟨c z e.1,fun n => by rw [←Function.iterate_succ_apply]; exact e.2 _⟩
  obtain ⟨p,z,d,w,i⟩ := find_eigen r u s
  exact (t.unit i w (d.2 0)).elim

#print axioms eigen_mem
#print axioms Place.unit
#print axioms Place.scalar
#print axioms Place.smul
#print axioms Place.first
end
end SigmaOrbitPure

/-! Binomial formula for ordinary iterates of a derivation. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma iter_add (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x+y)=D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

lemma iter_sub (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x-y)=D^[n] x - D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sub]

lemma iter_fixed (h : D x=0) (n : ℕ) (y : K) :
    D^[n] (x*y)=x*D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,D.leibniz,h,mul_zero,
      add_zero,smul_eq_mul]

lemma leibniz (D : Derivation F K K) (n : ℕ) (x y : K) :
    D^[n] (x*y) = ∑ i∈range (n+1), (n.choose i:K)*D^[i] x*D^[n-i] y := by
  induction n with
  | zero => simp
  | succ n ih =>
    let f (i : ℕ) := (n.choose i:K)*D^[i+1] x*D^[n-i] y
    let g (i : ℕ) := (n.choose i:K)*D^[i] x*D^[n+1-i] y
    rw [Function.iterate_succ_apply',ih,map_sum]
    have step : ∀ i∈range (n+1),
        D ((n.choose i:K)*D^[i] x*D^[n-i] y) = f i+g i := by
      intro i hi
      have e := mem_range.mp hi
      dsimp only [f,g]
      rw [show n+1-i=(n-i)+1 by omega]
      simp only [Function.iterate_succ_apply',D.leibniz,smul_eq_mul,D.map_natCast]
      ring
    rw [sum_congr rfl step,sum_add_distrib,sum_range_succ f,sum_range_succ' g,
      sum_range_succ _ (n+1),sum_range_succ' _ n]
    have mid : ∑ i∈range n,f i + ∑ i∈range n,g (i+1) =
        ∑ i∈range n, ((n+1).choose (i+1):K)*D^[i+1] x*D^[n+1-(i+1)] y := by
      rw [←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [f,g]
      rw [Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right]
      ring
    rw [show _ + f n + (_ + g 0) = (∑ i∈range n,f i) + (∑ i∈range n,g (i+1)) +
          g 0 + f n by abel,mid]
    simp only [g,f,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,Nat.sub_self,
      Nat.sub_zero]

#print axioms iter_add
#print axioms iter_sub
#print axioms iter_fixed
#print axioms leibniz
end
end SigmaOrbitPure

/-! The first nonvanishing order of a product is the sum of the orders of its factors. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {P : K → Prop}

lemma Place.sum {ι : Type} (t : Place D P) {s : Finset ι} {f : ι → K}
    (h : ∀ i∈s,P (f i)) : P (∑ i∈s,f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using t.zero
  | @insert i s h₁ ih =>
    rw [sum_insert h₁]
    exact t.add (h _ (mem_insert_self _ _)) (ih fun j k => h _ (mem_insert_of_mem k))

lemma iterate_mem (hx : x∈pool D) (n : ℕ) : D^[n] x∈pool D := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact closed ih

lemma Place.right (t : Place D P) (v : y∈pool D) (a : P x) : P (x*y) :=
  mul_comm y x ▸ t.mul v a

lemma Vanishes.unique (a : Vanishes D P x n) (b : Vanishes D P x m) : n=m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (a.2 (b.1 n h)).elim
  · exact h
  · exact (b.2 (a.1 m h)).elim

variable [CharZero F]

lemma Vanishes.mul (t : Place D P) (hx : x∈pool D) (hy : y∈pool D)
    (a : Vanishes D P x n) (b : Vanishes D P y m) : Vanishes D P (x*y) (n+m) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have nat (i : ℕ) : (i:K) ∈ pool D := fixed (D.map_natCast _)
  let f (k i : ℕ) := (k.choose i:K)*D^[i] x*D^[k-i] y
  have kill (k i : ℕ) (h : i < n ∨ k-i < m) : P (f k i) := by
    rcases h with h|h
    · exact t.right (iterate_mem hy _) (t.mul (nat _) (a.1 _ h))
    · exact t.mul (product_mem (nat _) (iterate_mem hx _)) (b.1 _ h)
  constructor
  · intro k h
    rw [leibniz]
    exact t.sum fun i hi => kill k i (by have := mem_range.mp hi; omega)
  rw [leibniz]
  intro z
  have v : P (∑ i∈(range (n+m+1)).erase n,f (n+m) i) := by
    apply t.sum
    intro i hi
    have e := (mem_erase.mp hi).1
    have l := mem_range.mp (mem_erase.mp hi).2
    exact kill (n+m) i (by omega)
  have r : n ∈ range (n+m+1) := mem_range.mpr (by omega)
  rw [sum_erase_eq_sub r] at v
  have y' := t.sub z v
  change P ((∑ i∈range (n+m+1), f (n+m) i)-((∑ i∈range (n+m+1), f (n+m) i)-f (n+m) n)) at y'
  rw [sub_sub_cancel] at y'
  dsimp only [f] at y'
  rw [Nat.add_sub_cancel_left] at y'
  rcases t.prime (product_mem (nat _) (iterate_mem hx n)) (iterate_mem hy m) y' with g|g
  · rcases t.prime (nat _) (iterate_mem hx n) g with u|u
    · exact t.scalar (D.map_natCast _) (by exact_mod_cast
        (Nat.choose_pos (show n ≤ n+m by omega)).ne') u
    · exact a.2 u
  exact b.2 g

#print axioms Place.sum
#print axioms iterate_mem
#print axioms Place.right
#print axioms Vanishes.unique
#print axioms Vanishes.mul
end
end SigmaOrbitPure

/-! A nonzero scalar translate of a nonconstant eigenvector cannot be a square in the fraction field, even up to a constant. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma shift_ne (h : D x=p • x) (nx : x≠0) (np : p≠0) (k : D y=0) : x+y≠0 := by
  intro e
  have a := congrArg D e
  rw [map_zero,map_add,h,k,add_zero] at a
  exact smul_ne_zero np nx a

variable [CharZero F] [IsAlgClosed F]

theorem nonsquare (h : D x=p • x) (nx : x≠0) (np : p≠0) (k : D y=0)
    (ny : y≠0) (v : D z=0) (nz : z≠0) (i : w∈pool D) (j : r∈pool D)
    (e : (x+y)*r^2=z*w^2) : r=0 ∧ w=0 := by
  have m : x+y∈pool D := Submodule.add_mem _ (eigen_mem h) (fixed k)
  have t : r=0 := by
    by_contra o
    have u : w≠0 := fun a => (mul_ne_zero (shift_ne h nx np k)
      (pow_ne_zero 2 o)) (by rw [e,a]; ring)
    obtain ⟨P,l,pl⟩ := place m (fun _ b => translated h nx np k ny b)
    obtain ⟨s,g⟩ := l.first j o
    obtain ⟨t,f⟩ := l.first i u
    have a : Vanishes D P (x+y) 1 := by
      refine ⟨?_,?_⟩
      · intro b p
        have : b=0 := by omega
        subst b
        exact pl
      rw [Function.iterate_one,map_add,k,h,add_zero]
      intro a
      apply l.unit h nx
      simpa only [inv_smul_smul₀ np] using l.smul p⁻¹ a
    have c : Vanishes D P z 0 := ⟨by simp,l.scalar v nz⟩
    have d := a.mul l m (product_mem j j) (g.mul l j j g)
    have b := c.mul l (fixed v) (product_mem i i) (f.mul l i i f)
    rw [← sq,e,sq] at d
    have := d.unique b
    omega
  exact ⟨t,eq_zero_of_pow_eq_zero (show w^2=0 from (mul_eq_zero.mp
    (show z*w^2=0 by rw [← e,t]; ring)).resolve_left nz)⟩

#print axioms shift_ne
#print axioms nonsquare
end
end SigmaOrbitPure

/-! Multiply two finite sums by collecting terms of fixed total index. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma rectangle {f g : ℕ → K} {n m : ℕ}
    (a : ∀ i ≥ n,f i=0) (b : ∀ i ≥ m,g i=0) :
    (∑ i∈range n, f i)*(∑ j∈range m, g j) =
    ∑ k∈range (n+m), ∑ i∈range (k+1),f i*g (k-i) := by
  rw [sum_mul_sum,sum_sigma' (range n) (fun _ : ℕ => range m)
    (fun i j => f i*g j),sum_sigma' (range (n+m)) (fun k => range (k+1))
      (fun k i => f i*g (k-i))]
  refine sum_bij_ne_zero (fun x _ _ => ⟨x.1+x.2,x.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ h _
    simp only [mem_sigma,mem_range] at h ⊢
    omega
  · rintro ⟨i,j⟩ _ _ ⟨k,l⟩ _ _ e
    have h := congrArg Sigma.fst e
    have r := congrArg (fun z : Σ _i : ℕ, ℕ => z.2) e
    change i+j=k+l at h
    change i=k at r
    have : j=l := by omega
    rw [r,this]
  · rintro ⟨k,i⟩ h u
    simp only [mem_sigma,mem_range] at h
    change f i*g (k-i) ≠ 0 at u
    have c : i < n := lt_of_not_ge fun d => u (by rw [a i d,zero_mul])
    have d : k-i < m := lt_of_not_ge fun d => u (by rw [b _ d,mul_zero])
    refine ⟨⟨i,k-i⟩,mem_sigma.mpr ⟨mem_range.mpr c,mem_range.mpr d⟩,u,?_⟩
    change (⟨i+(k-i),i⟩ : Σ _i : ℕ, ℕ) = ⟨k,i⟩
    rw [show i+(k-i)=k by omega]
  · rintro ⟨i,j⟩ _ _
    exact congrArg (fun s => f i*g s) (Nat.add_sub_cancel_left i j).symm

#print axioms rectangle
end
end SigmaOrbitPure

/-! A finite Taylor evaluation used on elements killed by an iterate of the derivation. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

def term (D : Derivation F K K) (c x : K) (i : ℕ) : K := c^i * D^[i] x / i.factorial

def value (D : Derivation F K K) (c x : K) : K := ∑ᶠ i : ℕ,term D c x i

lemma after (h : D^[n] x=0) (l : n ≤ m) : D^[m] x=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,Function.iterate_add_apply,h,Function.iterate_fixed D.map_zero]

lemma cutoff (h : D^[n] x=0) (c : K) (i : ℕ) (l : n ≤ i) : term D c x i=0 := by
  rw [term,after h l,mul_zero,zero_div]

lemma eval_sum (h : ∀ i ≥ n,term D v x i=0) :
    value D v x = ∑ i∈range n,term D v x i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun e => hi (h _ e))

lemma eval_at (v : K) (h : D^[n] x=0) :
    value D v x = ∑ i∈range n,term D v x i := eval_sum (cutoff h v)

lemma eval_fixed (v : K) (f : D x=0) : value D v x=x := by
  rw [eval_at v (show D^[1] x=0 from f)]
  simp [term]

lemma eval_linear (v : K) (f : D (D x)=0) : value D v x=x+v*D x := by
  rw [eval_at v (show D^[2] x=0 from f)]
  simp [sum_range_succ,term]

lemma eval_add (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x+y)=value D v x+value D v y := by
  have a := after hx (le_max_left n m)
  have b := after hy (le_max_right n m)
  rw [eval_at v (show D^[max n m] (x+y)=0 by rw [iter_add,a,b,zero_add]),
    eval_at v a,eval_at v b,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [term,term,term,iter_add,mul_add,add_div]

lemma eval_sub (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x-y)=value D v x-value D v y := by
  have a := after hx (le_max_left n m)
  have b := after hy (le_max_right n m)
  rw [eval_at v (show D^[max n m] (x-y)=0 by rw [iter_sub,a,b,sub_zero]),
    eval_at v a,eval_at v b,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [term,term,term,iter_sub,mul_sub,sub_div]

#print axioms after
#print axioms cutoff
#print axioms eval_sum
#print axioms eval_at
#print axioms eval_fixed
#print axioms eval_linear
#print axioms eval_add
#print axioms eval_sub
end
end SigmaOrbitPure

/-! The finite Taylor substitution preserves products of elements with terminating series. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma kill_mul (h : D^[n] x=0) (k : D^[m] y=0) : D^[n+m] (x*y)=0 := by
  rw [leibniz]
  apply sum_eq_zero
  intro i _
  by_cases b : n ≤ i
  · rw [after h b,mul_zero,zero_mul]
  rw [after k (show m ≤ n+m-i by omega),mul_zero]

variable [CharZero K]

lemma coefficient (i j : ℕ) (x y v : K) :
    v^(i+j)*(((i+j).choose i:K)*x*y)/(i+j).factorial =
    (v^i*x/i.factorial)*(v^j*y/j.factorial) := by
  have a : (i.factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have b : (j.factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have c : ((i+j).factorial:K)≠0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have d : ((i+j).choose i:K)*(i.factorial:K)*j.factorial=(i+j).factorial := by
    have u := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at u
    exact_mod_cast u
  rw [pow_add,div_mul_div_comm,div_eq_div_iff c (mul_ne_zero a b),←d]
  ring

lemma term_mul (D : Derivation F K K) (v x y : K) (k : ℕ) :
    term D v (x*y) k = ∑ i∈range (k+1),term D v x i*term D v y (k-i) := by
  rw [term,leibniz,mul_sum,sum_div]
  apply sum_congr rfl
  intro i hi
  have p := coefficient i (k-i) (D^[i] x) (D^[k-i] y) v
  rw [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))] at p
  exact p

lemma eval_mul (v : K) (hx : D^[n] x=0) (hy : D^[m] y=0) :
    value D v (x*y)=value D v x*value D v y := by
  rw [eval_at v (kill_mul hx hy),eval_at v hx,eval_at v hy,
    rectangle (cutoff hx v) (cutoff hy v)]
  exact sum_congr rfl (fun i _ => term_mul _ _ _ _ _)

#print axioms kill_mul
#print axioms coefficient
#print axioms term_mul
#print axioms eval_mul
end
end SigmaOrbitPure

/-! Evaluate the square transition along a finite Taylor direction, including its derivative at the simple zero of the constant term. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma kill_add (h : D^[n] x=0) (k : D^[m] y=0) : D^[max n m] (x+y)=0 := by
  rw [iter_add,after h (le_max_left _ _),after k (le_max_right _ _),add_zero]

lemma kill_sq (h : D^[n] x=0) : D^[n+n] (x^2)=0 := by
  rw [sq]
  exact kill_mul h h

lemma eval_sq [CharZero K] (v : K) (h : D^[n] x=0) :
    value D v (x^2)=(value D v x)^2 := by
  rw [sq,eval_mul v h h,sq]

lemma first (h : D x=0) : D^[1] x=0 := h

lemma second (h : D (D x)=0) : D^[2] x=0 := h

lemma numeral (D : Derivation F K K) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n)=0 := by
  exact D.map_natCast n

variable [CharZero K]

lemma sample (e : b*r^2=a*x^2+(3*a-4)) (h : D a=1) (k : D (D b)=0)
    (u : D^[n] x=0) (v : D^[m] r=0) (z : K) :
    (b-a*D b+z*D b)*(value D (z-a) r)^2=z*(value D (z-a) x)^2+(3*z-4) := by
  have t := second (show D (D a)=0 by rw [h,D.map_one_eq_zero])
  have l : D (3*a-4)=3 := by simp [D.leibniz,h,numeral D 3,numeral D 4]
  have f : D (D (3*a-4))=0 := by rw [l]; exact numeral D 3
  have q := congrArg (value D (z-a)) e
  rw [eval_mul _ (second k) (kill_sq v),eval_add _ (kill_mul t (kill_sq u)) (second f),
    eval_mul _ t (kill_sq u),eval_sq _ u,eval_sq _ v,eval_linear _ k,
    eval_linear _ (show D (D a)=0 by rw [h,D.map_one_eq_zero]),eval_linear _ f,h,l] at q
  linear_combination q

lemma simple (e : b*r^2=a*x^2+(3*a-4)) (h : D a=1) (k : D (D b)=0)
    (u : D^[n] x=0) (v : D^[m] r=0) (w : K)
    (s : value D w r=0) (t : value D w x=0) : False := by
  have j : D^[2] a=0 := second (by rw [h,D.map_one_eq_zero])
  have r' : D^[m] (D r)=0 := by rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',v,D.map_zero]
  have x' : D^[n] (D x)=0 := by rw [←Function.iterate_succ_apply,Function.iterate_succ_apply',u,D.map_zero]
  have g : D b*r^2+2*(b*(r*D r)) = x^2+2*(a*(x*D x))+3 := by
    have b' := congrArg D e
    simp only [map_add,map_sub,D.leibniz,sq,smul_eq_mul,h] at b'
    norm_num [numeral D 3,numeral D 4] at b'
    linear_combination b'
  have y : D^[1] (2:K)=0 := first (numeral D 2)
  have i : D^[1] (3:K)=0 := first (numeral D 3)
  have f := congrArg (value D w) g
  rw [eval_add _ (kill_mul (first k) (kill_sq v)) (kill_mul y (kill_mul (second k) (kill_mul v r'))),
    eval_add _ (kill_add (kill_sq u) (kill_mul y (kill_mul j (kill_mul u x')))) i,
    eval_add _ (kill_sq u) (kill_mul y (kill_mul j (kill_mul u x'))),
    eval_mul _ (first k) (kill_sq v),eval_sq _ u,eval_sq _ v,
    eval_mul _ y (kill_mul (second k) (kill_mul v r')),eval_mul _ (second k) (kill_mul v r'),
    eval_mul _ v r',eval_mul _ y (kill_mul j (kill_mul u x')),eval_mul _ j (kill_mul u x'),
    eval_mul _ u x',s,t,eval_fixed _ (numeral D 3)] at f
  norm_num at f

#print axioms kill_add
#print axioms kill_sq
#print axioms eval_sq
#print axioms numeral
#print axioms first
#print axioms second
#print axioms sample
#print axioms simple
end
end SigmaOrbitPure

/-! Taylor substitutions inside a spectral algebra and operators that translate weights. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

omit [CharZero F] in
lemma iter_pool (h : ∀ v∈pool D,E v∈pool D) (e : x∈pool D) (n : ℕ) :
    E^[n] x ∈ pool D := by
  induction n with
  | zero => exact e
  | succ i ih => rw [Function.iterate_succ_apply']; exact h _ ih

lemma eval_pool (h : ∀ v∈pool D,E v∈pool D) (e : x∈pool D) (k : v∈pool D)
    (u : E^[n] x=0) : value E v x∈pool D := by
  rw [eval_at v u]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [term,div_eq_mul_inv]
  exact product_mem (product_mem (show v^i∈ringOf D from (ringOf D).pow_mem k _)
    (iter_pool h e _)) (eigen_mem (inv_eigen
      (show D (i.factorial:K)=(0:F) • (i.factorial:K) by rw [D.map_natCast,zero_smul])))

omit [CharZero F] in
lemma stable_operator (t : ∀ x,D (E x)=E (D x)+s • E x) :
    ∀ y∈pool D,E y ∈pool D := by
  intro y hy
  refine Submodule.iSup_induction (motive := fun u => E u ∈ pool D) _ hy ?_ (by simp) ?_
  · intro p w hw
    have move (n : ℕ) : (shift D (p+s)^n) (E w)=E ((shift D p^n) w) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',Module.End.mul_apply,ih,apply_shift,t,
          pow_succ' (shift D p),Module.End.mul_apply,apply_shift,map_sub,E.map_smul,add_smul]
        abel
    obtain ⟨n,b⟩ := (mem_maxGenEigenspace _ _ _).mp hw
    apply include_part (p:=p+s)
    apply (mem_maxGenEigenspace _ _ _).mpr
    exact ⟨n,(move n).trans ((congrArg E b).trans E.map_zero)⟩
  intro u v e f
  rw [map_add]
  exact Submodule.add_mem _ e f

#print axioms iter_pool
#print axioms eval_pool
#print axioms stable_operator
end
end SigmaOrbitPure

/-! Specialize at A = 0 and A = 4/3. The first value forces an eigenvector and the second forces its nonzero scalar translate to be a square. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

omit [CharZero F] in
lemma inv_fixed (k : D x=0) : D (x⁻¹)=0 := by
  have h := inv_eigen (p:=0) (show D x=(0:F) • x by rw [k,zero_smul])
  simpa using h

variable [CharZero K] [IsAlgClosed F]

theorem obstruction (e : b*r^2=a*x^2+(3*a-4))
    (a₁ : D a=0) (b₁ : D b≠0)
    (h : E a=1) (c : E (E b)=0) (d : D (E b)=0) (i : E b≠0)
    (u : E^[n] x=0) (v : E^[m] r=0)
    (j : x∈pool D) (l : r∈pool D) (f : b∈pool D) (k : ∀ y∈pool D,E y∈pool D) :
    False := by
  let B := b-a*E b
  have o : D B≠0 := by
    rw [show D B=D b by simp [B,D.leibniz,a₁,d]]
    exact b₁
  have nb : B≠0 := fun z => o (z ▸ D.map_zero)
  have z₀ := sample e h c u v 0
  have z₁ := sample e h c u v (4/3)
  have r₀ := eval_pool k l (fixed (show D (0-a)=0 by rw [map_sub,map_zero,a₁,sub_zero])) v
  have bn : B ∈ pool D := Submodule.sub_mem _ f (product_mem (fixed a₁) (fixed d))
  have w : B*((value E (0-a) r)^2*(-4:K)⁻¹)=1 := by
    dsimp only [B]
    rw [←mul_assoc]
    have g : (b-a*E b)*value E (0-a) r^2 = -4 := by linear_combination z₀
    rw [g,mul_inv_cancel₀ (by norm_num)]
  obtain ⟨p,y⟩ := eigen bn (product_mem (product_mem r₀ r₀)
    (fixed (inv_fixed (show D (-4)=0 by rw [map_neg,numeral D 4,neg_zero]))))
    (show B*(value E (0-a) r*value E (0-a) r*(-4:K)⁻¹)=1 by rw [←sq]; exact w)
  have np : p≠0 := fun p₀ => o (by rw [y,p₀,zero_smul])
  have z : D (4/3)=0 := by
    rw [div_eq_mul_inv,D.leibniz,inv_fixed (numeral D 3),numeral D 4]
    simp
  have r₁ : D (4/3-a)=0 := by rw [map_sub,z,a₁,sub_zero]
  have m₁ : D (4/3*E b)=0 := by simp [D.leibniz,z,d]
  obtain ⟨s,t⟩ := nonsquare y nb np m₁ (mul_ne_zero (by norm_num) i) z
    (by norm_num) (eval_pool k j (fixed r₁) u) (eval_pool k l (fixed r₁) v)
    (show (B+4/3*E b)*value E (4/3-a) r^2=4/3*value E (4/3-a) x^2 by
      dsimp only [B]
      linear_combination z₁)
  exact simple e h c u v _ s t

#print axioms inv_fixed
#print axioms obstruction
end
end SigmaOrbitPure

/-! A positive leading weight forces the top part of the cofactor to have weight zero and to be constant along the derivation. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma leading (a₀ : D a=0) (a₁ : a≠0) (z₀ : D z=0)
    (e : b*D x^2=a*x^2+z) (f : Head D o x p v) (k : Head D o b q w)
    (u : 0 < o p) :
    q=0 ∧ D w=0 ∧ w*(D v)^2=a*v^2 := by
  have np : p≠0 := fun d => by rw [d,map_zero] at u; exact lt_irrefl _ u
  have g := f.der np
  have r := k.mul (g.mul g)
  have t := (constant o a₀ a₁).mul (f.mul f)
  rw [zero_add] at t
  have c : z∈lower D o (o (p+p)) := by
    by_cases n : z=0
    · rw [n]; exact Submodule.zero_mem _
    exact lower_mem (constant o z₀ n).member (by rw [map_zero,map_add]; linarith)
  have t' : Head D o (a*(x*x)+z) (p+p) (a*(v*v)) := by
    refine ⟨t.member,t.ne,?_⟩
    rw [add_sub_right_comm]
    exact Submodule.add_mem _ t.rest c
  rw [sq,sq] at e
  rw [e] at r
  obtain ⟨s,h⟩ := r.same t'
  have l : q=0 := add_right_cancel (s.trans (zero_add _).symm)
  subst q
  obtain ⟨n,d,i⟩ := depth f.member f.ne
  obtain ⟨m,y,j⟩ := depth k.member k.ne
  have jd := i.der np
  have aa : Depth D 0 a 0 a :=
    ⟨by simp,by rw [apply_shift,a₀,zero_smul,sub_zero],a₁⟩
  have r1 := j.mul (jd.mul jd)
  have r2 := aa.mul (i.mul i)
  rw [h] at r1
  have eq := r1.same r2
  have mz : m=0 := by omega
  subst m
  exact ⟨rfl,by rw [j.start,j.base,zero_smul],by rw [sq,sq]; exact h⟩

#print axioms leading
end
end SigmaOrbitPure

/-! The scalar in the top component of the cofactor is the inverse square of the leading weight. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]

lemma scale (a₀ : D a=0) (w₀ : D w=0) (e : w*(D v)^2=a*v^2)
    (i : v ∈ part D p) (j : v≠0) (t : p≠0) :
    w = (p^2)⁻¹ • a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨n,b,h⟩ := depth i j
  have u : shift D 0 w=0 := by rw [apply_shift,w₀,zero_smul,sub_zero]
  have r : shift D 0 a=0 := by rw [apply_shift,a₀,zero_smul,sub_zero]
  have c := h.der t
  have f := shift_eigen u (p+p) (D v*D v) (n+n)
  have g := shift_eigen r (p+p) (v*v) (n+n)
  rw [sq,sq] at e
  rw [e,g,c.lead c,h.lead h] at f
  have m : ((n+n).choose n:K)≠0 := by exact_mod_cast
    (Nat.choose_pos (show n ≤ n+n by omega)).ne'
  have d : a=w*(algebraMap F K p)^2 := by
    simp only [Algebra.smul_def] at f
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero m h.nonzero) h.nonzero)
    linear_combination f
  rw [Algebra.smul_def,map_inv₀,map_pow,d]
  have z : algebraMap F K p≠0 := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t
  field_simp

#print axioms scale
end
end SigmaOrbitPure

/-! Find an eigenvector of minimum grade. No element of the stable space can lie strictly below it. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

def Floor (D : Derivation F K K) (V : Submodule F K) (o : F →+ ℚ) (p : F) :=
  ∀ q : F, ∀ w∈V, w≠0 → D w=q • w → o p ≤ o q

variable [IsAlgClosed F] [FiniteDimensional F V]

lemma under (c : ∀ t∈V,D t∈V) {l : ℚ} (u : x∈V) (b : x∈lower D o l)
    (n : x≠0) : ∃ q : F,∃ y∈V, y≠0 ∧ D y=q • y ∧ o q < l := by
  let W := V ⊓ lower D o l
  have : FiniteDimensional F W :=
    Submodule.finiteDimensional_of_le (show W ≤ V from inf_le_left)
  have s : ∀ z∈W,D z∈W := fun z e => ⟨c _ e.1,lower_map e.2⟩
  obtain ⟨q,y,i,j,w⟩ := find_eigen (show x∈W from ⟨u,b⟩) n s
  have h : Depth D q y 0 y := ⟨by simp,by rw [apply_shift,w,sub_self],j⟩
  exact ⟨q,y,i.1,j,w,(show Head D o y q y from ⟨h.mem,j,by simp⟩).lt i.2⟩

lemma lowest (c : ∀ t∈V,D t∈V) (u : x∈V) (b : x∈lower D o 0) (n : x≠0) :
    ∃ p : F,∃ y∈V,y≠0 ∧ D y=p • y ∧ o p < 0 ∧ Floor D V o p := by
  let S : Set F := {p | ∃ y∈V,y≠0 ∧ D y=p • y}
  have e : S.Finite := by
    let T : Module.End F V := D.toLinearMap.restrict c
    apply T.finite_hasEigenvalue.subset
    rintro p ⟨y,v,n,h⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := (⟨_,v⟩ : V))
      ⟨Module.End.mem_eigenspace_iff.mpr (Subtype.ext h),fun t => n (congrArg Subtype.val t)⟩
  obtain ⟨q,y,v,h,f,t⟩ := under c u b n
  have m : q∈e.toFinset := e.mem_toFinset.mpr ⟨y,v,h,f⟩
  obtain ⟨p,g,a⟩ := exists_min_image _ o ⟨q,m⟩
  obtain ⟨w,s,l,k⟩ := e.mem_toFinset.mp g
  exact ⟨p,w,s,l,k,lt_of_le_of_lt (a q m) t,
    fun i z d j r => a i (e.mem_toFinset.mpr ⟨z,d,j,r⟩)⟩

lemma Floor.vanish (h : Floor D V o p) (c : ∀ t∈V,D t∈V) (u : x∈V)
    (b : x∈lower D o (o p)) : x=0 := by
  by_contra n
  obtain ⟨q,y,v,i,d,e⟩ := under c u b n
  exact (not_lt_of_ge (h q y v i d)) e

#print axioms under
#print axioms lowest
#print axioms Floor.vanish
end
end SigmaOrbitPure

/-! An operator with strictly negative weight acts locally nilpotently on a stable finite-dimensional space. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {E : Derivation F K K}

lemma slope (t : ∀ x,D (E x)=E (D x)+p • E x) (h : x∈part D q) :
    E x∈part D (q+p) := by
  have move (n : ℕ) : (shift D (q+p)^n) (E x)=E ((shift D q^n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Module.End.mul_apply,ih,apply_shift,t,pow_succ' (shift D q),
        Module.End.mul_apply,apply_shift,map_sub,E.map_smul,add_smul]
      abel
  obtain ⟨n,b⟩ := (mem_maxGenEigenspace _ _ _).mp h
  exact (mem_maxGenEigenspace _ _ _).mpr ⟨n,(move n).trans ((congrArg E b).trans E.map_zero)⟩

lemma descend (t : ∀ x,D (E x)=E (D x)+p • E x) {l : ℚ} (h : x∈lower D o l) :
    E x∈lower D o (l+o p) := by
  refine lower_induct (motive := fun z => E z∈lower D o (l+o p)) h ?_ (by simp) ?_
  · intro q b y i
    exact lower_mem (slope t i) (by rw [map_add]; linarith)
  intro y z i j
  rw [map_add]
  exact Submodule.add_mem _ i j

lemma start (h : x∈pool D) (o : F →+ ℚ) : ∃ l : ℚ, x∈lower D o l := by
  refine Submodule.iSup_induction (motive := fun y => ∃ l,y∈lower D o l) _ h
    (fun p _ i => ⟨o p+1,lower_mem i (by linarith)⟩) ⟨0,by simp⟩ ?_
  rintro y z ⟨l,u⟩ ⟨k,v⟩
  exact ⟨max l k,Submodule.add_mem _ (lower_move u (le_max_left _ _))
    (lower_move v (le_max_right _ _))⟩

theorem stop [IsAlgClosed F] [FiniteDimensional F W]
    (c : ∀ z∈W,D z∈W) (f : ∀ z∈W,E z∈W) (lx : x∈W)
    (b : Floor D W o s) (h : o p < 0) (t : ∀ x,D (E x)=E (D x)+p • E x) :
    ∃ n : ℕ,E^[n] x=0 := by
  obtain ⟨l,u⟩ := start (contains c lx) o
  obtain ⟨n,i⟩ := exists_nat_gt ((l-o s)/(-o p))
  rw [div_lt_iff₀ (by linarith : 0 < -o p)] at i
  have j (m : ℕ) : E^[m] x ∈ W ∧ E^[m] x ∈ lower D o (l+m*o p) := by
    induction m with
    | zero => simpa using And.intro lx u
    | succ m ih =>
      rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,←add_assoc]
      exact ⟨f _ ih.1,descend t ih.2⟩
  exact ⟨n,b.vanish c (j n).1 (lower_move (j n).2 (by linarith))⟩

#print axioms slope
#print axioms descend
#print axioms start
#print axioms stop
end
end SigmaOrbitPure

/-! Two nested spaces for a Poisson bracket and a normalized lowering operator. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}

structure Action (L : SigmaWeightPure.Bracket F K) (V W : Submodule F K) : Prop where
  low : stable L V
  inc : V ≤ W
  high : ∀ x∈V,∀ y∈W,L.act x y∈W

omit [CharZero F] in
lemma commute (e : L.act a g=p • g) (z : K) :
    L.act a (L.act g z)=L.act g (L.act a z)+p • L.act g z := by
  rw [L.jac,e,L.skew (p • g),Derivation.map_smul,L.skew z g]
  simp [add_comm]

omit [CharZero F] in
lemma norm_ne (v : L.act a g=p • g) (i : p≠0) (j : g≠0) : L.act g a≠0 := by
  rw [L.skew,v]
  exact neg_ne_zero.mpr (smul_ne_zero i j)

lemma norm_fixed (v : L.act a g=p • g) : L.act g ((L.act g a)⁻¹)=0 := by
  apply inv_fixed
  rw [L.skew g a,v,map_neg,Derivation.map_smul,L.self,smul_zero,neg_zero]

abbrev normOp (L : SigmaWeightPure.Bracket F K) (a g : K) : Derivation F K K :=
  (L.act g a)⁻¹ • L.act g

lemma norm_pool (v : L.act a g=p • g) : ∀ y∈pool (L.act a),normOp L a g y∈pool (L.act a) := by
  intro y h
  have m := commute v a
  rw [L.self,Derivation.map_zero,zero_add] at m
  exact product_mem (eigen_mem (inv_eigen m)) (stable_operator (commute v) y h)

omit [CharZero F] in
lemma norm_one (v : L.act a g=p • g) (i : p≠0) (j : g≠0) : normOp L a g a=1 :=
  inv_mul_cancel₀ (norm_ne v i j)

omit [CharZero F] in
lemma norm_value (i : L.act g a≠0) (z : L.act g (b-s • a)=0) :
    normOp L a g b = algebraMap F K s := by
  rw [map_sub,Derivation.map_smul,sub_eq_zero,Algebra.smul_def] at z
  rw [normOp,Derivation.smul_apply,smul_eq_mul,z,mul_left_comm,inv_mul_cancel₀ i,mul_one]

lemma norm_stop [IsAlgClosed F] [FiniteDimensional F W] (d : Action L V W) (m : a∈V)
    (w : g∈V) (v : L.act a g=p • g) (i : o p < 0) (j : g≠0) (u : x∈W) :
    ∃ n : ℕ,(normOp L a g)^[n] x=0 := by
  have z : g∈lower (L.act a) o 0 :=
    lower_mem (show Depth (L.act a) p g 0 g from
      ⟨by simp,by rw [apply_shift,v,sub_self],j⟩).mem i
  obtain ⟨_,_,_,_,_,_,f⟩ := lowest (d.high _ m) (d.inc w) z j
  obtain ⟨n,t⟩ := stop (d.high _ m) (d.high _ w) u f i (commute v)
  exact ⟨n,by rw [normOp,SigmaWeightPure.iterate_scaled _ _ (norm_fixed v),t,mul_zero]⟩

#print axioms commute
#print axioms norm_ne
#print axioms norm_fixed
#print axioms norm_pool
#print axioms norm_one
#print axioms norm_value
#print axioms norm_stop
end
end SigmaOrbitPure

/-! A lowest weight in the cofactor space determines a terminating transverse direction. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

lemma transverse (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4))
    (z : b-s • a∈lower (L.act a) o 0) (n : b ≠ s • a) (i : s≠0) : False := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have l := d.low _ m
  have v := V.sub_mem k (V.smul_mem s m)
  have w : L.act a b≠0 := by
    intro t
    have j := constant o (show L.act a (b-s • a)=0 by
      rw [map_sub,Derivation.map_smul,L.self,t,smul_zero,sub_zero]) (sub_ne_zero.mpr n)
    exact lt_irrefl 0 (by simpa using j.lt z)
  obtain ⟨p,g,y,j,r,h,f⟩ := lowest l v z (sub_ne_zero.mpr n)
  have np : p≠0 := fun a => by rw [a,map_zero] at h; exact lt_irrefl _ h
  have t : L.act g (b-s • a)=0 := by
    apply f.vanish l (d.low _ y _ v)
    simpa only [zero_add] using descend (commute r) z
  have e' := norm_value (norm_ne r np j) t
  have h₁ : normOp L a g (normOp L a g b)=0 := by rw [e',Derivation.map_algebraMap]
  have h₂ : L.act a (normOp L a g b)=0 := by rw [e',Derivation.map_algebraMap]
  have h₃ : normOp L a g b ≠ 0 := by
    rw [e']
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr i
  obtain ⟨n₁,u₁⟩ := norm_stop d m y r h j u
  obtain ⟨n₂,u₂⟩ := norm_stop d m y r h j (d.high _ m _ u)
  have x' := contains (d.high _ m) u
  exact obstruction e (L.self _) w (norm_one r np j) h₁ h₂ h₃ u₁ u₂ x' (closed x')
    (contains l k) (norm_pool r)

#print axioms transverse
end
end SigmaOrbitPure

/-! The spectral obstruction excludes a positive leading weight in any grading of the large coordinate. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

lemma positive (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (l : Head (L.act a) o x p v) (t : Head (L.act a) o b q w)
    (j : 0 < o p) : False := by
  have h : L.act a (3*a-4)=0 := by
    rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
    simp
  obtain ⟨z,g,c⟩ := leading (L.self _) a₁ h e l t j
  have i : p≠0 := fun f => by rw [f,map_zero] at j; exact lt_irrefl _ j
  have eq := scale (L.self _) g c l.member l.ne i
  have b' := t.rest
  rw [z,map_zero,eq] at b'
  exact transverse d m k u e b' (n _) (inv_ne_zero (pow_ne_zero _ i))

theorem nilpotent (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) : x∈part (L.act a) 0 := by
  by_cases z : x=0
  · rw [z]; exact Submodule.zero_mem _
  have nb : b≠0 := by simpa using n 0
  obtain ⟨c⟩ := packet (d.high _ m) u
  obtain ⟨f⟩ := packet (d.low _ m) k
  obtain ⟨o,s⟩ := grading (insert 0 (c.support ∪ f.support))
  have i : Set.InjOn o c.support := s.mono fun _ h =>
    mem_insert_of_mem (mem_union_left _ h)
  have j : Set.InjOn o f.support := s.mono fun _ h =>
    mem_insert_of_mem (mem_union_right _ h)
  obtain ⟨p,hp,r,l⟩ := c.big z i
  obtain ⟨_,_,g,_⟩ := f.big nb j
  obtain ⟨q,hq,t,v⟩ := c.small z i
  obtain ⟨_,_,w,_⟩ := f.small nb j
  have upper := not_lt.mp (positive d m k u e n a₁ r g)
  have low := not_lt.mp (positive d m k u e n a₁ t w)
  change -(o q) ≤ 0 at low
  have zero (y) (hy : y ∈ c.support) : y=0 := by
    apply s (mem_insert_of_mem (mem_union_left _ hy)) (mem_insert_self _ _)
    rw [map_zero]
    linarith [l y hy,v y hy]
  rw [c.only hp (fun y hy => (zero _ hy).trans (zero _ hp).symm)]
  exact (zero _ hp) ▸ r.member

#print axioms positive
#print axioms nilpotent
end
end SigmaOrbitPure

/-! The nilpotent case forces the cofactor to be quadratic in the flow parameter. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma nil_fixed (h : D x=0) : x∈part D 0 := by
  by_cases z : x=0
  · rw [z];exact Submodule.zero_mem _
  exact (constant 0 h z).member

variable [CharZero F]

lemma nil_mul (h : x∈part D 0) (k : y∈part D 0) : x*y∈part D 0 := by
  simpa only [zero_add] using pair_mem h k

lemma nil_of_mul (g : x∈pool D) (i : x≠0) (h : y∈part D 0) (k : y≠0)
    (e : x*y∈part D 0) : x∈part D 0 := by
  obtain ⟨c⟩ := expansion g
  obtain ⟨o,j⟩ := grading c.support
  have go {s : F →+ ℚ} {p : F} {v : K} (b : Head D s x p v) : p=0 := by
    have w : Head D s y 0 y := ⟨h,k,by simp⟩
    have z : Head D s (x*y) 0 (x*y) := ⟨e,mul_ne_zero i k,by simp⟩
    simpa using ((b.mul w).same z).1
  obtain ⟨p,hp,r,m⟩ := c.big i j
  obtain ⟨q,_,t,n⟩ := c.small i j
  have eq : q=p := (go t).trans (go r).symm
  have one (z) (hz : z∈c.support) := j hz hp
    (le_antisymm (m z hz) (by rw [←eq];exact n z hz))
  have a := r.member
  rw [←c.only hp one,go r] at a
  exact a

lemma second_order (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0)
    (a₀ : a≠0) (m : b∈pool D) (b₁ : b≠0) (v : Depth D 0 x (n+1) w) :
    D (D (D b))=0 := by
  have l := v.zero_step
  have u := nil_mul l.mem l.mem
  rw [←sq] at u
  have t := nil_mul v.mem v.mem
  rw [←sq] at t
  have s := nil_of_mul m b₁ u (pow_ne_zero _ l.input_ne)
    (by rw [e]; exact Submodule.add_mem _ (nil_mul (nil_fixed h) t) (nil_fixed k))
  obtain ⟨j,y,f⟩ := depth s b₁
  have r := f.mul (l.mul l)
  have a' : Depth D 0 a 0 a :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],a₀⟩
  have s' := a'.mul (v.mul v)
  rw [zero_add,zero_add,zero_add] at s'
  rw [zero_add,zero_add,←sq,e] at r
  rw [←sq] at s'
  have i : j=2 := by
    by_cases j₀ : j+(n+n)=0
    · rw [j₀] at r
      have d := r.base
      rw [← r.start,map_add,k,add_zero,zero_smul] at d
      exact (s'.zero_step.input_ne d).elim
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero j₀
    rw [hi] at r
    have d := r.zero_step
    rw [map_add,k,add_zero] at d
    have : i=n+1+n := d.same s'.zero_step
    omega
  subst j
  rw [f.zero_step.zero_step.start,f.base,zero_smul]

#print axioms nil_fixed
#print axioms nil_mul
#print axioms nil_of_mul
#print axioms second_order
end
end SigmaOrbitPure

/-! Differentiate the transition through the last nonzero iterate to fix the second derivative of the cofactor. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}

lemma ladder (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (n : ℕ) :
    2*b*D (D (D^[n] x))+(2*n+1)*D b*D (D^[n] x)=
      (2*a-(n:K)^2*D (D b))*D^[n] x := by
  induction n with
  | zero =>
    have l := congrArg D e
    rw [map_add,k,add_zero,sq,sq,D.leibniz,D.leibniz a,D.leibniz x,
      D.leibniz (D x),h] at l
    simp only [smul_eq_mul] at l
    rw [Function.iterate_zero_apply,Nat.cast_zero]
    apply mul_left_cancel₀ y
    linear_combination l
  | succ n ih =>
    have v := congrArg D ih
    have d : D (n:K)=0 := D.map_natCast _
    have m : D (2*(n:K)+1)=0 := by
      rw [map_add,D.leibniz,numeral _ 2,d,D.map_one_eq_zero]
      simp
    have c : D (2*a-(n:K)^2*D (D b))=0 := by
      rw [map_sub,D.leibniz,D.leibniz ((n:K)^2),h,numeral _ 2,f,sq,D.leibniz,d]
      simp
    rw [map_add,D.leibniz _ (D (D (D^[n] x))),D.leibniz _ (D (D^[n] x)),
      D.leibniz _ (D^[n] x),D.leibniz (2:K) b,D.leibniz _ (D b),c,m,numeral _ 2] at v
    simp only [smul_eq_mul] at v
    rw [Nat.cast_succ,Function.iterate_succ_apply']
    linear_combination v

lemma terminal_order (t : Depth D 0 x n w) : D^[n] x=w ∧ D w=0 := by
  have e := t.formula
  rw [show shift D 0 = D.toLinearMap by rw [shift,zero_smul,sub_zero],
    Module.End.pow_apply] at e
  exact ⟨e,by rw [t.base,zero_smul]⟩

lemma curvature (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (t : Depth D 0 x n w) : (n:K)^2*D (D b)=2*a := by
  have q := ladder e h k y f n
  obtain ⟨r,s⟩ := terminal_order t
  rw [r,s,D.map_zero,mul_zero,mul_zero,add_zero] at q
  exact (sub_eq_zero.mp ((mul_eq_zero.mp q.symm).resolve_right t.nonzero)).symm

#print axioms ladder
#print axioms terminal_order
#print axioms curvature
end
end SigmaOrbitPure

/-! Evaluate both the transition and its differentiated equations at the vertex of the cofactor. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable {t c : K}

lemma stop_at (h : D^[n] x=0) (k : ℕ) : D^[n] (D^[k] x)=0 := by
  rw [←Function.iterate_add_apply]
  exact after h (Nat.le_add_right _ _)

lemma take_one (h : D^[n] x=0) : D^[n] (D x)=0 := stop_at h 1

variable [CharZero K]

lemma eval_const (t : K) (c : D z=0) (h : D^[n] x=0) :
    value D t (z*x)=z*value D t x := by rw [eval_mul _ (first c) h,eval_fixed _ c]

lemma eval_edge (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0)
    (f : D (D (D b))=0) (s : D^[n] x=0) (t : K) :
    value D t b*(value D t (D x))^2=a*(value D t x)^2+z := by
  have g := congrArg (value D t) e
  rw [eval_mul _ (show D^[3] b=0 from f) (kill_sq (take_one s)),
    eval_sq _ (take_one s),eval_add _ (kill_mul (first h) (kill_sq s)) (first k),
    eval_fixed _ k,eval_const _ h (kill_sq s),eval_sq _ s] at g
  exact g

lemma eval_ladder (e : b*(D x)^2=a*x^2+z) (h : D a=0) (k : D z=0) (y : D x ≠ 0)
    (f : D (D (D b))=0) (v : value D t (D b)=0) (s : D^[n] x=0) (i : ℕ) :
    2*value D t b*value D t (D^[i+2] x)=
      (2*a-(i:K)^2*D (D b))*value D t (D^[i] x) := by
  have u := stop_at s i
  have j := take_one u
  have jj := take_one j
  have a₁ := first (numeral D 2)
  have w : D (2*(i:K)+1)=0 := by
    rw [map_add,D.leibniz,D.map_natCast,numeral _ 2,D.map_one_eq_zero]
    simp
  have c : D (2*a-(i:K)^2*D (D b))=0 := by
    rw [map_sub,D.leibniz,D.leibniz ((i:K)^2),h,numeral _ 2,f,sq,D.leibniz,D.map_natCast]
    simp
  have b₃ : D^[3] b=0 := f
  have b₂ : D^[2] (D b)=0 := f
  have l := congrArg (value D t) (ladder e h k y f i)
  rw [eval_add _ (kill_mul (kill_mul a₁ b₃) jj) (kill_mul (kill_mul (first w) b₂) j),
    eval_mul _ (kill_mul a₁ b₃) jj,eval_mul _ (kill_mul (first w) b₂) j,
    eval_const _ (numeral D 2) b₃,eval_const _ w b₂,v,mul_zero,zero_mul,add_zero,
    eval_const _ c u] at l
  rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
  exact l

#print axioms stop_at
#print axioms take_one
#print axioms eval_const
#print axioms eval_edge
#print axioms eval_ladder
end
end SigmaOrbitPure

/-! At the vertex the evaluated derivatives split into two parity classes. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero K] {t c : K}

lemma active {d i : ℕ} (f : (d:K)^2*c=2*a) (u : a≠0) (j : i < d) :
    2*a-(i:K)^2*c≠0 := by
  have n : c≠0 := fun t => mul_ne_zero (two_ne_zero) u (f.symm.trans (by rw [t,mul_zero]))
  intro e
  have z := mul_right_cancel₀ n (f.trans (sub_eq_zero.mp e))
  have k : d^2=i^2 := by exact_mod_cast z
  exact (Nat.pow_lt_pow_left j (by decide : 2≠0)).ne k.symm

lemma parity {d : ℕ} {g : ℕ → K} (c₁ : (d:K)^2*c=2*a) (u : a≠0)
    (p : ∀ i : ℕ,2*b*g (i+2)=(2*a-(i:K)^2*c)*g i) (v : g (d+1)=0) :
    g 0=0 ∨ g 1=0 := by
  by_contra! t
  have m (j : ℕ) (hj : j ≤ d) : g j≠0 ∧ g (j+1)≠0 := by
    induction j with
    | zero => exact t
    | succ j f =>
      obtain ⟨z,h⟩ := f (by omega)
      exact ⟨h,fun e => mul_ne_zero (active c₁ u (show j < d by omega)) z
        ((p j).symm.trans (by rw [e,mul_zero]))⟩
  exact (m d le_rfl).2 v

#print axioms active
#print axioms parity
end
end SigmaOrbitPure

/-! A simple zero cannot be a multiple square when the square root also vanishes along the other factor. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {c : K} {P : K → Prop}

omit [CharZero F] in
lemma even_once (t : Place D P) (hx : x∈pool D) (hb : b∈pool D)
    (f : Vanishes D P (b*x^2) 1) : ¬P x := by
  intro u
  apply f.2
  rw [Function.iterate_one,D.leibniz,sq,D.leibniz]
  simp only [smul_eq_mul]
  exact t.add (t.mul hb (t.add (t.right (closed hx) u) (t.right (closed hx) u)))
    (t.right (closed hb) (t.mul hx u))

lemma simple_factor (t : Place D P) (hx : x∈pool D) (hb : b∈pool D)
    (f : Vanishes D P (b*x^2) 1) : P b := by
  have c := f.1 0 zero_lt_one
  rw [Function.iterate_zero_apply,sq] at c
  have s := even_once t hx hb f
  exact (t.prime hb (product_mem hx hx) c).resolve_right
    (fun v => (t.prime hx hx v).elim s s)

lemma vertex (t : Place D P) (i : x∈pool D) (j : r∈pool D) (h : b∈pool D)
    (e : D a=p • a) (u : a≠0) (f : Vanishes D P z 1)
    (k : b*r^2=a*x^2+z) (g : x=0 ∨ r=0)
    (v : D c=p • c) (nc : c≠0) (l : w∈pool D) (s : b*w=c*r) : False := by
  rcases g with g|g
  · rw [g,zero_pow (by decide : 2≠0),mul_zero,zero_add] at k
    rw [←k] at f
    have a' := t.right l (simple_factor t j h f)
    rw [s] at a'
    exact (t.prime (eigen_mem v) j a').elim (t.unit v nc) (even_once t j h f)
  · have z' : (-a)*x^2=z := by rw [g] at k; linear_combination k
    rw [←z'] at f
    have m := simple_factor t i (Submodule.neg_mem _ (eigen_mem e)) f
    exact t.unit (show D (-a)=p • (-a) by rw [map_neg,e,smul_neg]) (neg_ne_zero.mpr u) m

#print axioms even_once
#print axioms simple_factor
#print axioms vertex
end
end SigmaOrbitPure

/-! The constant term 3A − 4 has a simple zero in every grading moving A by nonzero weight. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

lemma level (e : D a=p • a) (u : a≠0) (i : p≠0) :
    ∃ P : K → Prop,Place D P ∧ Vanishes D P (3*a-4) 1 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have t : D (3*a)=p • (3*a) := by
    rw [D.leibniz,numeral _ 3,e,smul_zero,add_zero,smul_eq_mul,Algebra.smul_def,
      Algebra.smul_def]
    ring
  have b : 3*a≠0 := mul_ne_zero (by norm_num) u
  have z : D (-4)=0 := by rw [map_neg,numeral _ 4,neg_zero]
  have s := Submodule.add_mem (pool D) (eigen_mem t) (fixed z)
  obtain ⟨P,k,f⟩ := place s (fun y v => translated t b i z (by norm_num) v)
  refine ⟨P,k,?_,?_⟩
  · intro j l
    have : j=0 := by omega
    subst j
    rw [Function.iterate_zero_apply,sub_eq_add_neg]
    exact f
  rw [Function.iterate_one,map_sub,t,numeral _ 4,sub_zero]
  intro j
  exact k.unit t b (by simpa only [inv_smul_smul₀ i] using k.smul p⁻¹ j)

omit [CharZero F] in
lemma eigen_sub (e : D a=p • a) (k : D c=p • c) :
    D (2*a-c)=p • (2*a-c) := by
  rw [map_sub,D.leibniz,numeral _ 2,e,k,smul_zero,add_zero,smul_eq_mul,
    Algebra.smul_def,Algebra.smul_def,Algebra.smul_def]
  ring

#print axioms level
#print axioms eigen_sub
end
end SigmaOrbitPure

/-! A cofactor axis of weight p cannot act on a coordinate of nilpotent degree at least two. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
variable {E : Derivation F K K} {c : K}

theorem at_vertex {d : ℕ} (e : b*(D x)^2=a*x^2+(3*a-4)) (h : D a=0) (y : D x≠0)
    (u : a≠0) (f : D (D (D b))=0) (s : D^[d+1] x=0) (w : (d:K)^2*D (D b)=2*a)
    (r₂ : 1 < d) (g : E a=p • a) (l : E (D (D b))=p • D (D b)) (np : p≠0)
    (i : x∈pool E) (j : b∈pool E) (m : ∀ z∈pool E,D z∈pool E)
    {v : K} (t : value D v (D b)=0) (z : v∈pool E) : False := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have k : D (3*a-4)=0 := by
    rw [map_sub,D.leibniz,numeral _ 3,numeral _ 4,h]
    simp
  let G (q : ℕ) := value D v (D^[q] x)
  have r (q : ℕ) : G q∈pool E := eval_pool m (iter_pool m i _) z (stop_at s _)
  have j' : value D v b∈pool E := eval_pool m j z (show D^[3] b=0 from f)
  have b' : G (d+1)=0 := by
    rw [show G (d+1)=value D v (D^[d+1] x) from rfl,s,eval_fixed v D.map_zero]
  have t' : G 0=0 ∨ G 1=0 := parity w u (eval_ladder e h k y f t s) b'
  have nn : 2*a-D (D b)≠0 := by simpa using active w u r₂
  obtain ⟨P,L,f'⟩ := level g u np
  have z' : 2*G 3∈pool E := product_mem (fixed (numeral E 2)) (r 3)
  have q₁ : value D v b*(2*G 3)=(2*a-D (D b))*G 1 := by
    have p₁ := eval_ladder e h k y f t s 1
    rw [Nat.cast_one,one_pow,one_mul] at p₁
    rw [←mul_assoc,mul_comm (value D v b)]
    exact p₁
  exact vertex L (r 0) (r 1) j' g u f' (eval_edge e h k f s v) t' (eigen_sub g l) nn z' q₁

#print axioms at_vertex
end
end SigmaOrbitPure

/-! The Hamiltonian of the differentiated cofactor acts by a nonzero weight on A. Its spectral algebra contains the Taylor coefficients needed at the vertex. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable {E : Derivation F K K}

omit [CharZero F] in
lemma axis (h : L.act y a=p • a) :
    ∀ z∈pool (L.act y),L.act a z∈pool (L.act y) := stable_operator (commute h)

lemma weight {d : ℕ} (w : (d:K)^2*L.act a (L.act a b)=2*a) (v : 0 < d) :
    ∃ p : F,p≠0 ∧ L.act (L.act a b) a=p • a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have i : (d:F)≠0 := by exact_mod_cast v.ne'
  refine ⟨-2/(d:F)^2,div_ne_zero (neg_ne_zero.mpr two_ne_zero) (pow_ne_zero _ i),?_⟩
  have t : (d:K)≠0 := by exact_mod_cast v.ne'
  rw [L.skew,Algebra.smul_def,map_div₀,map_neg,map_ofNat,map_pow,map_natCast]
  field_simp
  linear_combination -w

omit [CharZero F] in
lemma axis_flow (e : E a=p • a) (u : D b=y) (v : D y=-E a) :
    E (D (D b))=p • D (D b) := by
  rw [u,v,map_neg,e,E.map_smul,smul_neg,e]

lemma choose_vertex (f : D (D (D b))=0) (w : D (D b)≠0)
    (l : E (D (D b))=p • D (D b)) (z : D b∈pool E) :
    ∃ v∈pool E,value D v (D b)=0 := by
  refine ⟨-(D (D b))⁻¹ * D b,product_mem
    (Submodule.neg_mem _ (eigen_mem (inv_eigen l))) z,?_⟩
  rw [eval_linear _ f]
  field_simp
  ring

#print axioms axis
#print axioms weight
#print axioms axis_flow
#print axioms choose_vertex
end
end SigmaOrbitPure

/-! In the remaining nilpotent case the large coordinate is affine and the cofactor is quadratic along the Hamiltonian flow. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem affine (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (r₁ : L.act a x ≠ 0) :
    L.act a (L.act a x)=0 ∧ L.act a (L.act a b)=2*a := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have z := nilpotent d m k u e n a₁
  have x₀ : x≠0 := fun s => r₁ (by rw [s,Derivation.map_zero])
  obtain ⟨t,w,i⟩ := depth z x₀
  cases t with
  | zero => exact (r₁ (by rw [i.start,i.base,zero_smul])).elim
  | succ j =>
    have g : L.act a (3*a-4)=0 := by
      rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
      simp
    have h := second_order e (L.self _) g a₁ (contains (d.low _ m) k)
      (by simpa using n 0) i
    have c := curvature e (L.self _) g r₁ h i
    by_cases s : j=0
    · subst j
      exact ⟨by rw [i.zero_step.start,i.base,zero_smul],by simpa using c⟩
    obtain ⟨p,r,f⟩ := weight c (Nat.succ_pos _)
    have l := axis_flow f (D:=L.act a) (b:=b) rfl (L.skew _ _)
    have y := d.low _ m _ k
    have a₀ : L.act a (L.act a b)≠0 :=
      fun t => mul_ne_zero two_ne_zero a₁ (c.symm.trans (by rw [t,mul_zero]))
    obtain ⟨v,b₀,v₀⟩ := choose_vertex h a₀ l (contains (d.low _ y) y)
    obtain ⟨tx,tw⟩ := terminal_order i
    have t₀ : (L.act a)^[j+1+1] x=0 := by
      rw [Function.iterate_succ_apply',tx,tw]
    exact (at_vertex e (L.self _) r₁ a₁ h t₀ c (by omega) f l r
      (contains (d.high _ y) u) (contains (d.low _ y) k) (axis f) v₀ b₀).elim

#print axioms affine
end
end SigmaOrbitPure

/-! An explicit inverse for the square factor in the affine case. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}

omit [CharZero F] in
lemma explicit (e : b*r^2=a*x^2+(3*a-4)) (l : r*h=2*a*x)
    (g : D a=-(2*a)) :
    r*(h*D x-D b*r-2*b*D r-2*b*r)=8 := by
  have m := congrArg D e
  rw [sq,sq,map_add,map_sub,D.leibniz,D.leibniz a,D.leibniz x,D.leibniz r r,
    D.leibniz (3:K) a,numeral _ 3,numeral _ 4,g] at m
  simp only [smul_eq_mul] at m
  linear_combination (D x)*l-2*e-m

variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem inverse (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (n : ∀ s : F,b≠s • a)
    (a₁ : a≠0) (r₁ : L.act a x ≠ 0) :
    ∃ h∈W,∃ y∈W,∃ z∈W,∃ v∈W,
      L.act a x*(h*y-z*L.act a x-2*b*v-2*b*L.act a x)=8 := by
  obtain ⟨s,t⟩ := affine d m k u e n a₁ r₁
  have g : L.act a (3*a-4)=0 := by
    rw [map_sub,Derivation.leibniz,L.self,numeral _ 3,numeral _ 4]
    simp
  have h := d.low _ m _ k
  have q := ladder e (L.self _) g r₁
    (by rw [t,Derivation.leibniz,L.self,numeral _ 2]; simp) 0
  rw [Function.iterate_zero_apply,s] at q
  have z : L.act a x * L.act a b=2*a*x := by
    norm_num at q
    linear_combination q
  exact ⟨_,d.inc h,_,d.high _ h _ u,_,d.inc (d.low _ h _ k),
    _,d.high _ h _ (d.high _ m _ u),explicit e z (by rw [L.skew _ a,t])⟩

#print axioms explicit
#print axioms inverse
end
end SigmaOrbitPure

/-! The two possible outcomes give an inverse in the algebra generated by the larger space. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem units (d : Action L V W) (m : a∈V) (k : b∈V) (u : x∈W)
    (e : b*(L.act a x)^2=a*x^2+(3*a-4)) (a₁ : a≠0) (r₁ : L.act a x ≠ 0) :
    a⁻¹∈Algebra.adjoin F (W : Set K) ∨ (L.act a x)⁻¹∈Algebra.adjoin F (W : Set K) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let R := Algebra.adjoin F (W : Set K)
  have into (z : K) (l : z∈W) : z∈R := Algebra.subset_adjoin l
  have two : (2:K)∈R := by simpa only [one_add_one_eq_two] using R.add_mem R.one_mem R.one_mem
  have ri := into _ (d.high _ m _ u)
  by_cases i : ∃ p : F,b=p • a
  · obtain ⟨p,v⟩ := i
    left
    rw [v,Algebra.smul_def] at e
    have f : a⁻¹=algebraMap F K (4⁻¹)*(x^2+3-algebraMap F K p*L.act a x^2) := by
      rw [map_inv₀,map_ofNat]
      apply mul_left_cancel₀ a₁
      rw [mul_inv_cancel₀ a₁]
      linear_combination e/4
    rw [f]
    exact R.mul_mem (R.algebraMap_mem _) (R.sub_mem (R.add_mem (R.pow_mem (into _ u) _)
      (by convert R.add_mem two R.one_mem using 1; norm_num)) (R.mul_mem (R.algebraMap_mem _) (R.pow_mem ri _)))
  right
  obtain ⟨h,l,y,i,z,t,v,g,f⟩ := inverse d m k u e (not_exists.mp i) a₁ r₁
  have c : (L.act a x)⁻¹=algebraMap F K (8⁻¹)*
      (h*y-z*L.act a x-2*b*v-2*b*L.act a x) := by
    rw [map_inv₀,map_ofNat]
    apply mul_left_cancel₀ r₁
    rw [mul_inv_cancel₀ r₁,mul_left_comm,f,inv_mul_cancel₀ (by norm_num)]
  rw [c]
  have b' := R.mul_mem two (into _ (d.inc k))
  exact R.mul_mem (R.algebraMap_mem _) (R.sub_mem (R.sub_mem (R.sub_mem
    (R.mul_mem (into _ l) (into _ i)) (R.mul_mem (into _ t) ri))
    (R.mul_mem b' (into _ g))) (R.mul_mem b' ri))

#print axioms units
end
end SigmaOrbitPure

/-! A square transition with the two cofactors in the smaller space and the two bases in the larger one. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
variable [CharZero F]
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K}
variable [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]
variable {u : K}

theorem row (d : Action L V W) (one : (1:K)∈V) (m : a∈V) (k : b∈V) (u₁ : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : L.act a u=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have t : L.act (a+1) (2*u+1)=2*r := by
    rw [map_add,Derivation.map_one_eq_zero,add_zero,Derivation.leibniz,numeral _ 2,
      smul_zero,add_zero,smul_eq_mul,L.skew (a+1),map_add,Derivation.map_one_eq_zero,add_zero,
      L.skew u a,neg_neg,l]
  have c : b*(L.act (a+1) (2*u+1))^2=(a+1)*(2*u+1)^2+(3*(a+1)-4) := by
    rw [t]
    linear_combination 4*e
  have nx : 2*r ≠ 0 := mul_ne_zero two_ne_zero r₁
  have x' : 2*u+1∈W := W.add_mem (by rw [two_mul]; exact W.add_mem u₁ u₁) (d.inc one)
  rcases units d (V.add_mem m one) k x' c a₁ (by rw [t]; exact nx) with h|h
  · exact Or.inl h
  right
  rw [t] at h
  let R := Algebra.adjoin F (W : Set K)
  have y : 2∈R := by simpa only [one_add_one_eq_two] using R.add_mem R.one_mem R.one_mem
  have w : (2*r)⁻¹*2=r⁻¹ := by rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ two_ne_zero,mul_one]
  rw [←w]
  exact R.mul_mem h y

#print axioms row
end
end SigmaOrbitPure

/-! Pass the two bracket conditions from generators to both linear spans. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlanePure
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K} {S T : Set K} {u : K}

lemma mixed (L : SigmaWeightPure.Bracket F K)
    (h : ∀ x∈S,∀ y∈T,L.act x y∈Submodule.span F T) :
    ∀ x∈Submodule.span F S,∀ y∈Submodule.span F T,L.act x y∈Submodule.span F T := by
  intro x hx
  apply span_right
  intro y hy
  induction hx using Submodule.span_induction with
  | mem x t => exact h _ t _ hy
  | zero => rw [L.skew,map_zero,neg_zero]; exact Submodule.zero_mem _
  | add x z _ _ i j =>
    rw [L.skew,map_add,neg_add,L.skew y x,L.skew y z,neg_neg,neg_neg]
    exact Submodule.add_mem _ i j
  | smul a x _ i =>
    rw [L.skew,Derivation.map_smul,L.skew y x,smul_neg,neg_neg]
    exact Submodule.smul_mem _ _ i

variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]

lemma transfer (M : SigmaWeightPure.Bracket H E)
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (d : Action L V W) :
    Action M (Submodule.span H (algebraMap K E '' (V : Set K)))
      (Submodule.span H (algebraMap K E '' (W : Set K))) := by
  constructor
  · apply span_stable
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [j]
    exact Submodule.subset_span ⟨_,d.low _ hx _ hy,rfl⟩
  · exact Submodule.span_mono (Set.image_mono (show (V : Set K) ⊆ W from d.inc))
  apply mixed
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [j]
  exact Submodule.subset_span ⟨_,d.high _ hx _ hy,rfl⟩

#print axioms mixed
#print axioms transfer
end
end SigmaOrbitPure

/-! Descend the inverse back from an algebraic extension of the constants. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlanePure
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K} {S T : Set K} {u : K}
variable {E H : Type} [Field E] [Field H] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
variable [Algebra F H] [Algebra H E] [IsScalarTower F H E]

theorem transport [Algebra.IsAlgebraic F H] [IsAlgClosed H] [CharZero H]
    [FiniteDimensional F V] [FiniteDimensional F W] (M : SigmaWeightPure.Bracket H E)
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (d : Action L V W) (one : (1:K)∈V) (m : a∈V) (k : b∈V) (v : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : L.act a u=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  let I := algebraMap K E
  let P := Submodule.span H (I '' (V : Set K))
  let Q := Submodule.span H (I '' (W : Set K))
  have : FiniteDimensional H P := finite_span
  have : FiniteDimensional H Q := finite_span
  have into (x : K) (h : x∈V) : I x∈P := Submodule.subset_span ⟨x,h,rfl⟩
  have h : I u∈Q := Submodule.subset_span ⟨u,v,rfl⟩
  have i : I b*I r^2+1=(I a+1)*(I u^2+I u+1) := by
    simpa only [map_mul,map_add,map_pow,map_one] using congrArg I e
  have z : M.act (I a) (I u)=I r := (j a u).trans (congrArg I l)
  have t : 1∈P := by simpa using into _ one
  have c : I a+1≠0 := by simpa using (map_ne_zero_iff I I.injective).mpr a₁
  rcases row (transfer M j d) t (into _ m) (into _ k) h i c
      ((map_ne_zero_iff I I.injective).mpr r₁) z with g|g
  · apply Or.inl
    apply SigmaJacobianPlanePure.descend (E:=E) (H:=H) (show a+1∈(W : Set K) from d.inc (V.add_mem m one)) a₁
    rw [map_add,map_one]
    exact g
  apply Or.inr
  have w : r∈W := l ▸ d.high a m u v
  exact SigmaJacobianPlanePure.descend (show r∈(W : Set K) from w) r₁ g

#print axioms transport
end
end SigmaOrbitPure

/-! Jacobian brackets on two nested spaces in characteristic zero. Only the cofactors must lie in the smaller space. -/

namespace SigmaOrbitPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {x y z v w h g a b r : K} {p q s : F} {i j n m : ℕ}
variable {V W : Submodule F K} {o : F →+ ℚ}
open SigmaJacobianPlanePure
open SigmaWeightPure (stable)
variable {L : SigmaWeightPure.Bracket F K} {S T : Set K} {u : K}

theorem transition [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} {c : K}
    (h : Function.Commute P Q) (d : Action (plane c h) V W)
    (one : (1:K)∈V) (m : a∈V) (k : b∈V) (v : u∈W)
    (e : b*r^2+1=(a+1)*(u^2+u+1)) (a₁ : a+1≠0) (r₁ : r≠0)
    (l : c*(P a*Q u-Q a*P u)=r) :
    (a+1)⁻¹∈Algebra.adjoin F (W : Set K) ∨ r⁻¹∈Algebra.adjoin F (W : Set K) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  have : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨M,i⟩ := lift_plane E H c h
  exact transport M i d one m k v e a₁ r₁ ((plane_act ..).trans l)

#print axioms transition
end
end SigmaOrbitPure

/-! Degrees in a nilpotent flow with two square factors. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable [CharZero F]

omit [CharZero F] in
lemma positive_degree (h : Depth D 0 x n z) (nz : D x≠0) : 0<n := by
  by_contra! h0
  obtain rfl : n=0 := by omega
  exact nz (by rw [h.start,h.base,zero_smul])

lemma degree (l : Depth D 0 b i w) (p : Depth D 0 r m f) (s : Depth D 0 y n g)
    (nb : D b≠0) (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0) :
    i+(m+m)=m+n+1 := by
  have v := positive_degree l nb
  have l' := l.mul (p.mul p)
  rw [zero_add,zero_add,←sq] at l'
  have t : Depth D 0 A 0 A :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],u⟩
  have k := t.mul (p.mul s)
  rw [zero_add,zero_add,zero_add] at k
  obtain ⟨j,d⟩ := Nat.exists_eq_succ_of_ne_zero (show i+(m+m)≠0 by omega)
  rw [d] at l'
  have r' := l'.zero_step
  rw [e] at r'
  have := r'.same k
  omega

lemma lengths (l : Depth D 0 b i w) (k : Depth D 0 x j z)
    (p : Depth D 0 r m f) (s : Depth D 0 y n g)
    (nb : D b≠0) (nx : D x≠0)
    (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (e' : D (x*y^2)=B*(y*r)) (h' : D B=0) (u' : B≠0) :
    m=n ∧ D (D b)=0 ∧ D (D x)=0 := by
  have := degree l p s nb e h u
  have := degree k s p nx e' h' u'
  have := positive_degree l nb
  have := positive_degree k nx
  obtain rfl : i=1 := by omega
  obtain rfl : j=1 := by omega
  refine ⟨by omega,?_,?_⟩
  · rw [l.zero_step.start,l.base,zero_smul]
  · rw [k.zero_step.start,k.base,zero_smul]

#print axioms positive_degree
#print axioms degree
#print axioms lengths
end
end SigmaForkFlowPure

/-! The leading derivative in a linear cofactor chart. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable [CharZero K]

omit [CharZero K] in
lemma differential (e : D (b*r^2)=A*(r*y)) (nr : r≠0) :
    D b*r+2*b*D r=A*y := by
  rw [sq,D.leibniz,D.leibniz] at e
  simp only [smul_eq_mul] at e
  apply mul_left_cancel₀ nr
  linear_combination e

lemma raised (e : D (b*r^2)=A*(r*y)) (nr : r≠0) (h : D A=0)
    (l : D (D b)=0) (n : ℕ) :
    (2*(n:K)+1)*D b*D^[n] r+2*b*D (D^[n] r)=A*D^[n] y := by
  induction n with
  | zero => simpa using differential e nr
  | succ n ih =>
    have g := congrArg D ih
    have k : D (2*(n:K)+1)=0 := by
      rw [map_add,D.leibniz,numeral _ 2,D.map_natCast,D.map_one_eq_zero]
      simp
    rw [map_add,D.leibniz _ (D^[n] r),D.leibniz _ (D (D^[n] r)),
        D.leibniz _ (D b),k,l,D.leibniz _ b,numeral _ 2,D.leibniz A,h] at g
    simp only [smul_eq_mul] at g
    rw [Nat.cast_succ,Function.iterate_succ_apply',Function.iterate_succ_apply']
    linear_combination g

lemma at_top (e : D (b*r^2)=A*(r*y)) (h : D A=0)
    (l : D (D b)=0) (p : Depth D 0 r n f) (s : Depth D 0 y n g) :
    (2*(n:K)+1)*D b*f=A*g := by
  have t := raised e p.input_ne h l n
  obtain ⟨v,w⟩ := terminal_order p
  rw [v,w,(terminal_order s).1,mul_zero,add_zero] at t
  exact t

#print axioms differential
#print axioms raised
#print axioms at_top
end
end SigmaForkFlowPure

/-! Apply the finite Taylor substitution to one square and a constant difference. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

variable [CharZero K]

lemma eval_pair {j' : ℕ} (e : A*(x*y^2)-B*(b*r^2)=c) (h : D A=0) (j : D B=0)
    (k : D c=0) (px : D^[m] x=0) (py : D^[n] y=0) (pb : D^[i] b=0)
    (pr : D^[j'] r=0) (s : K) (v : value D s b=0) :
    A*(value D s x*(value D s y)^2)=c := by
  have u := congrArg (value D s) e
  have l := kill_mul px (kill_sq py)
  have m' := kill_mul pb (kill_sq pr)
  rw [eval_sub _ (kill_mul (first h) l) (kill_mul (first j) m'),eval_fixed _ k,
    eval_const _ h l,eval_const _ j m',eval_mul _ px (kill_sq py),
    eval_mul _ pb (kill_sq pr),eval_sq _ py,v,zero_mul,mul_zero,sub_zero] at u
  exact u

omit [CharZero K] in
lemma closed_eval {R : Subring K} (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (h : ∀ i : ℕ, D^[i] x∈R) (k : D^[n] x=0) (hs : t∈R) :
    value D t x∈R := by
  rw [eval_at _ k]
  apply R.sum_mem
  intro j _
  rw [term,div_eq_mul_inv]
  exact R.mul_mem (R.mul_mem (R.pow_mem hs _) (h _)) (iR _ (Nat.factorial_pos _))

#print axioms eval_pair
#print axioms closed_eval
end
end SigmaForkFlowPure

/-! The product of the two slopes differs from the naive product by an odd square. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

lemma slopes [CharZero F] [CharZero K] (h : D A=0) (j : D B=0)
    (u : A≠0) (v : B≠0) (nb : D b≠0) (nx : D x≠0) (nr : D r≠0)
    (e : D (b*r^2)=A*(r*y)) (e' : D (x*y^2)=B*(y*r))
    (l : b∈part D 0) (k : x∈part D 0) (p : r∈part D 0) (s : y∈part D 0)
    (ny : y≠0) :
    D (D b)=0 ∧ D (D x)=0 ∧
    ∃ d : ℕ,0<d ∧ (2*(d:K)+1)^2*D b*D x=A*B := by
  obtain ⟨i,w,l'⟩ := depth l (by intro h;rw [h,D.map_zero] at nb;contradiction)
  obtain ⟨j',z,k'⟩ := depth k (by intro h;rw [h,D.map_zero] at nx;contradiction)
  obtain ⟨m,f,p'⟩ := depth p (by intro h;rw [h,D.map_zero] at nr;contradiction)
  obtain ⟨n,g,s'⟩ := depth s ny
  obtain ⟨rfl,b',x'⟩ := lengths l' k' p' s' nb nx e h u e' j v
  refine ⟨b',x',m,positive_degree p' nr,?_⟩
  have d := at_top e h b' p' s'
  have t := at_top e' j x' s' p'
  apply mul_right_cancel₀ p'.nonzero
  linear_combination (2*(m:K)+1)*D x*d+A*t

#print axioms slopes
end
end SigmaForkFlowPure

/-! A discrepancy with a single prime factor prevents the two slope identities at the vertex. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

def Single (R : Subring K) (c : K) :=
  c≠0 ∧ ∀ x y : K,x∈R → y∈R → x*y^2=c → y⁻¹∈R ∧ x⁻¹∉R

variable {R : Subring K}

lemma slope_inverse (h : A⁻¹∈R) (j : B⁻¹∈R)
    (w' : w∈R) (e : z*t*w=A*B) (hn : A≠0) (jn : B≠0) (z' : z∈R) :
    t⁻¹∈R := by
  have nt : t≠0 := by
    intro p
    rw [p,mul_zero,zero_mul] at e
    exact mul_ne_zero hn jn e.symm
  have f : t⁻¹=z*w*(A⁻¹*B⁻¹) := by field_simp;linear_combination -e
  rw [f]
  exact R.mul_mem (R.mul_mem z' w') (R.mul_mem h j)

lemma blocked [CharZero K] (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (s : Single R c) (p : x∈R) (l : y∈R) (k : g∈R)
    (v : w≠0) (hr : t≠0) (e : x*y^2=c)
    (step : t*r=A*y) (alt : w*y+2*x*g=B*r)
    (d : 0<n) (slope : (2*(n:K)+1)^2*t*w=A*B) (inv : w⁻¹∈R) :
    False := by
  have ⟨iy,ix⟩ := s.2 x y p l e
  have ny : y≠0 := by intro i;rw [i] at e;simp [Ne.symm s.1] at e
  have nx : x≠0 := by intro i;rw [i,zero_mul] at e;exact s.1 e.symm
  have eq : x*(2*g)=((4*n*(n+1):ℕ):K)*w*y := by
    push_cast
    apply mul_left_cancel₀ hr
    linear_combination t*alt+B*step-y*slope
  have np : ((4*n*(n+1):ℕ):K)≠0 := by exact_mod_cast (by positivity : (4*n*(n+1):ℕ)≠0)
  have id : x⁻¹=(2*g)*(((4*n*(n+1):ℕ):K)⁻¹*w⁻¹*y⁻¹) := by
    field_simp
    linear_combination -eq
  apply ix
  rw [id]
  exact R.mul_mem (R.mul_mem (by simp) k)
    (R.mul_mem (R.mul_mem (iR _ (by positivity)) inv) iy)

#print axioms slope_inverse
#print axioms blocked
end
end SigmaForkFlowPure

/-! Substitute at the zero of one cofactor in the two differentiated equations. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

variable [CharZero K]

lemma eval_deriv (nr : r≠0) (e : D (b*r^2)=A*(r*y)) (h : D A=0)
    (hr : D^[m] r=0) (hy : D^[n] y=0) (d : D (D b)=0) (s : K) :
    D b*value D s r+2*value D s b*value D s (D r)=A*value D s y := by
  have f := congrArg (value D s) (differential e nr)
  have w : D^[2] b=0 := d
  have z := numeral D 2
  rw [eval_add _ (kill_mul (first d) hr) (kill_mul (kill_mul (first z) w) (take_one hr)),
    eval_const _ d hr,eval_mul _ (kill_mul (first z) w) (take_one hr),
    eval_const _ z w,eval_const _ h hy] at f
  exact f

lemma eval_diff (e : x*y^2-t*(b*r^2)=c) (h : D t=0) (j : D c=0)
    (px : D (D x)=0) (py : D^[n] y=0) (pb : D (D b)=0)
    (pr : D^[m] r=0) (s : K) (v : value D s b=0) :
    value D s x*(value D s y)^2=c := by
  have a := eval_pair (A:=1) (by rw [one_mul];exact e) D.map_one_eq_zero h j
      (show D^[2] x=0 from px) py (show D^[2] b=0 from pb) pr s v
  rwa [one_mul] at a

#print axioms eval_deriv
#print axioms eval_diff
end
end SigmaForkFlowPure

/-! A nilpotent flow cannot have two square outputs separated by a simple zero. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

theorem nilpotent [CharZero F] [CharZero K]
    (R : Subring K) (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (h : D A=0) (j : D B=0) (u : A≠0) (v : B≠0) (na : A⁻¹∈R) (nb : B⁻¹∈R)
    (dr : D r≠0) (db : D b≠0) (dx : D x≠0) (ny : y≠0)
    (e : D (b*r^2)=A*(r*y)) (e' : D (x*y^2)=B*(y*r))
    (l : b∈part D 0) (k : x∈part D 0) (p : r∈part D 0) (s : y∈part D 0)
    (diff : x*y^2-t*(b*r^2)=c) (dt : D t=0) (dc : D c=0) (sc : Single R c)
    (bi : b∈R) (bd : D b∈R) (xd : D x∈R)
    (xi : ∀ i : ℕ,D^[i] x∈R) (yi : ∀ i : ℕ,D^[i] y∈R) : False := by
  obtain ⟨sb,sx,d,dp,hb⟩ := slopes h j u v db dx dr e e' l k p s ny
  have nr : r≠0 := fun i => dr (by rw [i,D.map_zero])
  obtain ⟨m,f,fm⟩ := depth p nr
  obtain ⟨n,g,gn⟩ := depth s ny
  have mr : D^[m+1] r=0 := by
    rw [Function.iterate_succ_apply',(terminal_order fm).1,(terminal_order fm).2]
  have myn : D^[n+1] y=0 := by
    rw [Function.iterate_succ_apply',(terminal_order gn).1,(terminal_order gn).2]
  have z : (2*(d:K)+1)^2∈R := R.pow_mem
    (R.add_mem (R.mul_mem (by simp) (by simp)) R.one_mem) _
  let T := -(b/D b)
  have ti : T∈R := R.neg_mem (by rw [div_eq_mul_inv]; exact R.mul_mem bi (slope_inverse na nb xd hb u v z))
  have tb : value D T b=0 := by rw [eval_linear _ sb];dsimp [T];field_simp;ring
  have l1 := eval_deriv nr e h mr myn sb T
  rw [tb,mul_zero,zero_mul,add_zero] at l1
  have l2 := eval_deriv ny e' j myn mr sx T
  have wx := slope_inverse na nb bd (t:=D x) (by rw [mul_right_comm];exact hb) u v z
  exact blocked iR sc (closed_eval iR xi (show D^[2] x=0 from sx) ti)
    (closed_eval iR yi myn ti) (closed_eval iR
      (fun i => by rw [←Function.iterate_succ_apply];exact yi _) (take_one myn) ti)
    dx db (eval_diff diff dt dc sx myn sb mr T tb) l1 l2 dp hb wx

#print axioms nilpotent
end
end SigmaForkFlowPure

/-! Shift the input to a cyclotomic root while leaving its square factor fixed. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}

lemma translate [CharZero K] (e : b*r^2+1=a*(q^2+q+1)) (z₀ : z^2+z+1=0)
    (l : D r=0) (k : D (D q)=0)
    (p : D^[m] a=0) (s : D^[n] b=0) (u : q+t*D q=z) :
    value D t b*r^2+1=0 := by
  have nq := second k
  have ne := first D.map_one_eq_zero
  have f := first l
  have w := kill_sq nq
  have h := congrArg (value D t) e
  rw [eval_add _ (kill_mul s (kill_sq f)) ne,eval_mul _ s (kill_sq f),
    eval_sq _ f,eval_fixed _ l,eval_fixed _ D.map_one_eq_zero,
    eval_mul _ p (kill_add (kill_add w nq) ne),eval_add _ (kill_add w nq) ne,
    eval_fixed _ D.map_one_eq_zero,eval_add _ w nq,eval_sq _ nq,
    eval_linear _ k,u,z₀,mul_zero] at h
  exact h

lemma quadratic {p : F} (e : D r=p • r) :
    r*D (D r)=(D r)^2 := by
  rw [e,Derivation.map_smul,e,Algebra.smul_def,Algebra.smul_def]
  ring

#print axioms translate
#print axioms quadratic
end
end SigmaForkFlowPure

/-! Choose a cyclotomic root over the constants for a normalized shift. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

lemma third_root (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] : ∃ z : F,z^2+z+1=0 := by
  obtain ⟨z,h⟩ := IsAlgClosed.exists_pow_nat_eq (-3:F) (show 0<(2:ℕ) by decide)
  exact ⟨(z-1)/2,by linear_combination h/4⟩

lemma shift_parameter [CharZero F] [IsAlgClosed F]
    (i : D q=0) (j : E q=1) (h : s≠0) :
    ∃ z t : K,z^2+z+1=0 ∧ D t=0 ∧ E (E (s • q))=0 ∧ s • q+t*E (s • q)=z := by
  obtain ⟨z,l⟩ := third_root F
  refine ⟨algebraMap F K z,algebraMap F K (z/s)-q,?_,?_,?_,?_⟩
  · simpa using congrArg (algebraMap F K) l
  · rw [map_sub,Derivation.map_algebraMap,i,sub_zero]
  · rw [Derivation.map_smul,j,Derivation.map_smul,E.map_one_eq_zero,smul_zero]
  · have n := (map_ne_zero_iff _ (algebraMap F K).injective).mpr h
    rw [Derivation.map_smul,j,Algebra.smul_def,Algebra.smul_def,map_div₀]
    field_simp
    ring

#print axioms third_root
#print axioms shift_parameter
end
end SigmaForkFlowPure

/-! An output whose weights are strictly on one side must be an eigenvector. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

variable [CharZero F] [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem one_side (d : Action L V W) (k : q∈V) (i : r∈V)
    (j : b∈W) (h : a∈W) (u : s≠0)
    (e : b*r^2+1=a*((s • q)^2+s • q+1))
    (nr : r≠0) (v : r∈lower (L.act q) o 0) :
    r*L.act q (L.act q r)=(L.act q r)^2 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have eq := d.low _ k
  obtain ⟨p,g,y,z,pair,neg,f⟩ := lowest eq i v nr
  have n : p≠0 := fun e => by rw [e,map_zero] at neg; exact lt_irrefl _ neg
  have er : normOp L q g r=0 := by
    have h₀ : L.act g r=0 := by
      apply f.vanish eq (d.low _ y _ i)
      simpa only [zero_add] using descend (commute pair) v
    rw [normOp,Derivation.smul_apply,h₀,smul_zero]
  obtain ⟨m,ma⟩ := norm_stop d k y pair neg z h
  obtain ⟨n',nb⟩ := norm_stop d k y pair neg z j
  obtain ⟨ρ,t,root,dt,ee,tr⟩ := shift_parameter (L.self q) (norm_one pair n z) u
  have tv := translate e root er ee ma nb tr
  have ri := contains eq i
  have ev := eval_pool (norm_pool pair) (contains (d.high _ k) j) (fixed dt) nb
  obtain ⟨w,t'⟩ := eigen ri (product_mem (Submodule.neg_mem _ ev) ri)
    (show r*(-value (normOp L q g) t b*r)=1 by linear_combination -tv)
  exact quadratic t'

#print axioms one_side
end
end SigmaForkFlowPure

/-! A derivative with nonnegative leading score has the same score as its primitive. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

lemma balance {u : K} (left : Head D o r p w) (right : Head D o (D r) s u)
    (j : 0≤o s) : o p=o s := by
  rcases lt_trichotomy (o p) (o s) with h|h|h
  · exact (lt_irrefl _ (right.lt (left.der_below h))).elim
  · exact h
  · have n : p≠0 := by
      intro e
      rw [e,map_zero] at h
      exact j.not_gt h
    exact (left.der n).score right

lemma flow_score [CharZero F] (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0≤o i₂+o i₃) : o i₁+o i₂=o i₃ := by
  have a := l.mul (p.mul p)
  have c := (constant o h u).mul (p.mul s)
  rw [zero_add,←e] at c
  rw [←sq] at a
  have j := balance a c (by rw [map_add];exact i)
  rw [map_add,map_add,map_add] at j
  linarith

lemma top [CharZero F] (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0<o i₂+o i₃) :
    i₁+(i₂+i₂)=i₂+i₃ ∧ D (b₁*(r₁*r₁))=A*(r₁*y₁) ∧ i₁+(i₂+i₂)≠0 := by
  have q := flow_score e h u l p s i.le
  have n : i₁+(i₂+i₂)≠0 := by
    intro t
    have j := congrArg o t
    rw [map_add,map_add,map_zero] at j
    linarith
  have a := (l.mul (p.mul p)).der n
  rw [←sq,e] at a
  have c := (constant o h u).mul (p.mul s)
  rw [zero_add] at c
  exact ⟨(a.same c).1,(a.same c).2,n⟩

#print axioms balance
#print axioms flow_score
#print axioms top
end
end SigmaForkFlowPure

/-! A positive total weight prevents a generalized eigenvector in the leading cofactor. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

variable [CharZero F]

lemma weight_depth (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (i : 0<o i₂+o i₃)
    (f : Depth D i₁ b₁ j w) (g : Depth D i₂ r₁ m a) (k : Depth D i₃ y₁ n z) :
    j+m=n := by
  obtain ⟨q,v,h'⟩ := top e h u l p s i
  have c := (f.mul (g.mul g)).der h'
  have t : Depth D 0 A 0 A :=
    ⟨by simp,by rw [apply_shift,h,zero_smul,sub_zero],u⟩
  have d := t.mul (g.mul k)
  rw [zero_add,zero_add] at d
  rw [q,v] at c
  have := c.same d
  omega

lemma pure (e : D (b*r^2)=A*(r*y)) (h : D A=0) (u : A≠0)
    (e' : D (x*y^2)=B*(y*r)) (h' : D B=0) (u' : B≠0)
    (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁)
    (f : Head D o x i₄ x₁) (i : 0<o i₂+o i₃) :
    D b₁=i₁ • b₁ := by
  obtain ⟨j,v,jv⟩ := depth l.member l.ne
  obtain ⟨m,a,ma⟩ := depth p.member p.ne
  obtain ⟨n,w,nw⟩ := depth s.member s.ne
  obtain ⟨k,z,kz⟩ := depth f.member f.ne
  have := weight_depth e h u l p s i jv ma nw
  have := weight_depth e' h' u' f s p (by linarith) kz nw ma
  obtain rfl : j=0 := by omega
  rw [jv.start,jv.base]

#print axioms weight_depth
#print axioms pure
end
end SigmaForkFlowPure

/-! Data retained after extending the constants. Each small square output has a weight on either side of zero. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

structure Outputs (D : Derivation F K K) (A B b r x y : K) : Prop where
  dA : D A=0
  dB : D B=0
  nA : A≠0
  nB : B≠0
  nb : b≠0
  nr : r≠0
  nx : x≠0
  ny : y≠0
  left : D (b*r^2)=A*(r*y)
  right : D (x*y^2)=B*(y*r)
  before : b*D (D b)≠(D b)^2
  nonneg : ∀ o : F →+ ℚ, r∉lower D o 0
  nonneg' : ∀ o : F →+ ℚ, y∉lower D o 0

variable (H : Outputs D A B b r x y)
include H

lemma sign (p : Head D o r i₂ r₁) (s : Head D o y i₃ y₁) :
    0≤o i₂ ∧ 0≤o i₃ := by
  exact ⟨le_of_not_gt fun l => H.nonneg _ (p.below l),
    le_of_not_gt fun l => H.nonneg' _ (s.below l)⟩

lemma sum_zero [CharZero F] (l : Head D o b i₁ b₁) (p : Head D o r i₂ r₁)
    (s : Head D o y i₃ y₁) (f : Head D o x i₄ x₁) :
    o i₁+o i₄=0 := by
  obtain ⟨a,c⟩ := sign H p s
  have e := flow_score H.left H.dA H.nA l p s (add_nonneg a c)
  have j := flow_score H.right H.dB H.nB f s p (add_nonneg c a)
  linarith

#print axioms sign
#print axioms sum_zero
end
end SigmaForkFlowPure

/-! If the first cofactor has a single weight, every leading score vanishes. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

theorem score_zero [CharZero F] (H : Outputs D A B b r x y)
    (l : Head D o b i₁ b) (p : Head D o r i₂ r₁)
    (s : Head D o y i₃ y₁) (f : Head D o x i₄ x₁) :
    o i₁=0 ∧ o i₂=0 ∧ o i₃=0 ∧ o i₄=0 := by
  obtain ⟨a,c⟩ := sign H p s
  have n : ¬0<o i₂+o i₃ := by
    intro pos
    exact H.before (quadratic (pure H.left H.dA H.nA H.right H.dB H.nB l p s f pos))
  have e := flow_score H.left H.dA H.nA l p s (add_nonneg a c)
  have j := sum_zero H l p s f
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma zero_only (t : Packet D V b) (k : Set.InjOn o (insert 0 t.support : Finset F))
    (h : p∈t.support) (i : o p=0) (j : ∀ u∈t.support,o u≤o p)
    (n : (-o) s=0) (l : ∀ u∈t.support,o s≤o u) :
    b∈part D 0 := by
  change -o s=0 at n
  have z (u) (hu : u∈t.support) : u=0 := by
    apply k (mem_insert_of_mem hu) (mem_insert_self _ _)
    rw [map_zero]
    linarith [j _ hu,l _ hu]
  have r := t.only h (fun u hu => (z u hu).trans (z p h).symm)
  rw [r,←z p h]
  exact t.spec _ h

#print axioms score_zero
#print axioms zero_only
end
end SigmaForkFlowPure

/-! The two ends of the weight interval force all four coordinates to have weight zero. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}
variable {i₁ i₂ i₃ i₄ : F} {r₁ y₁ b₁ x₁ : K}

theorem zero_weights [CharZero F] (H : Outputs D A B b r x y)
    (j : b∈pool D) (k : r∈pool D) (l : x∈pool D) (m : y∈pool D) :
    b∈part D 0 ∧ x∈part D 0 ∧ r∈part D 0 ∧ y∈part D 0 := by
  obtain ⟨C⟩ := expansion j
  obtain ⟨R⟩ := expansion k
  obtain ⟨X⟩ := expansion l
  obtain ⟨Y⟩ := expansion m
  obtain ⟨o,h⟩ := grading (insert 0 (C.support ∪ R.support ∪ X.support ∪ Y.support))
  have hC : Set.InjOn o (insert 0 C.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iC : Set.InjOn o C.support :=
    hC.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Cp,pC,Ch,Cb⟩ := C.big H.nb iC
  obtain ⟨Cn,nC,Cg,Cs⟩ := C.small H.nb iC
  have hR : Set.InjOn o (insert 0 R.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iR : Set.InjOn o R.support :=
    hR.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Rp,pR,Rh,Rb⟩ := R.big H.nr iR
  obtain ⟨Rn,nR,Rg,Rs⟩ := R.small H.nr iR
  have hX : Set.InjOn o (insert 0 X.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iX : Set.InjOn o X.support :=
    hX.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Xp,pX,Xh,Xb⟩ := X.big H.nx iX
  obtain ⟨Xn,nX,Xg,Xs⟩ := X.small H.nx iX
  have hY : Set.InjOn o (insert 0 Y.support : Finset F) := by
    apply h.mono
    intro p hp
    simp only [Finset.coe_insert,Finset.coe_union,Set.mem_insert_iff,Set.mem_union] at hp ⊢
    tauto
  have iY : Set.InjOn o Y.support :=
    hY.mono (fun _ hu => mem_insert_of_mem hu)
  obtain ⟨Yp,pY,Yh,Yb⟩ := Y.big H.ny iY
  obtain ⟨Yn,nY,Yg,Ys⟩ := Y.small H.ny iY
  have e := sum_zero H Ch Rh Yh Xh
  have e' := sum_zero H Cg Rg Yg Xg
  change -o Cn + -o Xn=0 at e'
  have pos : b=C.piece Cp := C.only pC (fun t ht =>
    iC ht pC (by linarith [Cb _ ht,Cs _ ht,Xb _ nX]))
  have neg : b=C.piece Cn := C.only nC (fun t ht =>
    iC ht nC (by linarith [Cb _ ht,Cs _ ht,Xb _ nX]))
  rw [←pos] at Ch
  rw [←neg] at Cg
  obtain ⟨a₁,a₂,a₃,a₄⟩ := score_zero H Ch Rh Yh Xh
  obtain ⟨b₁,b₂,b₃,b₄⟩ := score_zero H Cg Rg Yg Xg
  exact ⟨zero_only C hC pC a₁ Cb b₁ Cs,zero_only X hX pX a₄ Xb b₄ Xs,
    zero_only R hR pR a₂ Rb b₂ Rs,zero_only Y hY pY a₃ Yb b₃ Ys⟩

#print axioms zero_weights
end
end SigmaForkFlowPure

/-! Two cyclotomic square transitions in nested spaces invariant under a bracket. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F} {E : Derivation F K K}

structure Model (L : SigmaWeightPure.Bracket F K) (V W : Submodule F K)
    (q r y b x a c A B : K) (s : F) : Prop where
  act : Action L V W
  qv : q∈V
  rv : r∈V
  yv : y∈V
  bw : b∈W
  xw : x∈W
  aw : a∈W
  cw : c∈W
  step : b*r^2+1=a*(q^2+q+1)
  alt : x*y^2+1=c*((s • q)^2+s • q+1)
  scale : s≠0
  nA : A≠0
  nB : B≠0
  dA : L.act q A=0
  dB : L.act q B=0
  left : L.act q (b*r^2)=A*(r*y)
  right : L.act q (x*y^2)=B*(y*r)
  before : b*L.act q (L.act q b)≠(L.act q b)^2
  move : r*L.act q (L.act q r)≠(L.act q r)^2
  vary : y*L.act q (L.act q y)≠(L.act q y)^2
  next : L.act q x≠0

lemma not_fixed (n : a*D (D a)≠(D a)^2) : D a≠0 := by
  intro h
  apply n
  rw [h,D.map_zero,mul_zero,zero_pow (by decide : 2≠0)]

lemma nonzero (h : D a≠0) : a≠0 := by intro e;rw [e,D.map_zero] at h;contradiction

variable [CharZero F] [IsAlgClosed F] [FiniteDimensional F V] [FiniteDimensional F W]

theorem Model.zero (h : Model L V W q r y b x a c A B s) :
    b∈part (L.act q) 0 ∧ x∈part (L.act q) 0 ∧
    r∈part (L.act q) 0 ∧ y∈part (L.act q) 0 := by
  have ir := nonzero (not_fixed h.move)
  have iy := nonzero (not_fixed h.vary)
  have d : Outputs (L.act q) A B b r x y := by
    refine ⟨h.dA,h.dB,h.nA,h.nB,nonzero (not_fixed h.before),ir,nonzero h.next,
      iy,h.left,h.right,h.before,?_,?_⟩
    · intro o u
      exact h.move (one_side h.act h.qv h.rv h.bw h.aw (one_ne_zero : (1:F)≠0)
        (by simpa using h.step) ir u)
    · intro o u
      exact h.vary (one_side h.act h.qv h.yv h.xw h.cw h.scale h.alt iy u)
  have j := h.act.high _ h.qv
  have k := h.act.low _ h.qv
  exact zero_weights d (contains j h.bw) (contains k h.rv) (contains j h.xw) (contains k h.yv)

#print axioms not_fixed
#print axioms nonzero
#print axioms Model.zero
end
end SigmaForkFlowPure

/-! Pull a vanishing iterate down from the extended field. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlanePure
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeightPure.Bracket H E}

lemma part_iff : a∈part D 0 ↔ ∃ n : ℕ,D^[n] a=0 := by
  rw [part,mem_maxGenEigenspace]
  simp only [zero_smul,sub_zero,Module.End.pow_apply]
  rfl

lemma recover_zero
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (v : algebraMap K E a∈part (M.act (algebraMap K E q)) 0) :
    a∈part (L.act q) 0 := by
  obtain ⟨n,t⟩ := part_iff.mp v
  apply part_iff.mpr
  have e : Function.Semiconj (algebraMap K E) (L.act q) (M.act (algebraMap K E q)) :=
    fun y => (j q y).symm
  exact ⟨n,(map_eq_zero_iff _ (algebraMap K E).injective).mp ((e.iterate_right n a).trans t)⟩

lemma recover_ne
    (j : ∀ x y : K, M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y))
    (v : b*L.act q (L.act q b)≠(L.act q b)^2) :
    algebraMap K E b*M.act (algebraMap K E q) (M.act (algebraMap K E q) (algebraMap K E b))
      ≠(M.act (algebraMap K E q) (algebraMap K E b))^2 := by
  rw [j,j,←map_mul,←map_pow]
  exact (algebraMap K E).injective.ne v

#print axioms part_iff
#print axioms recover_zero
#print axioms recover_ne
end
end SigmaForkFlowPure

/-! Extend the two square identities and all three differential inequalities to a larger field. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlanePure
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeightPure.Bracket H E}

variable [Algebra F E] [Algebra F H] [IsScalarTower F K E] [IsScalarTower F H E]

lemma Model.lift (h : Model L V W q r y b x a c A B s) (M : SigmaWeightPure.Bracket H E)
    (j : ∀ x y : K,M.act (algebraMap K E x) (algebraMap K E y) = algebraMap K E (L.act x y)) :
    let I := algebraMap K E
    Model M (Submodule.span H (I '' (V : Set K))) (Submodule.span H (I '' (W : Set K)))
      (I q) (I r) (I y) (I b) (I x) (I a) (I c) (I A) (I B) (algebraMap F H s) := by
  let I := algebraMap K E
  have v {z : K} (hz : z∈V) : I z∈Submodule.span H (I '' (V : Set K)) :=
    Submodule.subset_span ⟨z,hz,rfl⟩
  have w {z : K} (hz : z∈W) : I z∈Submodule.span H (I '' (W : Set K)) :=
    Submodule.subset_span ⟨z,hz,rfl⟩
  have z (u : K) (t : u≠0) : I u≠0 := (map_ne_zero_iff I I.injective).mpr t
  refine ⟨transfer M j h.act,v h.qv,v h.rv,v h.yv,w h.bw,w h.xw,w h.aw,w h.cw,?_,?_,
    (map_ne_zero_iff _ (algebraMap F H).injective).mpr h.scale,z _ h.nA,z _ h.nB,
    ?_,?_,?_,?_,recover_ne j h.before,recover_ne j h.move,recover_ne j h.vary,?_⟩
  · simpa only [map_add,map_mul,map_one,map_pow] using congrArg (algebraMap K E) h.step
  · have e : algebraMap K E (s • q) = (algebraMap F H s) • (algebraMap K E q) := by
      rw [Algebra.smul_def,Algebra.smul_def,map_mul,
        ←IsScalarTower.algebraMap_apply,←IsScalarTower.algebraMap_apply]
    simpa only [map_add,map_mul,map_one,map_pow,e] using congrArg (algebraMap K E) h.alt
  · rw [j,h.dA,map_zero]
  · rw [j,h.dB,map_zero]
  · rw [←map_pow,←map_mul,j,h.left,map_mul,map_mul]
  · rw [←map_pow,←map_mul,j,h.right,map_mul,map_mul]
  · rw [j]
    exact z _ h.next

#print axioms Model.lift
end
end SigmaForkFlowPure

/-! Reduce a two-output system in the plane to the nilpotent case. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlanePure
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeightPure.Bracket H E}

theorem Model.reduce [CharZero F] [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} (h : Function.Commute P Q)
    (u : Model (plane t h) V W q r y b x a c A B s) :
    let D := (plane t h).act q
    b∈part D 0 ∧ x∈part D 0 ∧ r∈part D 0 ∧ y∈part D 0 := by
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let E := AlgebraicClosure K
  let H := algebraicClosure F E
  let _ : IsAlgClosed H := IsAlgClosure.isAlgClosed F
  obtain ⟨M,i⟩ := lift_plane E H t h
  let I := algebraMap K E
  let _ : FiniteDimensional H (Submodule.span H (I '' (V : Set K))) := finite_span
  let _ : FiniteDimensional H (Submodule.span H (I '' (W : Set K))) := finite_span
  obtain ⟨β,χ,ρ,υ⟩ := (u.lift M i).zero
  exact ⟨recover_zero i β,recover_zero i χ,recover_zero i ρ,recover_zero i υ⟩

#print axioms Model.reduce
end
end SigmaForkFlowPure

/-! Obstruction to a second scaled transition with a simple discrepancy. -/

namespace SigmaForkFlowPure
noncomputable section
open scoped Classical
open Module End Finset SigmaSpectrumPure SigmaOrbitPure
variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {D : Derivation F K K} {q r y b x A B w z t a c f g : K} {m n i j : ℕ}
variable {L : SigmaWeightPure.Bracket F K} {V W : Submodule F K} {o : F →+ ℚ}
variable {p s : F}
open SigmaJacobianPlanePure
variable {E H : Type} [Field E] [Field H] [Algebra K E] [Algebra H E]
variable {M : SigmaWeightPure.Bracket H E}

theorem Model.impossible [CharZero F] [CharZero K]
    [FiniteDimensional F V] [FiniteDimensional F W]
    {P Q : Derivation F K K} (h : Function.Commute P Q)
    (u : Model (plane t h) V W q r y b x a c A B s)
    (R : Subring K) (iR : ∀ n : ℕ,0<n → (n:K)⁻¹∈R)
    (na : A⁻¹∈R) (nb : B⁻¹∈R)
    (diff : x*y^2-z*(b*r^2)=w)
    (dz : (plane t h).act q z=0) (dw : (plane t h).act q w=0) (sc : Single R w)
    (bi : b∈R) (bd : (plane t h).act q b∈R) (xd : (plane t h).act q x∈R)
    (xi : ∀ i : ℕ,((plane t h).act q)^[i] x∈R)
    (yi : ∀ i : ℕ,((plane t h).act q)^[i] y∈R) : False := by
  obtain ⟨l,k,p,m⟩ := Model.reduce h u
  exact SigmaForkFlowPure.nilpotent R iR u.dA u.dB u.nA u.nB na nb
    (not_fixed u.move) (not_fixed u.before) u.next (nonzero (not_fixed u.vary))
    u.left u.right l k p m diff dz dw sc bi bd xd xi yi

#print axioms Model.impossible
end
end SigmaForkFlowPure
