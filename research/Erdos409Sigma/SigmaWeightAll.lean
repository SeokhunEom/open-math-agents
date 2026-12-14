import Mathlib

/-! Iterated derivatives of an element whose logarithmic derivative is a scalar multiple of that of a separable polynomial. -/

namespace SigmaWeight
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
end SigmaWeight

/-! A polynomial orbit forces the coefficient of a logarithmic derivative to be a nonnegative integer. -/

namespace SigmaWeight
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
end SigmaWeight

/-! Hamiltonian brackets add weights. Iterating a bracket of nonzero weight terminates on an eigenvector in a finite-dimensional stable space. -/

namespace SigmaWeight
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
end SigmaWeight

/-! The last nonzero iterate, and the effect of dividing a derivation by a constant of that derivation. -/

namespace SigmaWeight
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
end SigmaWeight

/-! A pair of opposite weights with separable product forces every other weight to be an integral multiple. -/

namespace SigmaWeight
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
end SigmaWeight

/-! In a finite-dimensional bracket algebra a separable opposite pair rules out all intervening weights. -/

namespace SigmaWeight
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
end SigmaWeight
