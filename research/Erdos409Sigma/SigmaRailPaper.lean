import SigmaQuayPaper

/-! The minimal polynomial in the cofactor has degree one using the affine-line count of roots. -/

/-! Polynomial substitution by a nonsingular affine change of coordinate. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}

def line (m b : F) : F[X] := C m*X+C b

lemma factor (h : m≠0) (b : F) : line m b=C m*(X+C (b/m)) := by
  rw [line,mul_add,←map_mul,mul_div_cancel₀ _ h]

lemma degree (h : m≠0) (b : F) : (line m b).natDegree=1 := by
  rw [factor h,natDegree_C_mul h,natDegree_X_add_C]

lemma top (h : m≠0) (b : F) : (line m b).leadingCoeff=m := by
  rw [factor h,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_add_C,mul_one]

lemma length (h : m≠0) (b : F) (p : F[X]) : (p.comp (line m b)).natDegree=p.natDegree := by
  rw [natDegree_comp,degree h,mul_one]

lemma main (h : m≠0) (b : F) (p : F[X]) :
    (p.comp (line m b)).leadingCoeff=p.leadingCoeff*m^p.natDegree := by
  rw [leadingCoeff_comp (by rw [degree h];decide),top h]

lemma power (h : m≠0) (b : F) (n k : ℕ) :
    ((line m b)^n).coeff k=m^n*((b/m)^(n-k)*(n.choose k:F)) := by
  rw [factor h,mul_pow,←map_pow,coeff_C_mul,coeff_X_add_C_pow]

#print axioms degree
#print axioms top
#print axioms length
#print axioms main
#print axioms power
end
end SigmaRail

/-! The second coefficient records the translation in an affine change of variable. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}

lemma second (h : m≠0) (b : F) (u : p.natDegree=n+1) :
    (p.comp (line m b)).coeff n=m^n*(p.coeff n+(n+1:F)*b*p.coeff (n+1)) := by
  have w : (∑ i ∈ range n,C (p.coeff i) * line m b ^ i).coeff n = 0 := by
    rw [finsetSum_coeff]
    apply sum_eq_zero
    intro i k
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (p:=line m b^i),mul_zero]
    simpa only [natDegree_pow,degree h,mul_one] using (mem_range.mp k)
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree< n+1+1)]
  simp only [Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp]
  rw [sum_range_succ,sum_range_succ,coeff_add,coeff_add,w,
    coeff_C_mul,coeff_C_mul,power h,power h]
  rw [Nat.choose_succ_self_right,Nat.choose_self,Nat.add_sub_cancel_left,Nat.sub_self,
    pow_zero,pow_one,Nat.cast_one,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp
  ring

lemma next (h : m≠0) (b : F) (u : 0< p.natDegree) :
    (p.comp (line m b)).nextCoeff*m =
      m^p.natDegree*(p.nextCoeff+(p.natDegree:F)*b*p.leadingCoeff) := by
  rw [nextCoeff_of_natDegree_pos (by rwa [length h]),
    nextCoeff_of_natDegree_pos u, length h,←coeff_natDegree]
  generalize z : p.natDegree=n
  obtain _|k := n
  · omega
  rw [Nat.add_sub_cancel,second h _ z,pow_succ,Nat.cast_add,Nat.cast_one]
  ring

#print axioms second
#print axioms next
end
end SigmaRail

/-! An affine substitution extends to rational functions and commutes with specialization. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}

lemma comp_ne (h : m≠0) (b : F) (g : p≠0) : p.comp (line m b) ≠ 0 := by
  rw [←leadingCoeff_ne_zero,main h]
  exact mul_ne_zero (leadingCoeff_ne_zero.mpr g) (pow_ne_zero _ h)

lemma comp_inj (h : m≠0) (b : F) : Function.Injective (compRingHom (line m b)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p e
  by_contra k
  exact comp_ne h b k e

def shift (h : m≠0) (b : F) : RatFunc F →+* RatFunc F :=
  IsFractionRing.lift (g:=(inc).comp (compRingHom (line m b)))
    ((IsFractionRing.injective _ _).comp (comp_inj h b))

lemma shift_inc (h : m≠0) (b : F) (p : F[X]) :
    shift h b (inc p)=inc (p.comp (line m b)) :=
  IsFractionRing.lift_algebraMap (g:=(inc).comp (compRingHom (line m b)))
    ((IsFractionRing.injective _ _).comp (comp_inj h b)) p

lemma shifted (h : m≠0) (b : F) (s : RatFunc F) :
    shift h b s=inc (s.num.comp (line m b))/inc (s.denom.comp (line m b)) := by
  conv_lhs => rw [←RatFunc.num_div_denom s,map_div₀,shift_inc,shift_inc]

lemma specialize (e : Transcendental F u) (f : Transcendental F v) (h : m≠0)
    (r : v=algebraMap F K m*u+algebraMap F K b) :
    (send e).comp (shift h b)=send f := by
  ext s
  change send e (shift h b s)=send f s
  rw [shifted,map_div₀,send_poly,send_poly,aeval_comp,aeval_comp,
    show aeval u (line m b)=v by simp only [line,map_add,map_mul,aeval_C,aeval_X,←r]]
  conv_rhs => rw [←RatFunc.num_div_denom s,map_div₀,send_poly,send_poly]

#print axioms comp_ne
#print axioms comp_inj
#print axioms shift_inc
#print axioms shifted
#print axioms specialize
end
end SigmaRail

/-! Count zeros minus poles on the affine line over the coefficient field, with multiplicity. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}

def count (s : RatFunc F) : ℤ := (s.num.roots.card:ℤ)-s.denom.roots.card

lemma fraction (g : p≠0) (h : q≠0) (w : s=inc p/inc q) :
    count s=(p.roots.card:ℤ)-q.roots.card := by
  have z : s≠0 := w.symm ▸ div_ne_zero (RatFunc.algebraMap_ne_zero g) (RatFunc.algebraMap_ne_zero h)
  have r := congrArg (fun f : F[X] => f.roots.card) ((RatFunc.num_mul_eq_mul_denom_iff h).mpr w)
  rw [roots_mul (mul_ne_zero (RatFunc.num_ne_zero z) h),
    roots_mul (mul_ne_zero g (RatFunc.denom_ne_zero s)),
    Multiset.card_add,Multiset.card_add] at r
  unfold count
  omega

lemma count_mul (g : s≠0) (h : t≠0) : count (s*t)=count s+count t := by
  have u := RatFunc.num_ne_zero g
  have v := RatFunc.num_ne_zero h
  have w := RatFunc.denom_ne_zero s
  have z := RatFunc.denom_ne_zero t
  have e : s*t=inc (s.num*t.num)/inc (s.denom*t.denom) := by
    rw [map_mul,map_mul,←div_mul_div_comm,RatFunc.num_div_denom,RatFunc.num_div_denom]
  rw [fraction (mul_ne_zero u v) (mul_ne_zero w z) e,
    roots_mul (mul_ne_zero u v),roots_mul (mul_ne_zero w z),Multiset.card_add,Multiset.card_add]
  unfold count
  omega

lemma root_count (h : m≠0) (b : F) (p : F[X]) :
    (p.comp (line m b)).roots.card=p.roots.card := by
  rw [line,roots_comp_C_mul_X_add_C _ _ _ (isUnit_iff_ne_zero.mpr h),Multiset.card_map]

lemma count_shift (h : m≠0) (b : F) (g : s≠0) : count (shift h b s)=count s := by
  rw [fraction (comp_ne h b (RatFunc.num_ne_zero g)) (comp_ne h b (RatFunc.denom_ne_zero s))
    (shifted h b s),root_count h,root_count h]
  rfl

#print axioms fraction
#print axioms count_mul
#print axioms root_count
#print axioms count_shift
end
end SigmaRail

/-! The linear coefficient in the cofactor update has two more poles than zeros on the affine line. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}

def phi (F : Type) [Field F] : F[X] := X^2+X+1

lemma phi_ne (F : Type) [Field F] : phi F ≠ 0 := by
  intro e
  have t : (phi F).eval 0=0 := by rw [e,eval_zero]
  simp [phi] at t

lemma line_ne (h : m≠0) (b : F) : line m b ≠ 0 :=
  fun e => by simpa [e] using degree h b

def gain (m b : F) : RatFunc F := inc (phi F) / inc (line m b ^ 2)
def offset (m b : F) : RatFunc F := inc (phi F - 1) / inc (line m b ^ 2)

lemma gain_ne (h : m≠0) (b : F) : gain m b ≠ 0 :=
  div_ne_zero (RatFunc.algebraMap_ne_zero (phi_ne F))
    (RatFunc.algebraMap_ne_zero (pow_ne_zero _ (line_ne h b)))

lemma count_pow (g : s≠0) (n : ℕ) : count (s^n)=(n:ℤ)*count s := by
  induction n with
  | zero =>
    have z := fraction (F:=F) one_ne_zero one_ne_zero (s:=1) (by simp)
    simpa only [pow_zero,Nat.cast_zero,zero_mul,sub_self] using z
  | succ k ih =>
    rw [pow_succ,count_mul (pow_ne_zero _ g) g,ih,Nat.cast_succ,add_mul,one_mul]

variable [LinearOrder F] [IsStrictOrderedRing F]

lemma no_roots : (phi F).roots=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro x e
  have t : (phi F).eval x=0 := (mem_roots (phi_ne F)).mp e
  simp only [phi,eval_add,eval_pow,eval_X,eval_one] at t
  nlinarith [sq_nonneg (2*x+1)]

lemma drop (h : m≠0) (b : F) : count (gain m b) = -2 := by
  rw [fraction (phi_ne F) (pow_ne_zero 2 (line_ne h b)) (show gain m b=_ from rfl),
    no_roots,roots_pow,line,roots_C_mul_X_add_C b h]
  simp

#print axioms phi_ne
#print axioms line_ne
#print axioms gain_ne
#print axioms count_pow
#print axioms no_roots
#print axioms drop
end
end SigmaRail

/-! Every minimal polynomial divides the common equation and can be chosen from a single finite set. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}

structure Minimal (e : Transcendental F u) (a : K) (P : Polynomial (RatFunc F)) : Prop where
  monic : P.Monic
  irr : Irreducible P
  root : Holds e a P
  least : ∀ T,Holds e a T → P ∣ T

open UniqueFactorizationMonoid in
lemma factors (g : P≠0) (h : Holds e a P) :
    ∃ T ∈ (normalizedFactors P).toFinset,Minimal e a T := by
  let : Algebra (RatFunc F) K := (send e).toAlgebra
  have w : aeval a P=0 := h
  have i : IsIntegral (RatFunc F) a :=
    (show IsAlgebraic (RatFunc F) a from ⟨P,g,w⟩).isIntegral
  have m := minpoly.monic i
  have k := minpoly.irreducible i
  exact ⟨minpoly (RatFunc F) a,Multiset.mem_toFinset.mpr
    ((mem_normalizedFactors_iff' g).mpr ⟨k,m.normalize_eq_self,minpoly.dvd _ _ w⟩),
    m,k,minpoly.aeval _ _,fun _ t => minpoly.dvd _ _ t⟩

lemma choose_min {x y : ℕ → K} (e : ∀ i,Transcendental F (x i))
    (g : P≠0) (h : ∀ i,Holds (e i) (y i) P) :
    ∃ p : ℕ → Polynomial (RatFunc F),(Set.range p).Finite ∧
      ∀ i,Minimal (e i) (y i) (p i) := by
  choose p l r using fun i => factors g (h i)
  refine ⟨p,Finset.finite_toSet _ |>.subset (Set.range_subset_iff.mpr l),r⟩

#print axioms factors
#print axioms choose_min
end
end SigmaRail

/-! Pull back the next minimal polynomial along the exact cofactor and base changes. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}

lemma transition (e : Transcendental F u)
    (r : v=algebraMap F K m*u+algebraMap F K b) (w : v≠0)
    (g : z*v^2+1=(a+1)*(u^2+u+1)) :
    (line (gain m b) (offset m b)).eval₂ (send e) a=z := by
  have l : aeval u (line m b)=v := by
    simp only [line,map_add,map_mul,aeval_C,aeval_X,←r]
  rw [line,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_C,gain,offset,
    map_div₀,map_div₀,send_poly,send_poly,send_poly,map_pow,l,map_sub,map_one]
  simp only [phi,map_add,map_pow,aeval_X,map_one]
  field_simp
  linear_combination -g

lemma transfer (i : Minimal e a P) (j : Minimal f z T)
    (h : m≠0) (r : v=algebraMap F K m*u+algebraMap F K b) (w : v≠0)
    (g : z*v^2+1=(a+1)*(u^2+u+1)) :
    P ∣ (T.map (shift h b)).comp (line (gain m b) (offset m b)) := by
  apply i.least
  rw [Holds,eval₂_comp,transition e r w g,eval₂_map,specialize e f h r]
  exact j.root

lemma scaled (l : p.Monic) (d : p ∣ q) (g : q ≠ 0) (t : q.natDegree=p.natDegree) :
    q=C q.leadingCoeff*p := by
  obtain ⟨r,rfl⟩ := d
  have e : r≠0 := right_ne_zero_of_mul g
  rw [natDegree_mul l.ne_zero e] at t
  have z := eq_C_of_natDegree_eq_zero (show r.natDegree=0 by omega)
  rw [leadingCoeff_mul,l.leadingCoeff,one_mul,leadingCoeff,show r.natDegree=0 by omega,←z,mul_comm]

#print axioms transition
#print axioms transfer
#print axioms scaled
end
end SigmaRail

/-! Center a monic polynomial at the mean of its roots without extending the field. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}

def hub (p : F[X]) : F := -p.nextCoeff/(p.natDegree:F)
def core (p : F[X]) : F := p.eval (hub p)

lemma core_ne (e : Irreducible p) (h : p.natDegree≠1) : core p≠0 := by
  intro u
  have w := (mem_roots e.ne_zero (a:=hub p)).mpr u
  rw [roots_eq_zero_of_irreducible_of_natDegree_ne_one e h] at w
  exact Multiset.notMem_zero _ w

lemma core_map (f : F →+* F) : core (p.map f)=f (core p) := by
  rw [core,hub,nextCoeff_map f.injective,natDegree_map_eq_of_injective f.injective,
    ←map_natCast f,←map_neg,←map_div₀,eval_map,eval₂_at_apply]
  rfl

variable [CharZero F]

lemma translate (h : m≠0) (l : q.Monic) (u : 0< p.natDegree) (k : q.natDegree=p.natDegree)
    (w : q.comp (line m b)=C (m^p.natDegree)*p) :
    hub q = m*hub p+b := by
  have z := next (p:=q) h b (by omega)
  rw [w,nextCoeff_C_mul,l.leadingCoeff,k,mul_one,mul_assoc] at z
  have y := mul_left_cancel₀ (pow_ne_zero p.natDegree h) z
  have t : (p.natDegree:F)≠0 := by exact_mod_cast u.ne'
  rw [hub,hub,k]
  field_simp
  linear_combination y

lemma centered (h : m≠0) (l : q.Monic) (u : 0< p.natDegree) (k : q.natDegree=p.natDegree)
    (w : q.comp (line m b)=C (m^p.natDegree)*p) :
    core q=m^p.natDegree*core p := by
  have z := congrArg (eval (hub p)) w
  rw [eval_comp,line,eval_add,eval_mul,eval_C,eval_X,eval_C,eval_mul,eval_C,
    ←translate h l u k w] at z
  exact z

#print axioms core_ne
#print axioms core_map
#print axioms translate
#print axioms centered
end
end SigmaRail

/-! Minimal degrees never decrease and equal degrees above one force a strict drop in the centered zero count. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}

def Ranked (p q : Polynomial (RatFunc F)) : Prop :=
  p.natDegree≤ q.natDegree ∧
    (p.natDegree≠1 → q.natDegree=p.natDegree → count (core q)< count (core p))

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem descend (i : Minimal e a P) (j : Minimal f z T)
    (h : m≠0) (r : v=algebraMap F K m*u+algebraMap F K b) (w : v≠0)
    (g : z*v^2+1=(a+1)*(u^2+u+1)) : Ranked P T := by
  have d := transfer i j h r w g
  have k := gain_ne h b
  have f := (shift h b).injective
  have g := j.monic.map (shift h b)
  have V := comp_ne k (offset m b) g.ne_zero
  have D := natDegree_map_eq_of_injective f T
  constructor
  · have l := natDegree_le_of_dvd d V
    rwa [length k,D] at l
  intro t y
  have K := D.trans y
  have l := scaled i.monic d V ((length k _ _).trans K)
  rw [main k,g.leadingCoeff,one_mul,K] at l
  have o := centered k g i.irr.natDegree_pos K l
  rw [core_map] at o
  have a₀ := core_ne i.irr t
  have b₀ := core_ne j.irr (by omega)
  have z₀ := congrArg count o
  rw [count_shift h _ b₀,count_mul (pow_ne_zero _ k) a₀,count_pow k,drop h] at z₀
  have := i.irr.natDegree_pos
  omega

#print axioms descend
end
end SigmaRail

/-! A finite family of minimal polynomials leaves no room for even one nonlinear term. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}

lemma constant {B C : Type} [LinearOrder C] {p : ℕ → B} (g : (Set.range p).Finite)
    (r : B → C) (s : ∀ i,r (p i)≤ r (p (i+1))) :
    ∃ i,∀ j≥ i,r (p j)=r (p i) := by
  have k : Monotone (r ∘ p) := monotone_nat_of_le_succ s
  obtain ⟨_,⟨_,⟨i,rfl⟩,rfl⟩,t⟩ := (g.image r).exists_maximal
    ⟨r (p 0),p 0,⟨0,rfl⟩,rfl⟩
  exact ⟨i,fun j h => le_antisymm (t ⟨p j,⟨j,rfl⟩,rfl⟩ (k h)) (k h)⟩

lemma one {p : ℕ → Polynomial (RatFunc F)} (g : (Set.range p).Finite)
    (d : ∀ i,0<(p i).natDegree) (w : ∀ i,Ranked (p i) (p (i+1))) :
    ∀ i,(p i).natDegree=1 := by
  intro i
  obtain ⟨y,z⟩ := constant g natDegree (fun j => (w j).1)
  have k : Monotone (natDegree ∘ p) := monotone_nat_of_le_succ (fun j => (w j).1)
  have h : (p i).natDegree≤(p y).natDegree :=
    (k (le_max_left i y)).trans_eq (z _ (le_max_right i y))
  suffices e : (p y).natDegree=1 by have := d i;omega
  by_contra m
  have t : StrictAnti (fun j => count (core (p (y+j)))) := by
    apply strictAnti_nat_of_succ_lt
    intro j
    rw [←add_assoc]
    exact (w (y+j)).2 (by rw [z _ (by omega)];exact m)
      ((z _ (by omega)).trans (z _ (by omega)).symm)
  have b := (g.image (fun v => count (core v))).preimage t.injective.injOn
  apply Set.infinite_univ (α:=ℕ)
  exact b.subset fun j _ => ⟨p (y+j),⟨_,rfl⟩,rfl⟩

#print axioms constant
#print axioms one
end
end SigmaRail

/-! Algebraic cofactors on an infinite affine path necessarily belong to the rational function field. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}
variable {Q A : ℕ → K} {M B : ℕ → F} {G : ℕ → RatFunc F}
open SigmaQuay (Data)
open SigmaTone (Links)

theorem rational [LinearOrder F] [IsStrictOrderedRing F]
    (e : ∀ i,Transcendental F (Q i)) (l : ∀ i,Q i≠0)
    (d : ∀ i,M i≠0) (r : ∀ i,Q (i+1)=algebraMap F K (M i)*Q i+algebraMap F K (B i))
    (w : Links A Q) (g : P≠0) (k : ∀ i,Holds (e i) (A i) P) :
    ∃ G : ℕ → RatFunc F,(Set.range G).Finite ∧ ∀ i,send (e i) (G i)=A i := by
  obtain ⟨p,s,y⟩ := choose_min e g k
  have c := one s (fun i => (y i).irr.natDegree_pos)
    (fun i => descend (y i) (y (i+1)) (d i) (r i) (l _) (w i))
  let f := fun t : Polynomial (RatFunc F) => -t.coeff 0
  refine ⟨f ∘ p,by rw [Set.range_comp];exact s.image f,?_⟩
  intro i
  have a := (y i).root
  rw [Holds,(y i).monic.eq_X_add_C (c i),eval₂_add,eval₂_X,eval₂_C] at a
  simp only [Function.comp_apply,f,map_neg]
  exact (eq_neg_of_add_eq_zero_left a).symm

lemma rule (e : Transcendental F u) (f : Transcendental F v)
    (h : m≠0) (r : v=algebraMap F K m*u+algebraMap F K b) (w : v≠0)
    (g : z*v^2+1=(a+1)*(u^2+u+1)) (i : send e s=a) (j : send f t=z) :
    shift h b t=gain m b*s+offset m b := by
  apply (send e).injective
  rw [←RingHom.comp_apply,specialize e f h r,j,map_add,map_mul,i]
  have k := transition e r w g
  rw [line,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,eval₂_C] at k
  exact k.symm

#print axioms rational
#print axioms rule
end
end SigmaRail

/-! The finite family of rational functions satisfies the link identically over the coefficient field. -/

namespace SigmaRail
noncomputable section
open Polynomial Finset
open scoped Classical
variable {F : Type} [Field F] {m b x y : F} {p q : F[X]} {n : ℕ}
open SigmaQuay (send send_poly send_C send_X Holds)
local notation "inc" => algebraMap F[X] (RatFunc F)
variable {K : Type} [Field K] [Algebra F K] {u v a z : K} {s t : RatFunc F}
variable {P T : Polynomial (RatFunc F)} {e : Transcendental F u} {f : Transcendental F v}
variable {Q A : ℕ → K} {M B : ℕ → F} {G : ℕ → RatFunc F}
open SigmaQuay (Data)
open SigmaTone (Links)

structure Charts (G : ℕ → RatFunc F) (M B : ℕ → F) : Prop where
  finite : (Set.range G).Finite
  slopes : (Set.range M).Finite
  shifts : (Set.range B).Finite
  nz : ∀ i,M i≠0
  link : ∀ i,shift (nz i) (B i) (G (i+1))=gain (M i) (B i)*G i+offset (M i) (B i)

open SigmaReed (R)
open SigmaTone (seq)
open SigmaChord (view)
open SigmaQuay (fieldOf)
variable {U : Ultrafilter ℕ} {N τ a₀ q : ℕ → ℕ}
local notation "D" => fieldOf U τ
local notation "A₁" => seq U (view τ a₀)
local notation "Q₁" => seq U (view τ q)

theorem charts (c : Data U N τ a₀ q) :
    ∃ (G : ℕ → RatFunc D) (M B : ℕ → D),Charts G M B ∧
      (∀ i,Q₁ (i+1)=(M i:R U)*Q₁ i+(B i:R U)) ∧ ∀ i,send (c.trans i) (G i)=A₁ i := by
  obtain ⟨j,m,b,u⟩ := c.lines
  unfold SigmaQuay.Menu at u
  choose t r using u
  let M := m ∘ t
  let B := b ∘ t
  have d (i : ℕ) : M i≠0 := by
    intro z
    have k : Q₁ (i+1)=algebraMap D (R U) (B i) := by
      have a : m (t i)=0 := z
      change Q₁ (i+1)=(b (t i):R U)
      simpa only [a,Subfield.coe_zero,zero_mul,zero_add] using r i
    exact c.trans _ ⟨X-C (B i),X_sub_C_ne_zero _,by rw [map_sub,aeval_X,aeval_C,k,sub_self]⟩
  have l (i) := (SigmaHelm.pos c.right i).ne'
  have w := SigmaTone.link c.step
  obtain ⟨P,g,k⟩ := c.law
  obtain ⟨G,y,s⟩ := rational (B:=B) c.trans l d r w g k
  refine ⟨G,M,B,⟨y,?_,?_,d,fun i => rule _ _ _ (r i) (l _) (w i) (s i) (s (i+1))⟩,r,s⟩
  · exact (Set.finite_range m).subset fun _ ⟨i,h⟩ => ⟨t i,h⟩
  · exact (Set.finite_range b).subset fun _ ⟨i,h⟩ => ⟨t i,h⟩

#print axioms charts
end
end SigmaRail
