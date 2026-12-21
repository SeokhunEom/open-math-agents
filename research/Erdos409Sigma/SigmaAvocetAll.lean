import SigmaSoraAll

/-! Degrees, leading coefficients and uniform separation along rational parameters for the two-square support condition. -/

/- A normalized resultant is the product at all complex roots with multiplicity. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

def value (F G : ℚ[X]) : ℚ :=
  (F.resultant G F.natDegree G.natDegree)/F.leadingCoeff^G.natDegree

lemma product (f : F≠0) (G : ℚ[X]) :
    ι (value F G) = ((F.map ι).roots.map fun z => aeval z G).prod := by
  have a : Function.Injective ι := (RingHom.injective ι)
  have b := resultant_eq_prod_eval (F.map ι) (G.map ι) G.natDegree
    (natDegree_map_eq_of_injective a G).le (IsAlgClosed.splits _)
  simp only [natDegree_map_eq_of_injective a,leadingCoeff_map_of_injective a,
    eval_map_algebraMap,resultant_map_map] at b
  rw [value,map_div₀,map_pow,b,mul_div_cancel_left₀]
  exact pow_ne_zero _ ((map_ne_zero_iff ι a).mpr (leadingCoeff_ne_zero.mpr f))

lemma root (f : F≠0) {z : ℂ} (u : z ∈ (F.map ι).roots) : aeval z F=0 := by
  rw [←eval_map_algebraMap]
  exact (mem_roots (Polynomial.map_ne_zero f)).mp u

lemma whole (f : F≠0) (g : ∀ z : ℂ,aeval z F=0 → IsIntegral ℤ (aeval z G)) :
    IsIntegral ℤ (value F G) := by
  let _ : IsScalarTower ℤ ℚ ℂ := IsScalarTower.of_algebraMap_eq fun i => by simp
  have down (x : ℚ) (h : IsIntegral ℤ (ι x)) : IsIntegral ℤ x := by
    obtain ⟨p,m,e⟩ := h
    refine ⟨p,m,?_⟩
    apply (RingHom.injective ι)
    rw [map_zero]
    exact (aeval_algHom_apply (IsScalarTower.toAlgHom ℤ ℚ ℂ) x p).symm.trans e
  apply down
  rw [product f]
  apply IsIntegral.multiset_prod
  intro x hx
  obtain ⟨z,u,rfl⟩ := Multiset.mem_map.mp hx
  exact g z (root f u)

#print axioms value
#print axioms product
#print axioms root
#print axioms whole
end
end SigmaAvocet

/- Two polynomial functions with constant product at the roots have constant product of their norms. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

lemma multiply (f : F≠0) (e : U*V=C a+F*J) :
    value F U * value F V = a ^ F.natDegree := by
  have b := leadingCoeff_ne_zero.mpr f
  have l : J.natDegree+F.natDegree ≤ U.natDegree+V.natDegree ∨ J=0 := by
    by_cases t : J=0
    · exact Or.inr t
    left
    have r : J*F=U*V-C a := by rw [e,add_sub_cancel_left,mul_comm]
    rw [←natDegree_mul t f,r]
    exact (natDegree_sub_le _ _).trans (max_le natDegree_mul_le (by simp))
  have t : F.resultant (U*V) F.natDegree (U.natDegree+V.natDegree) =
      F.leadingCoeff^(U.natDegree+V.natDegree)*a^F.natDegree := by
    rw [e]
    rcases l with h|rfl
    · rw [resultant_add_mul_right _ _ _ _ _ h le_rfl,resultant_C_right,coeff_natDegree]
    rw [mul_zero,add_zero,resultant_C_right,coeff_natDegree]
  rw [value,value,div_mul_div_comm,←resultant_mul_right _ _ _ _ le_rfl,t,←pow_add,
    mul_div_cancel_left₀ _ (pow_ne_zero _ b)]

lemma magnitude (p : IsIntegral ℤ a) (q : IsIntegral ℤ b) (z : a*b=1) : |a|=1 := by
  obtain ⟨u,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp p
  obtain ⟨v,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp q
  have t : u*v=1 := by exact_mod_cast (show (u:ℚ)*v=1 by simpa using z)
  have k : IsUnit u := isUnit_of_dvd_one ⟨v,t.symm⟩
  rcases Int.isUnit_iff.mp k with rfl|rfl <;> simp

lemma integer_abs (p : IsIntegral ℤ a) : IsIntegral ℤ |a| := by
  rcases le_total 0 a with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]
  exact p.neg

#print axioms multiply
#print axioms magnitude
#print axioms integer_abs
end
end SigmaAvocet

/- Absolute reciprocity and evaluation modulo a polynomial. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

lemma reciprocal (f : F≠0) (g : G≠0) :
    |value F G| * |F.leadingCoeff|^G.natDegree =
    |value G F| * |G.leadingCoeff|^F.natDegree := by
  rw [←abs_pow,←abs_pow,←abs_mul,←abs_mul,value,value,
    div_mul_cancel₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr f)),
    div_mul_cancel₀ _ (pow_ne_zero _ (leadingCoeff_ne_zero.mpr g)),resultant_comm]
  simp [abs_mul,abs_pow]

lemma constant (f : F≠0) (e : G=C a + F*J) : value F G = a^F.natDegree := by
  have g := multiply (U:=G) (V:=1) f (by rw [mul_one,e] : G*1=C a + F*J)
  have r : value F 1=1 := by simp [value]
  rwa [r,mul_one] at g

lemma exchange (j : J≠0) (u : U≠0) (f : F≠0)
    (e : U=1+J*P) (q : U*V=1+F*J) (h : |value F U|=1) :
    |F.leadingCoeff|^U.natDegree * |J.leadingCoeff|^U.natDegree =
    |U.leadingCoeff|^(F.natDegree+J.natDegree) := by
  have l := reciprocal f u
  rw [h,one_mul] at l
  have s := reciprocal u j
  have t := constant (G:=U) (a:=1) j (J:=P) (by simpa using e)
  rw [t,one_pow,abs_one,one_mul] at s
  have b : value U F * value U J = (-1:ℚ)^U.natDegree := by
    apply multiply (J:=V) u
    rw [q,map_neg,map_one]
    ring
  have c : |value U F| * |value U J|=1 := by rw [←abs_mul,b,abs_pow];simp
  rw [l,←s,mul_mul_mul_comm,c,one_mul,pow_add]

#print axioms reciprocal
#print axioms constant
#print axioms exchange
end
end SigmaAvocet

/- The two-square cubic has two inverse functions and a second product equal to three on its zero locus. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

def sumShift (P R : ℚ[X]) := P+R-1
def gap (P R : ℚ[X]) := (P+1)*R^2+(P^2+P+1)*(R+1)
def left (P R : ℚ[X]) := 1+sumShift P R*(P+1)
def weight (P R : ℚ[X]) := -((P+1)*(R+1)+1)

lemma shifted (P R : ℚ[X]) :
    gap P R=C 3+sumShift P R*((P+1)*(R+1)+1) := by
  unfold gap sumShift
  rw [map_ofNat]
  ring

lemma inverse (P R : ℚ[X]) :
    left P R*left R P=1+gap P R*sumShift P R := by
  unfold gap left sumShift
  ring

lemma triple (P R : ℚ[X]) :
    sumShift P R * weight P R=C 3+gap P R*(-1) := by
  rw [shifted,weight]
  ring

def Tame (P R : ℚ[X]) : Prop :=
  ∀ z : ℂ, aeval z (gap P R)=0 → IsIntegral ℤ (aeval z P) ∧ IsIntegral ℤ (aeval z R)

lemma tame (p : gap P R ∣ (P^8-1)^k) (r : gap P R ∣ (R^8-1)^d) : Tame P R := by
  intro z hz
  have one : IsIntegral ℤ (1:ℂ) := isIntegral_one
  have eqn (W : ℚ[X]) {n : ℕ} (h : gap P R ∣ (W^8-1)^n) :
      IsIntegral ℤ (aeval z W) := by
    have a := map_dvd (aeval z) h
    rw [hz,zero_dvd_iff,map_pow,map_sub,map_pow,map_one] at a
    apply IsIntegral.of_pow (by decide : 0<(8:ℕ))
    rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero a)]
    exact one
  exact ⟨eqn P p,eqn R r⟩

#print axioms sumShift
#print axioms gap
#print axioms left
#print axioms weight
#print axioms shifted
#print axioms inverse
#print axioms triple
#print axioms Tame
#print axioms tame
end
end SigmaAvocet

/- An absolute norm equal to one and a divisor of a power of three. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

lemma unit (w : Tame P R) (f : gap P R≠0) : |value (gap P R) (left P R)|=1 := by
  have a : IsIntegral ℤ (1:ℂ) := isIntegral_one
  apply magnitude (b:=value (gap P R) (left R P))
  · apply whole f
    intro z h
    obtain ⟨p,r⟩ := w z h
    simp only [left,sumShift,map_add,map_sub,map_mul,map_one]
    exact a.add (((p.add r).sub a).mul (p.add a))
  · apply whole f
    intro z h
    obtain ⟨p,r⟩ := w z h
    simp only [left,sumShift,map_add,map_sub,map_mul,map_one]
    exact a.add (((r.add p).sub a).mul (r.add a))
  simpa using multiply (J:=sumShift P R) (U:=left P R) (V:=left R P) (a:=1) f
    (by simpa using inverse P R)

lemma three (w : Tame P R) (f : gap P R≠0) :
    IsIntegral ℤ |value (gap P R) (weight P R)| ∧
    |value (gap P R) (sumShift P R)| * |value (gap P R) (weight P R)| =
      (3:ℚ)^(gap P R).natDegree := by
  refine ⟨integer_abs (whole f ?_),?_⟩
  · intro z h
    obtain ⟨p,r⟩ := w z h
    have a : IsIntegral ℤ (1:ℂ) := isIntegral_one
    simp only [weight,map_neg,map_add,map_mul,map_one]
    exact (((p.add a).mul (r.add a)).add a).neg
  rw [←abs_mul,multiply f (triple P R),abs_pow,abs_of_pos (by decide : 0<(3:ℚ))]

lemma norms (w : Tame P R) (j : sumShift P R≠0) (u : left P R≠0) (f : gap P R≠0) :
    |(gap P R).leadingCoeff|^(left P R).natDegree *
      |(sumShift P R).leadingCoeff|^(left P R).natDegree =
      |(left P R).leadingCoeff|^((gap P R).natDegree+(sumShift P R).natDegree) ∧
    |value (gap P R) (sumShift P R)| * |(gap P R).leadingCoeff|^(sumShift P R).natDegree =
      (3:ℚ)^(sumShift P R).natDegree * |(sumShift P R).leadingCoeff|^(gap P R).natDegree := by
  refine ⟨exchange j u f (P:=P+1) rfl (inverse P R) (unit w f),?_⟩
  have t := reciprocal f j
  rw [constant j (shifted P R),abs_pow,abs_of_pos (by decide : 0<(3:ℚ))] at t
  exact t

#print axioms unit
#print axioms three
#print axioms norms
end
end SigmaAvocet

/- Keep degree and leading coefficient together while forming the two norm identities. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

structure Top (F : ℚ[X]) (n : ℕ) (a : ℚ) : Prop where
  deg : F.natDegree=n
  lc : F.leadingCoeff=a
  hi : 0< n
  pos : 0< a

lemma Top.ne (w : Top F n a) : F≠0 :=
  leadingCoeff_ne_zero.mp (w.lc.symm ▸ w.pos.ne' : F.leadingCoeff≠0)

lemma Top.inc (w : Top F n a) {G : ℚ[X]} (g : G.natDegree< n) :
    Top (F+G) n a := by
  have r := g.trans_eq w.deg.symm
  exact ⟨(natDegree_add_eq_left_of_natDegree_lt r).trans w.deg,
    (leadingCoeff_add_of_degree_lt' (degree_lt_degree r)).trans w.lc,w.hi,w.pos⟩

lemma Top.both (w : Top F n a) (y : Top G n b) : Top (F+G) n (a+b) := by
  have t := add_pos w.pos y.pos
  have h : (F+G).coeff n=a+b := by
    rw [coeff_add,←w.lc,←y.lc,leadingCoeff,leadingCoeff,w.deg,y.deg]
  have v : (F+G).natDegree=n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact (natDegree_add_le _ _).trans (max_le w.deg.le y.deg.le)
    exact h.symm ▸ t.ne'
  exact ⟨v,by rw [leadingCoeff,v,h],w.hi,t⟩

lemma Top.times (w : Top F n a) (y : Top G m b) : Top (F*G) (n+m) (a*b) :=
  ⟨by rw [natDegree_mul w.ne y.ne,w.deg,y.deg],by rw [leadingCoeff_mul,w.lc,y.lc],
    add_pos w.hi y.hi,mul_pos w.pos y.pos⟩

lemma Top.one (w : Top F n a) : Top (F+1) n a := w.inc (by simpa using w.hi)

lemma Top.dec (w : Top F n a) : Top (F-1) n a := by
  rw [sub_eq_add_neg]
  exact w.inc (by simpa using w.hi)

#print axioms Top.ne
#print axioms Top.inc
#print axioms Top.both
#print axioms Top.times
#print axioms Top.one
#print axioms Top.dec
end
end SigmaAvocet

/- Evaluate the two norm constraints using the leading coefficients of P, R and their sum. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

lemma outer (p : Top P m a) (r : Top R n b) (j : Top (P+R) n h) :
    Top (sumShift P R) n h ∧ Top (left P R) (m+n) (h*a) ∧
    Top (gap P R) (m+n+n) (h*(a*b)) := by
  have k : Top (sumShift P R) n h := j.dec
  refine ⟨k,?_,?_⟩
  · rw [left,add_comm,add_comm m n]
    exact (k.times p.one).one
  have z := (k.times (p.one.times r.one).one)
  rw [shifted,add_comm,add_comm (m+n) n]
  exact z.inc (by simpa using z.hi)

lemma constraint (w : Tame P R) (p : Top P m a) (r : Top R n b) (j : Top (P+R) n h) :
    (h*b)^(m+n)=(h*a)^(n+n) ∧
    |value (gap P R) (sumShift P R)| * (h*(a*b))^n=3^n*h^(m+n+n) := by
  obtain ⟨s,u,g⟩ := outer p r j
  obtain ⟨e,t⟩ := norms w s.ne u.ne g.ne
  have h₀ := j.pos
  have a₀ := p.pos
  have b₀ := r.pos
  rw [g.lc,u.deg,s.lc,u.lc,g.deg,s.deg,abs_of_pos (by positivity),
    abs_of_pos h₀,abs_of_pos (by positivity)] at e
  rw [g.lc,s.lc,g.deg,s.deg,abs_of_pos (mul_pos h₀ (mul_pos a₀ b₀)),abs_of_pos h₀] at t
  refine ⟨?_,t⟩
  apply mul_left_cancel₀ (show (h*a)^(m+n)≠0 by positivity)
  rw [←mul_pow,←pow_add,show m+n+(n+n)=m+n+n+n by omega,
    show h*a*(h*b)=h*(a*b)*h by ring,mul_pow]
  exact e

lemma balanced (w : Tame P R) (p : Top P n a) (r : Top R n b) : a=b := by
  have h := add_pos p.pos r.pos
  have e := (constraint w p r (p.both r)).1
  have y := (pow_left_inj₀ (mul_pos h r.pos).le (mul_pos h p.pos).le
    (add_pos p.hi p.hi).ne').mp e
  exact (mul_left_cancel₀ h.ne' y).symm

#print axioms outer
#print axioms constraint
#print axioms balanced
end
end SigmaAvocet

/- Equal degrees would force a positive power of twelve to divide the matching power of twenty-seven. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ

lemma twelve (w : Tame P R) (p : Top P n a) (r : Top R n a) :
    |value (gap P R) (sumShift P R)| = 12^n := by
  have t := (constraint w p r (p.both r)).2
  have l := p.pos
  apply mul_right_cancel₀ (show ((a+a)*(a*a))^n≠0 by positivity)
  rw [t,pow_add,pow_add,←mul_pow,←mul_pow,←mul_pow,←mul_pow]
  ring

lemma parity (n₀ : 0< n) (w : IsIntegral ℤ a) (e : (12:ℚ)^n*a=3^(n+n+n)) : False := by
  obtain ⟨t,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp w
  have h : (12:ℤ)^n*t=3^(n+n+n) := by
    exact_mod_cast (show (12:ℚ)^n*t=3^(n+n+n) by simpa using e)
  have u := congrArg (Int.castRingHom (ZMod 2)) h
  simp only [map_mul,map_pow,map_ofNat] at u
  rw [show (12:ZMod 2)=0 by decide,show (3:ZMod 2)=1 by decide,zero_pow n₀.ne',
    zero_mul,one_pow] at u
  exact zero_ne_one u

theorem unequal (w : Tame P R) (p : Top P n a) (r : Top R n b) : False := by
  obtain rfl := balanced w p r
  obtain ⟨_,_,t⟩ := outer p r (p.both r)
  obtain ⟨z,s⟩ := three w t.ne
  rw [twelve w p r,t.deg] at s
  exact parity p.hi z s

lemma proportional (w : Tame P R) (p : Top P m a) (r : Top R n b) (d : m< n) :
    a^n=b^m := by
  have h : Top (P+R) n b := by rw [add_comm];exact r.inc (p.deg.trans_lt d)
  have e := (constraint w p r h).1
  rw [mul_pow,pow_add,pow_add] at e
  have k := p.pos
  have l := r.pos
  have u : b^m*b^n=(b*a)^n := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ)≠0)).mp
    rw [sq,sq]
    exact e
  rw [mul_pow,mul_comm (b^m)] at u
  exact (mul_left_cancel₀ (show b^n≠0 by positivity) u).symm

#print axioms twelve
#print axioms parity
#print axioms unequal
#print axioms proportional
end
end SigmaAvocet

/- For arbitrarily late integral samples, the prime support condition forces each root onto the eighth roots of unity. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ

def Many (P R : ℚ[X]) : Prop :=
  ∀ N : ℕ,∃ t≥ N, ∃ q r : ℕ,Pair q r ∧ P.eval (t:ℚ)=q ∧ R.eval (t:ℚ)=r

lemma switch (w : Many P R) : Many R P := by
  intro N
  obtain ⟨t,l,q,r,h,x,y⟩ := w N
  refine ⟨t,l,r,q,⟨h.last,h.first,h.rel.symm,?_⟩,y,x⟩
  intro p pr u
  rw [mul_comm]
  apply h.ok p pr
  rw [show SigmaSora.gap q r=SigmaSora.gap r q by unfold SigmaSora.gap;ring]
  exact u

lemma covers (z : 0< d) (s : Clears (gap P R) d H) (b : Clears (P^8-1) e K) :
    Covers H K := by
  intro x h
  unfold Clears at s b
  rw [s,eval_mul,eval_C] at h
  have t := (mul_eq_zero.mp h).resolve_left (by positivity)
  simp only [gap,eval_add,eval_mul,eval_one,eval_pow] at t
  have y := (SigmaDipper.rational_zero (P.eval x) (R.eval x)).mp (by linear_combination t)
  rw [b,eval_mul,eval_sub,eval_pow,eval_one,y.1]
  norm_num

lemma detected (w : Many P R) (z : 0< d) (s : Clears (gap P R) d H)
    (b : Clears (P^8-1) e K) : Detected H K d := by
  intro N
  obtain ⟨t,l,q,r,h,x,y⟩ := w N
  have u : H.eval (t:ℤ) = (d:ℤ)*SigmaSora.gap q r := by
    have a := s.eval t
    simp only [gap,eval_add,eval_mul,eval_one,eval_pow,x,y] at a
    unfold SigmaSora.gap
    exact_mod_cast a
  have v : K.eval (t:ℤ) = (e:ℤ)*((q:ℤ)^8-1) := by
    have a := b.eval t
    rw [eval_sub,eval_pow,eval_one,x] at a
    exact_mod_cast a
  refine ⟨t,l,?_,?_⟩
  · rw [u]
    unfold SigmaSora.gap
    positivity
  intro p pr a
  rw [u] at a
  have j : p ∣ d*SigmaSora.gap q r := by exact_mod_cast a
  rcases pr.dvd_mul.mp j with g|g
  · exact Or.inl g
  rw [v]
  exact Or.inr (dvd_mul_of_dvd_right (h.eighth pr g) _)

#print axioms Many
#print axioms switch
#print axioms covers
#print axioms detected
end
end SigmaAvocet

/- Eliminate fixed denominators before applying the two resultant identities. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ

lemma power (he : Escape) (w : Many P R) : ∃ k : ℕ,gap P R ∣ (P^8-1)^k := by
  obtain ⟨d,z,H,a⟩ := SigmaSora.denominator (gap P R)
  obtain ⟨e,v,K,b⟩ := SigmaSora.denominator (P^8-1)
  obtain ⟨k,l⟩ := SigmaSora.capture he (covers z a b) z (detected w z a b)
  refine ⟨k,?_⟩
  unfold Clears at a b
  rw [a,b,mul_pow] at l
  have t := (dvd_mul_left (gap P R) (C (d:ℚ))).trans l
  have u : IsUnit (C (e:ℚ)) := (isUnit_iff_ne_zero.mpr (show (e:ℚ)≠0 by positivity)).map C
  have h := t.trans (mul_dvd_mul_right ((u.pow k).dvd : C (e:ℚ)^k ∣ 1) _)
  rwa [one_mul] at h

lemma typed (he : Escape) (w : Many P R) : Tame P R := by
  obtain ⟨k,h⟩ := power he w
  obtain ⟨d,g⟩ := power he (switch w)
  rw [show gap R P=gap P R by unfold gap;ring] at g
  exact tame h g

#print axioms power
#print axioms typed
end
end SigmaAvocet

/- The dominant monomials at a recurrent integer parameter must agree after taking powers. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter

lemma rise (w : Many P R) (n : 0< P.natDegree) :
    Top P P.natDegree P.leadingCoeff := by
  refine ⟨rfl,rfl,n,?_⟩
  by_contra! h
  have t := (P.tendsto_atBot_of_leadingCoeff_nonpos (natDegree_pos_iff_degree_pos.mp n) h).comp
    tendsto_natCast_atTop_atTop
  obtain ⟨N,v⟩ := eventually_atTop.mp (t.eventually (eventually_le_atBot 0))
  obtain ⟨k,l,q,r,hp,x,_⟩ := w N
  have a : P.eval (k:ℚ) ≤ 0 := v k l
  have b := hp.first
  rw [x] at a
  exact (show (0:ℚ)< q by positivity).not_ge a

def Compatible (P R : ℚ[X]) : Prop :=
  P.natDegree ≠ R.natDegree ∧
    |P.leadingCoeff|^R.natDegree=|R.leadingCoeff|^P.natDegree

lemma direction (he : Escape) (w : Many P R) (l : 0< P.natDegree)
    (v : 0< R.natDegree) : Compatible P R := by
  have p := rise w l
  have r := rise (switch w) v
  have t := typed he w
  unfold Compatible
  rw [abs_of_pos p.pos,abs_of_pos r.pos]
  rcases lt_trichotomy P.natDegree R.natDegree with d|d|d
  · exact ⟨d.ne,proportional t p r d⟩
  · have b : Top R P.natDegree R.leadingCoeff := by rw [d];exact r
    exact (unequal t p b).elim
  exact ⟨d.ne', (proportional (typed he (switch w)) r p d).symm⟩

#print axioms rise
#print axioms Compatible
#print axioms direction
end
end SigmaAvocet

/- The rational arguments giving integral values lie in a fixed lattice. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter

lemma divisor (l : 0< P.natDegree) : ∃ b : ℚ,b≠0 ∧
    ∀ x : ℚ, ∀ q : ℕ, P.eval x=q → ∃ n : ℤ, x=b*n := by
  obtain ⟨d,h,H,u⟩ := SigmaSora.denominator P
  have v : 0< H.natDegree := by
    rw [←natDegree_map_eq_of_injective SigmaSora.injected]
    unfold Clears at u
    rw [u,natDegree_C_mul (by positivity : (d:ℚ)≠0)]
    exact l
  have w : H.leadingCoeff≠0 := by
    apply leadingCoeff_ne_zero.mpr
    intro e
    simp [e] at v
  have c : (H.leadingCoeff:ℚ)≠0 := by exact_mod_cast w
  refine ⟨(H.leadingCoeff:ℚ)⁻¹, inv_ne_zero c,?_⟩
  intro x q y
  let F := H-C ((d:ℤ)*q)
  have t : F.leadingCoeff=H.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree (by rw [natDegree_C];exact v))
  have e : aeval x F=0 := by
    have z : aeval x H=(d:ℚ)*q := by
      rw [←eval_map_algebraMap]
      change (H.map ψ).eval x=_
      unfold Clears at u
      rw [u,eval_mul,eval_C,y]
    simp [F,z]
  have a := isIntegral_leadingCoeff_smul F x e
  rw [t,Algebra.smul_def] at a
  obtain ⟨n,k⟩ := IsIntegrallyClosed.isIntegral_iff.mp a
  refine ⟨n,?_⟩
  have k' : (n:ℚ)=H.leadingCoeff*x := by simpa using k
  rw [k',inv_mul_cancel_left₀ c]

def dilate (b : ℚ) (P : ℚ[X]) := P.comp (C b * X)

lemma dilate_eval (b x : ℚ) (P : ℚ[X]) : (dilate b P).eval x=P.eval (b*x) := by
  simp [dilate]

lemma dilate_deg (t : b≠0) (P : ℚ[X]) : (dilate b P).natDegree=P.natDegree := by
  rw [dilate,natDegree_comp,natDegree_C_mul_X _ t,mul_one]

lemma dilate_lc (t : b≠0) (P : ℚ[X]) :
    (dilate b P).leadingCoeff=P.leadingCoeff*b^P.natDegree := by
  rw [dilate,leadingCoeff_comp (by rw [natDegree_C_mul_X _ t];decide),leadingCoeff_C_mul_X]

#print axioms divisor
#print axioms dilate
#print axioms dilate_eval
#print axioms dilate_deg
#print axioms dilate_lc
end
end SigmaAvocet

/- Pass from positive integers to arbitrary rational parameters of either sign. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter

lemma cancel_dilate (h : b≠0) (w : Compatible (dilate b P) (dilate b R)) : Compatible P R := by
  unfold Compatible at *
  rw [dilate_deg h,dilate_deg h,dilate_lc h,dilate_lc h,abs_mul,abs_mul,mul_pow,
    mul_pow,abs_pow,abs_pow,←pow_mul,←pow_mul,mul_comm P.natDegree R.natDegree] at w
  exact ⟨w.1,mul_right_cancel₀ (pow_ne_zero _ (abs_ne_zero.mpr h)) w.2⟩

#print axioms cancel_dilate
end
end SigmaAvocet

/- The two nonreal orders contribute residue fields of degree divisible by two or four. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}

lemma inside (z : ℂ) (P : ℚ[X]) : aeval z P ∈ ℚ⟮z⟯ := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self ℚ z) _)

lemma field_degree (i : Irreducible F) (r : aeval z F=0)
    (g : Irreducible G) (s : aeval (aeval z P) G=0) : G.natDegree ∣ F.natDegree := by
  have a : IsAlgebraic ℚ z := ⟨F,i.ne_zero,r⟩
  have b : IsAlgebraic ℚ (aeval z P) := ⟨G,g.ne_zero,s⟩
  have e := finrank_bot_mul_relfinrank (adjoin_simple_le_iff.mpr (inside z P))
  rw [adjoin.finrank b.isIntegral,adjoin.finrank a.isIntegral,
    ←minpoly.eq_of_irreducible i r,←minpoly.eq_of_irreducible g s,
    natDegree_mul i.ne_zero (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr i.ne_zero))),
    natDegree_mul g.ne_zero (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr g.ne_zero))),
    natDegree_C,natDegree_C,add_zero,add_zero] at e
  exact dvd_of_mul_right_eq _ e

lemma period (i : Irreducible F) (r : aeval z F=0) (k : ℕ)
    (h : aeval z P ^ 2^k= -1) : 2^k ∣ F.natDegree := by
  have y : cyclotomic (2^(k+1)) ℚ=X^(2^k)+1 := by
    rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
    simp [Finset.sum_range_succ,add_comm]
  have e := cyclotomic.irreducible_rat (show 0<2^(k+1) by positivity)
  rw [y] at e
  have t := field_degree (P:=P) i r e (by rw [map_add,map_pow,aeval_X,map_one,h,neg_add_cancel])
  rwa [natDegree_add_eq_left_of_natDegree_lt (by simp),natDegree_X_pow] at t

#print axioms inside
#print axioms field_degree
#print axioms period
end
end SigmaAvocet

/- Compute the squared rational resultant by taking the product with its conjugate. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}
local notation "τ" => starRingEnd ℂ

lemma squared (f : F≠0) (g : ∀ z : ℂ,aeval z F=0 →
    aeval z J * τ (aeval z J)=ι a) : (value F J)^2=a^F.natDegree := by
  have v : ∀ b : ℚ,τ (ι b)=ι b := by intro b;simp
  have e := product f J
  have t := congrArg (starRingEnd ℂ) e
  rw [v,map_multiset_prod,Multiset.map_map] at t
  have b : (F.map ι).roots.map (fun z => aeval z J * τ (aeval z J)) =
      (F.map ι).roots.map (Function.const ℂ (ι a)) := by
    apply Multiset.map_congr rfl
    intro z h
    exact g z (root f h)
  apply (RingHom.injective ι)
  rw [sq,map_mul,map_pow]
  nth_rw 1 [e]
  rw [t,←Multiset.prod_map_mul]
  simp only [Function.comp_apply]
  rw [b,Multiset.map_const,Multiset.prod_replicate,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_map_eq_of_injective
      (RingHom.injective ι)]

lemma imaginary (z : ℂ) (e : z^4= -1) :
    (z+z^3-1)*τ (z+z^3-1)=3 := by
  have u : z^8=1 := by rw [show (8:ℕ)=4*2 by decide,pow_mul,e];norm_num
  have v := Complex.norm_eq_one_of_pow_eq_one u (by decide)
  have j := Complex.mul_conj z
  rw [←Complex.sq_norm,v] at j
  have l : τ z= -z^3 := by
    apply mul_left_cancel₀ (show z≠0 by intro t;simp [t] at u)
    rw [j,mul_neg,←pow_succ',e];norm_num
  rw [map_sub,map_add,map_pow,map_one,l]
  linear_combination (-z^8-z^6+z^5+z^4-z-2)*e

#print axioms squared
#print axioms imaginary
end
end SigmaAvocet

/- At common unit-circle inputs, taking conjugates recovers the missing product relation. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}
local notation "τ" => starRingEnd ℂ

def Torsion (F P R : ℚ[X]) := ∀ z : ℂ,aeval z F=0 →
  aeval z P ^ 8=1 ∧ aeval z P≠1 ∧ aeval z R=aeval z P^3

lemma circle (h : z^8=1) : z*τ z=1 := by
  rw [Complex.mul_conj,←Complex.sq_norm,Complex.norm_eq_one_of_pow_eq_one h (by decide)]
  norm_num

lemma trace (h : z^8=1) : z^2 * τ (z^2+z+1)=z^2+z+1 := by
  rw [map_add,map_add,map_pow,map_one]
  linear_combination (z*τ z+z+1)*circle h

lemma at_root {x y : ℂ} (p : x^8=1) (r : y^8=1)
    (e : (x+1)*y^2+(x^2+x+1)*(y+1)=0) : x≠1 ∧ y=x^3 := by
  have t : (x^2+x+1)*(y^2+y+1)=x^2*y^2 := by linear_combination e
  have a : (x^2+x+1)*(y^2+y+1)=1 := by
    rw [←trace p,←trace r,mul_mul_mul_comm,←map_mul,t,map_mul,map_pow,map_pow,
      mul_mul_mul_comm,←mul_pow,←mul_pow,circle p,circle r]
    norm_num
  have u := SigmaSora.flip (t.symm.trans a) a
  refine ⟨?_,u⟩
  intro f
  rw [u,f] at e
  norm_num at e

lemma torsion (he : Escape) (w : Many P R) : Torsion (gap P R) P R := by
  obtain ⟨k,u⟩ := power he w
  obtain ⟨d,r⟩ := power he (switch w)
  rw [show gap R P=gap P R by unfold gap;ring] at r
  intro z t
  have x := map_dvd (aeval z) u
  have y := map_dvd (aeval z) r
  rw [t,zero_dvd_iff,map_pow,map_sub,map_one,map_pow] at x y
  have i := sub_eq_zero.mp (eq_zero_of_pow_eq_zero x)
  have j := sub_eq_zero.mp (eq_zero_of_pow_eq_zero y)
  refine ⟨i,at_root i j ?_⟩
  simpa only [gap,map_add,map_mul,map_pow,map_one] using t

#print axioms Torsion
#print axioms circle
#print axioms trace
#print axioms at_root
#print axioms torsion
end
end SigmaAvocet

/- Each irreducible component has just one of the orders two, four and eight. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}
local notation "τ" => starRingEnd ℂ

lemma transport (i : Irreducible F) (u : aeval z F=0)
    (e : aeval z P ^ k= -1) {x : ℂ} (t : aeval x F=0) :
    aeval x P ^ k= -1 := by
  have h := minpoly.dvd ℚ z (p:=P^k+1) (by rw [map_add,map_pow,map_one,e,neg_add_cancel])
  rw [←minpoly.eq_of_irreducible i u] at h
  have v := map_dvd (aeval x) h
  rw [map_mul,t,zero_mul,zero_dvd_iff,map_add,map_pow,map_one] at v
  exact eq_neg_of_add_eq_zero_left v

lemma cases_of_eighth (e : z^8=1) (g : z≠1) : z= -1 ∨ z^2= -1 ∨ z^4= -1 := by
  have h : (z-1)*(z+1)*(z^2+1)*(z^4+1)=0 := by linear_combination e
  simp only [mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg,g,false_or] at h
  tauto

def Charge (F J : ℚ[X]) : Prop :=
  ∃ a b c : ℕ, F.natDegree=a+2*b+4*c ∧
    (value F J)^2=3^(2*a+4*c)

lemma piece (i : Irreducible F) (w : Torsion F P R) :
    Charge F (sumShift P R) := by
  obtain ⟨z,u⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ F (degree_pos_of_irreducible i).ne'
  obtain ⟨e,g,_⟩ := w z u
  rcases cases_of_eighth e g with h|h|h
  · refine ⟨F.natDegree,0,0,by simp,?_⟩
    rw [mul_zero,add_zero,pow_mul]
    apply squared i.ne_zero
    intro x t
    have b := transport (P:=P) (k:=1) i u (by rw [pow_one,h]) t
    rw [pow_one] at b
    simp only [sumShift,map_sub,map_add,map_one,(w x t).2.2,b]
    norm_num
  · obtain ⟨m,j⟩ := period (P:=P) i u 1 h
    refine ⟨0,m,0,by omega,?_⟩
    simp only [mul_zero,add_zero,pow_zero]
    rw [←one_pow F.natDegree]
    apply squared i.ne_zero
    intro x t
    have b := transport i u h t
    simp only [sumShift,map_sub,map_add,map_one,(w x t).2.2,pow_succ _ 2,b]
    norm_num
  obtain ⟨m,j⟩ := period (P:=P) i u 2 h
  refine ⟨0,0,m,by omega,?_⟩
  rw [mul_zero,zero_add,show 4*m=F.natDegree from j.symm]
  apply squared i.ne_zero
  intro x t
  rw [sumShift,map_sub,map_add,map_one,(w x t).2.2,imaginary _ (transport i u h t),map_ofNat]

#print axioms transport
#print axioms cases_of_eighth
#print axioms Charge
#print axioms piece
end
end SigmaAvocet

/- Sum degrees and exponents without losing the divisibility by four in the eighth-root case. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}
local notation "τ" => starRingEnd ℂ

lemma add_value (f : F≠0) (g : G≠0) (J : ℚ[X]) :
    value (F*G) J = value F J * value G J := by
  rw [value,value,value,natDegree_mul f g,leadingCoeff_mul,mul_pow,
    resultant_mul_left _ _ _ _ le_rfl,div_mul_div_comm]

lemma add_charge (f : F≠0) (g : G≠0) (s : Charge F J) (t : Charge G J) :
    Charge (F*G) J := by
  obtain ⟨a,b,c,i,j⟩ := s
  obtain ⟨x,y,z,k,l⟩ := t
  refine ⟨a+x,b+y,c+z,by rw [natDegree_mul f g];omega,?_⟩
  rw [add_value f g,mul_pow,j,l,←pow_add]
  congr 1
  omega

lemma constant_value (f : IsUnit F) (J : ℚ[X]) : value F J=1 := by
  apply (RingHom.injective ι)
  have u : (F.map ι).roots.card=0 := by
    rw [←(IsAlgClosed.splits _).natDegree_eq_card_roots,
      natDegree_map_eq_of_injective (RingHom.injective ι),natDegree_eq_zero_of_isUnit f]
  rw [product f.ne_zero,Multiset.card_eq_zero.mp u]
  simp

theorem full (f : F≠0) (w : Torsion F P R) : Charge F (sumShift P R) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => contradiction
  | unit F h =>
    exact ⟨0,0,0,by simp [natDegree_eq_zero_of_isUnit h],by simp [constant_value h]⟩
  | mul F G f₀ i ih =>
    refine add_charge i.ne_zero f₀ (piece i ?_) (ih f₀ ?_)
    · intro x h
      exact w x (by rw [map_mul,h,zero_mul])
    intro x h
    exact w x (by rw [map_mul,h,mul_zero])

#print axioms add_value
#print axioms add_charge
#print axioms constant_value
#print axioms full
end
end SigmaAvocet

/- The two degrees have the same parity, so distinct degrees differ by at least two. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
open IntermediateField
variable {z : ℂ}
local notation "τ" => starRingEnd ℂ

lemma parity_step (w : Tame P R) (y : Torsion (gap P R) P R)
    (p : Top P m a) (r : Top R n b) (d : m< n) : m%2=n%2 := by
  have h : Top (P+R) n b := by rw [add_comm];exact r.inc (p.deg.trans_lt d)
  obtain ⟨_,_,g⟩ := outer p r h
  have i := (constraint w p r h).2
  have l := proportional w p r d
  have e : |value (gap P R) (sumShift P R)|=3^n := by
    apply mul_right_cancel₀ (pow_ne_zero n (mul_pos r.pos (mul_pos p.pos r.pos)).ne')
    rw [i,mul_pow,mul_pow,l,pow_add,pow_add]
    ring
  obtain ⟨x,z,k,s,t⟩ := full g.ne y
  rw [g.deg] at s
  rw [←sq_abs,e,←pow_mul] at t
  have u := (pow_right_strictMono₀ (by norm_num : (1:ℚ)<3)).injective t
  omega

def Possible (P R : ℚ[X]) : Prop :=
  Compatible P R ∧ P.natDegree%2=R.natDegree%2

lemma necessary (he : Escape) (w : Many P R) (l : 0< P.natDegree)
    (v : 0< R.natDegree) : Possible P R := by
  have h := direction he w l v
  refine ⟨h,?_⟩
  have p := rise w l
  have r := rise (switch w) v
  rcases lt_or_gt_of_ne h.1 with d|d
  · exact parity_step (typed he w) (torsion he w) p r d
  have a := switch w
  exact (parity_step (typed he a) (torsion he a) r p d).symm

#print axioms parity_step
#print axioms Possible
#print axioms necessary
end
end SigmaAvocet

/- The parity test holds for rational parameters of arbitrary sign. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter

theorem stop_nat (he : Escape) (l : 0< P.natDegree) (v : 0< R.natDegree)
    (h : ¬Possible P R) :
    ∃ N : ℕ,∀ t≥ N,∀ q r : ℕ,Pair q r → P.eval (t:ℚ)=q → R.eval (t:ℚ)≠r := by
  by_contra! f
  apply h (necessary he _ l v)
  intro N
  obtain ⟨t,d,q,r,g,x,y⟩ := f N
  exact ⟨t,d,q,r,g,x,y⟩

lemma on_line (he : Escape) (l : 0< P.natDegree) (v : 0< R.natDegree)
    (h : ¬Possible P R) (c : b≠0) :
    ∃ N : ℕ,∀ t≥ N,∀ q r : ℕ,Pair q r → P.eval (b*t)=q → R.eval (b*t)≠r := by
  have z := stop_nat he (P:=dilate b P) (R:=dilate b R) (by rw [dilate_deg c];exact l)
    (by rw [dilate_deg c];exact v) (fun w => h ⟨cancel_dilate c w.1,by simpa only [dilate_deg c] using w.2⟩)
  simpa only [dilate_eval] using z

theorem finite (he : Escape) (l : 0< P.natDegree) (v : 0< R.natDegree)
    (h : ¬Possible P R) :
    ∃ S : Finset ℚ,∀ x : ℚ,∀ q r : ℕ,Pair q r → P.eval x=q → R.eval x=r → x ∈ S := by
  obtain ⟨b,c,e⟩ := divisor l
  obtain ⟨M,y⟩ := on_line he l v h c
  obtain ⟨N,z⟩ := on_line he l v h (neg_ne_zero.mpr c)
  refine ⟨((Finset.range M).image (fun t : ℕ => b*t)) ∪
    ((Finset.range N).image (fun t : ℕ => -b*t)),?_⟩
  intro x q r w p a
  obtain ⟨n,rfl⟩ := e x q p
  apply Finset.mem_union.mpr
  rcases le_total 0 n with hn|hn
  · left
    rw [← Int.toNat_of_nonneg hn] at p a ⊢
    simp only [Int.cast_natCast] at p a ⊢
    exact Finset.mem_image.mpr ⟨n.toNat,Finset.mem_range.mpr
      (lt_of_not_ge fun u => y _ u q r w p a),rfl⟩
  right
  have t : b*(n:ℚ)= -b*(-n).toNat := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul_neg]
  rw [t] at p a ⊢
  exact Finset.mem_image.mpr ⟨(-n).toNat,Finset.mem_range.mpr
    (lt_of_not_ge fun u => z _ u q r w p a),rfl⟩

#print axioms stop_nat
#print axioms on_line
#print axioms finite
end
end SigmaAvocet

/- Exclude constant and linear projections, and return an obstruction for the pair itself. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter

def Large (P R : ℚ[X]) : Prop :=
  ∀ N : ℕ,∃ q r : ℕ, N≤ q ∧ N≤ r ∧ Pair q r ∧ ∃ x : ℚ,P.eval x=q ∧ R.eval x=r

lemma flip (h : Pair q r) : Pair r q := by
  refine ⟨h.last,h.first,h.rel.symm,?_⟩
  intro p pr u
  rw [mul_comm]
  apply h.ok p pr
  rw [show SigmaSora.gap q r=SigmaSora.gap r q by unfold SigmaSora.gap;ring]
  exact u

lemma other (h : Large P R) : Large R P := by
  intro N
  obtain ⟨q,r,a,b,i,x,y,z⟩ := h N
  exact ⟨r,q,b,a,flip i,x,z,y⟩

lemma nonlinear (he : Escape) (h : Large P R) : 2≤ P.natDegree := by
  by_contra! v
  have y (x : ℚ) : P.eval x=P.coeff 1*x+P.coeff 0 := by
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one (show P.natDegree≤1 by omega)]
    simp
  by_cases e : P.coeff 1=0
  · obtain ⟨N,g⟩ := exists_nat_gt (P.coeff 0)
    obtain ⟨q,r,a,_,_,x,z,_⟩ := h N
    rw [y,e,zero_mul,zero_add] at z
    exact (g.trans_le (by exact_mod_cast a : (N:ℚ)≤ q)).ne z
  let T := C (P.coeff 1)⁻¹*(X-C (P.coeff 0))
  obtain ⟨ε,l,u⟩ := SigmaSora.separated_poly he (R.comp T)
  obtain ⟨N,f⟩ := eventually_atTop.mp u
  obtain ⟨q,r,a,_,w,x,z,j⟩ := h N
  have i := f q a r w
  have g : T.eval (q:ℚ)=x := by
    rw [←z,y]
    simp [T,e]
  rw [eval_comp,g,j,sub_self,abs_zero] at i
  exact l.not_ge i

theorem restricted (he : Escape) (h : Large P R) :
    2≤ P.natDegree ∧ 2≤ R.natDegree ∧ Possible P R := by
  have k := nonlinear he h
  have l := nonlinear he (other h)
  refine ⟨k,l,?_⟩
  by_contra t
  obtain ⟨S,w⟩ := finite he (by omega) (by omega) t
  obtain ⟨B,y⟩ := (S.finite_toSet.image (fun x => P.eval x)).bddAbove
  obtain ⟨N,j⟩ := exists_nat_gt B
  obtain ⟨q,r,a,_,u,x,z,g⟩ := h N
  exact (j.trans_le (by exact_mod_cast a : (N:ℚ)≤ q)).not_ge (y ⟨x,w x q r u z g,z⟩)

#print axioms Large
#print axioms flip
#print axioms other
#print axioms nonlinear
#print axioms restricted
end
end SigmaAvocet

/- A fixed lattice gives a uniform gap even if the second projection is only approximated. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
variable {A B : ℚ[X]} {ε : ℚ}

def Allowed (P R : ℚ[X]) : Prop :=
  2≤ P.natDegree ∧ 2≤ R.natDegree ∧ Possible P R

lemma bound (he : Escape) (h : ¬Allowed P R) :
    ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r → ∀ x : ℚ,P.eval x=q → R.eval x≠r := by
  by_contra! t
  exact h (restricted he t)

lemma apart (he : Escape) (h : ¬Allowed P R) (b : ℚ) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ t : ℕ,P.eval (b*t)=q → ε ≤ |R.eval (b*t)-r| := by
  obtain ⟨N,u⟩ := bound he h
  obtain ⟨d,g,H,k⟩ := SigmaSora.denominator (dilate b R)
  refine ⟨1/d,by positivity,N,?_⟩
  intro q r l m s t v
  have a := k.eval t
  rw [dilate_eval] at a
  have i : H.eval (t:ℤ) - (d:ℤ)*r≠0 := by
    intro y
    have e : (d:ℚ)*R.eval (b*t)=(d:ℚ)*r :=
      a.symm.trans (by exact_mod_cast sub_eq_zero.mp y)
    exact u q r l m s (b*t) v (mul_left_cancel₀ (by positivity) e)
  have j : 1 ≤ |(d:ℚ)*(R.eval (b*t)-r)| := by
    rw [mul_sub,←a]
    exact_mod_cast Int.one_le_abs i
  rwa [div_le_iff₀ (by positivity),mul_comm,←abs_of_pos (show 0<(d:ℚ) by positivity),←abs_mul]

lemma error (j : A≠0) (B : ℚ[X]) (c : b≠0) (u : 0<ε) :
    ∃ n : ℕ,∀ t≥ n,A.eval (b*t)≠0 ∧ |(B%A).eval (b*t)/A.eval (b*t)| < ε := by
  have d (W : ℚ[X]) : (dilate b W).degree=W.degree := by
    rw [dilate,degree_comp (by rw [degree_C_mul_X c];decide),degree_C_mul_X c,mul_one]
  have k : dilate b A≠0 := by
    intro v
    have r := d A
    rw [v,degree_zero] at r
    exact j (degree_eq_bot.mp r.symm)
  have t := (dilate b (B%A)).div_tendsto_atTop_zero_of_degree_lt (dilate b A)
    (by rw [d,d];exact degree_mod_lt B j)
  have h : ∀ᶠ x : ℚ in atTop,|(dilate b (B%A)).eval x/(dilate b A).eval x| < ε := by
    simpa using t.abs.eventually_lt_const (show |(0:ℚ)| < ε by simpa)
  apply eventually_atTop.mp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      ((dilate b A).eventually_atTop_not_isRoot k),tendsto_natCast_atTop_atTop.eventually h]
    with t i l
  simpa only [IsRoot.def,dilate_eval] using And.intro i l

#print axioms Allowed
#print axioms bound
#print axioms apart
#print axioms error
end
end SigmaAvocet

/- Separation on both halves of the lattice and for every rational parameter. -/

namespace SigmaAvocet
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V : ℚ[X]} {m n d k : ℕ} {a b h : ℚ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaSora (Pair Clears Escape Detected Covers)
variable {H K : ℤ[X]} {e f p q r t : ℕ}
local notation "ψ" => Int.castRingHom ℚ
open Filter
variable {A B : ℚ[X]} {ε : ℚ}

lemma onward (P : ℚ[X]) (b : ℚ) (n : ℕ) :
    ∃ K : ℕ,∀ q : ℕ,K≤ q → ∀ t : ℕ,P.eval (b*t)=q → n≤ t := by
  obtain ⟨u,h⟩ := ((Finset.range n).finite_toSet.image (fun t : ℕ => P.eval (b*t))).bddAbove
  obtain ⟨K,g⟩ := exists_nat_gt u
  refine ⟨K,?_⟩
  intro q i t z
  by_contra! v
  exact (g.trans_le (by exact_mod_cast i : (K:ℚ)≤ q)).not_ge (h ⟨t,Finset.mem_range.mpr v,z⟩)

lemma along (he : Escape) (j : A≠0) (h : ¬Allowed P (B/A)) (c : b≠0) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ t : ℕ,P.eval (b*t)=q → ε ≤ |B.eval (b*t)/A.eval (b*t)-r| := by
  obtain ⟨e,g,M,v⟩ := apart he h b
  obtain ⟨m,u⟩ := error j B c (half_pos g)
  obtain ⟨K,f⟩ := onward P b m
  refine ⟨e/2,half_pos g,K+M,?_⟩
  intro q r l i a t y
  obtain ⟨x,s⟩ := u t (f q (by omega) t y)
  have z := v q r (by omega) (by omega) a t y
  have w := congrArg (eval (b*t)) (EuclideanDomain.div_add_mod B A)
  rw [eval_add,eval_mul] at w
  have d : (B/A).eval (b*t)-r =
      B.eval (b*t)/A.eval (b*t)-r - (B%A).eval (b*t)/A.eval (b*t) := by
    rw [←w,add_div,mul_div_cancel_left₀ _ x]
    ring
  rw [d] at z
  linarith [z.trans (abs_sub _ _)]

theorem separated (he : Escape) (j : A≠0) (h : ¬Allowed P (B/A)) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ x : ℚ,P.eval x=q → ε ≤ |B.eval x/A.eval x-r| := by
  by_cases z : P.natDegree=0
  · obtain ⟨N,w⟩ := exists_nat_gt (P.coeff 0)
    refine ⟨1,by decide,N,?_⟩
    intro q r l _ _ x v
    rw [eq_C_of_natDegree_eq_zero z,eval_C] at v
    exact ((w.trans_le (by exact_mod_cast l : (N:ℚ)≤ q)).ne v).elim
  obtain ⟨b,c,t⟩ := divisor (Nat.pos_of_ne_zero z)
  obtain ⟨e,g,K,u⟩ := along he j h c
  obtain ⟨d,y,M,v⟩ := along he j h (neg_ne_zero.mpr c)
  refine ⟨min e d,lt_min g y,K+M,?_⟩
  intro q r l i a x p
  obtain ⟨n,rfl⟩ := t _ _ p
  rcases le_total 0 n with s|s
  · rw [← Int.toNat_of_nonneg s] at p ⊢
    simp only [Int.cast_natCast] at p ⊢
    exact (min_le_left _ _).trans (u q r (by omega) (by omega) a _ p)
  have z₁ : b*(n:ℚ)= -b*(-n).toNat := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul_neg]
  rw [z₁] at p ⊢
  exact (min_le_right _ _).trans (v q r (by omega) (by omega) a _ p)

#print axioms onward
#print axioms along
#print axioms separated
end
end SigmaAvocet
