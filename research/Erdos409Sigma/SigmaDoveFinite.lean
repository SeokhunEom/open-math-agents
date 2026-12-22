import SigmaDoveStructure

/-! Integral descent for square divisors and explicit low-degree Bezout certificates modulo eleven. -/

/- Replace a large square factor by a primitive square divisor over the integers. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => Int.castRingHom ℚ
local notation "κ" => Int.castRingHom (ZMod 11)
variable {A B F G H P Q U V W : ℤ[X]} {S T E : ℚ[X]} {d n k : ℕ} {c : ℤ}

lemma lift_factor (S : ℚ[X]) :
    ∃ W : ℤ[X], W.IsPrimitive ∧ W.natDegree=S.natDegree ∧ W.map ι ∣ S := by
  obtain ⟨d,v,B,u⟩ := SigmaSora.denominator S
  have w : (d:ℚ)≠0 := by exact_mod_cast v.ne'
  unfold SigmaSora.Clears at u
  refine ⟨B.primPart,B.isPrimitive_primPart,?_,?_⟩
  · rw [natDegree_primPart,←natDegree_map_eq_of_injective SigmaSora.injected B,u,natDegree_C_mul w]
  · have t := Polynomial.map_dvd ι B.primPart_dvd
    rw [u] at t
    have c : IsUnit (C (d:ℚ)) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr w)
    exact t.trans (by simpa only [one_mul] using mul_dvd_mul (c.dvd : C (d:ℚ)∣1) (dvd_refl S))

theorem integral (h : Thin (H.map ι)) (v : H≠0) :
    ∃ W Q : ℤ[X], W.IsPrimitive ∧ Q.natDegree≤2 ∧ H=Q*W^2 := by
  obtain ⟨A,B,b,g⟩ := h
  obtain ⟨W,w,l,d⟩ := lift_factor B
  have u : (W^2).IsPrimitive := by rw [sq];exact w.mul w
  have t : W^2 ∣ H := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ u).mpr
    rw [Polynomial.map_pow,g]
    exact (pow_dvd_pow_of_dvd d _).trans (dvd_mul_left _ _)
  obtain ⟨Q,q⟩ := t
  refine ⟨W,Q,w,?_,q.trans (mul_comm ..)⟩
  have i : H.map ι≠0 := (Polynomial.map_ne_zero_iff SigmaSora.injected).mpr v
  have r := mul_ne_zero_iff.mp (show A*B^2≠0 from g ▸ i)
  have s := mul_ne_zero_iff.mp (show W^2*Q≠0 from q ▸ v)
  have z := congrArg natDegree g
  rw [natDegree_map_eq_of_injective SigmaSora.injected,natDegree_mul r.1 r.2,natDegree_pow,
    q,natDegree_mul s.1 s.2,natDegree_pow,l] at z
  omega

scoped instance primeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem reduce (h : Thin (H.map ι)) : Thin (H.map κ) := by
  by_cases t : H=0
  · rw [t,Polynomial.map_zero];exact thin_zero
  obtain ⟨W,Q,_,v,u⟩ := integral h t
  exact ⟨Q.map κ,W.map κ,natDegree_map_le.trans v,by rw [u,Polynomial.map_mul,Polynomial.map_pow]⟩

#print axioms lift_factor
#print axioms integral
#print axioms reduce
end
end SigmaDove

/- A nonzero low-degree combination of a polynomial and its derivative obstructs a large square divisor. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {H Q W V U : K[X]}

lemma Thin.scalar (h : Thin H) (t : K) : Thin (C t*H) := by
  obtain ⟨Q,W,u,e⟩ := h
  exact ⟨C t*Q,W,(natDegree_C_mul_le ..).trans u,by rw [e,mul_assoc]⟩

lemma square_factor {R : Type} [CommRing R] (Q W : R[X]) :
    W ∣ derivative (Q*W^2) := by
  rw [derivative_mul,derivative_sq]
  exact ⟨derivative Q*W+Q*C 2*derivative W,by ring⟩

lemma divisor_bound (e : H=Q*W^2) (h : H≠0) (v : Q.natDegree≤2) :
    H.natDegree≤2+2*W.natDegree := by
  subst H
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp h
  rw [natDegree_mul a b,natDegree_pow]
  omega

theorem exclude (A B : K[X]) (h : H≠0)
    (q : A*H+B*derivative H≠0)
    (v : 2+2*(A*H+B*derivative H).natDegree< H.natDegree) : ¬Thin H := by
  rintro ⟨Q,W,s,e⟩
  have d : W ∣ A*H+B*derivative H := by
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self W (by decide)) _) _)
      (dvd_mul_of_dvd_right (square_factor Q W) _)
  have := natDegree_le_of_dvd d q
  have := divisor_bound e h s
  omega

#print axioms Thin.scalar
#print axioms square_factor
#print axioms divisor_bound
#print axioms exclude
end
end SigmaDove

/- A small checked coefficient-list language for verification in the field of eleven elements. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

def decode : List ℤ → 𝔽[X]
  | [] => 0
  | t::a => C (t:𝔽)+X*decode a

def plus : List ℤ → List ℤ → List ℤ
  | [],b => b
  | a,[] => a
  | u::a,v::b => (u+v)::plus a b

def times : List ℤ → List ℤ → List ℤ
  | [],_ => []
  | u::a,b => plus (b.map (u*·)) (0::times a b)

def weight : ℤ → List ℤ → List ℤ
  | _,[] => []
  | i,u::a => i*u::weight (i+1) a

def diff (a : List ℤ) := weight 1 a.tail

lemma plus_ok (a b : List ℤ) : decode (plus a b)=decode a+decode b := by
  induction a generalizing b with
  | nil => simp [plus,decode]
  | cons u a ih =>
    cases b with
    | nil => simp [plus,decode]
    | cons v b =>
      rw [plus,decode,ih,decode,decode,Int.cast_add,map_add]
      ring

lemma scalar_ok (u : ℤ) (a : List ℤ) : decode (a.map (u*·))=C (u:𝔽)*decode a := by
  induction a with
  | nil => simp [decode]
  | cons v a ih =>
    rw [List.map_cons,decode,ih,decode,Int.cast_mul,map_mul]
    ring

lemma times_ok (a b : List ℤ) : decode (times a b)=decode a*decode b := by
  induction a with
  | nil => simp [times,decode]
  | cons u a ih =>
    rw [times,plus_ok,scalar_ok,decode,ih,decode,Int.cast_zero,map_zero]
    ring

lemma weight_ok (i : ℤ) (a : List ℤ) :
    decode (weight i a)=C (i:𝔽)*decode a+X*derivative (decode a) := by
  induction a generalizing i with
  | nil => simp [decode,weight]
  | cons u a ih =>
    rw [weight,decode,ih,decode,derivative_add,derivative_C,derivative_mul,derivative_X,
      Int.cast_add,Int.cast_one,Int.cast_mul,map_add,map_one,map_mul]
    ring

lemma diff_ok (a : List ℤ) : decode (diff a)=derivative (decode a) := by
  cases a <;> simp [diff,decode,weight_ok,derivative_mul]

#print axioms decode
#print axioms plus
#print axioms times
#print axioms weight
#print axioms diff
#print axioms plus_ok
#print axioms scalar_ok
#print axioms times_ok
#print axioms weight_ok
#print axioms diff_ok
end
end SigmaDove

/- A checked degree cutoff and a soundness theorem for each finite certificate. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

def below : ℕ → List ℤ → Bool
  | _,[] => true
  | 0,t::a => (t%11==0) && below 0 a
  | k+1,_::a => below k a

lemma below_zero (a : List ℤ) : below 0 a=true ↔ decode a=0 := by
  induction a with
  | nil => simp [below,decode]
  | cons t a ih =>
    have tip : (11:ℤ)∣t ↔ (t:𝔽)=0 := by
      simpa only [Nat.cast_ofNat] using (ZMod.intCast_zmod_eq_zero_iff_dvd t 11).symm
    rw [below,Bool.and_eq_true,beq_iff_eq,ih,decode,←Int.dvd_iff_emod_eq_zero,tip]
    constructor
    · rintro ⟨p,q⟩
      rw [p,q,map_zero,mul_zero,zero_add]
    · intro h
      have p : (t:𝔽)=0 := by simpa using congrArg (eval (0:𝔽)) h
      rw [p,map_zero,zero_add] at h
      exact ⟨p,(mul_eq_zero.mp h).resolve_left X_ne_zero⟩

lemma below_spec (k : ℕ) (a : List ℤ) :
    below k a=true ↔ decode a=0 ∨ (decode a).natDegree< k := by
  induction k generalizing a with
  | zero => simp [below_zero]
  | succ k ih =>
    cases a with
    | nil => simp [below,decode]
    | cons t a =>
      rw [below,ih,decode,add_comm,natDegree_add_C]
      by_cases h : decode a=0
      · simp [h]
      have g := natDegree_X_mul h
      have e : X*decode a+C (t:𝔽)≠0 := by
        intro u
        have f := congrArg natDegree u
        rw [natDegree_add_C,natDegree_zero] at f
        omega
      simp only [g,e,h,false_or,Nat.add_lt_add_iff_right]

def combination (a u v : List ℤ) := plus (times u a) (times v (diff a))

def good (k : ℕ) (a u v : List ℤ) :=
  !below (2*k+1) a && below k (combination a u v) && !below 0 (combination a u v)

theorem sound (e : good k a u v=true) : ¬Thin (decode a) := by
  simp only [good,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
    below_spec,combination,plus_ok,times_ok,diff_ok] at e
  obtain ⟨⟨p,q⟩,r⟩ := e
  have j := not_or.mp p
  have h := (not_or.mp r).1
  have l := q.resolve_left h
  exact exclude _ _ j.1 h (by omega)

#print axioms below
#print axioms below_zero
#print axioms below_spec
#print axioms combination
#print axioms good
#print axioms sound
end
end SigmaDove

/- Expanded discriminant when both cyclotomic exponents equal two. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

def left5 (b : ℤ) : List ℤ :=
  [-3*b^4+16*b^3-20*b^2-12*b-4,
   -12*b^4+50*b^3-66*b^2+48*b+12,
   -20*b^4+82*b^3-123*b^2+30*b-51,
   -18*b^4+82*b^3-100*b^2+102*b+28,
   -8*b^4+46*b^3-69*b^2-24*b-78,
   14*b^3-12*b^2+48*b+66,
   b^4+2*b^3-29*b^2-30*b-85,
   8*b^3-18*b^2+72*b+54,
   4*b^3-18*b^2-18*b-81,
   54,
   -27]

lemma left5_ok (b : ℤ) : decode (left5 b)=test5 0 (C (b:𝔽)) 1 X := by
  simp only [left5,decode,test5,quartic,coefficient,constant,shift,factorU,map_intCast]
  push_cast
  ring

#print axioms left5
#print axioms left5_ok
end
end SigmaDove

/- Coefficient expansions for the finite and exceptional cases. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

def mid5 (b : ℤ) : List ℤ :=
  [-3*b^4-4*b^3-20*b^2+4*b,
   -12*b^4-6*b^3-18*b^2+80*b-8,
   -20*b^4+18*b^3+21*b^2+78*b-75,
   -18*b^4+42*b^3-4*b^2-2*b-52,
   -8*b^4+42*b^3-41*b^2+56*b-10,
   30*b^3-48*b^2+88*b-86,
   b^4+14*b^3-41*b^2+66*b-69,
   12*b^3-2*b^2+52*b-42,
   4*b^3-14*b^2+6*b-57,
   36*b-22,
   -27]

lemma mid5_ok (b : ℤ) : decode (mid5 b)=test5 1 (C (b:𝔽)) 1 X := by
  simp only [mid5,decode,test5,quartic,coefficient,constant,shift,factorU,map_intCast]
  push_cast
  ring

def right5 (b : ℤ) : List ℤ :=
  [-3*b^4-32*b^3-116*b^2-172*b-116,
   -12*b^4-110*b^3-354*b^2-560*b-484,
   -20*b^4-142*b^3-403*b^2-818*b-947,
   -18*b^4-78*b^3-188*b^2-706*b-940,
   -8*b^4+22*b^3+83*b^2-216*b-70,
   62*b^3+148*b^2+272*b+994,
   b^4+34*b^3+83*b^2+530*b+1339,
   16*b^3+62*b^2+440*b+894,
   4*b^3-2*b^2+150*b+351,
   72*b+94,
   -27]

lemma right5_ok (b : ℤ) : decode (right5 b)=test5 2 (C (b:𝔽)) 1 X := by
  simp only [right5,decode,test5,quartic,coefficient,constant,shift,factorU,map_intCast]
  push_cast
  ring

def either9 (b c : ℤ) : List ℤ :=
  [-3*c^2+14*c-27,
   -6*b*c+14*b-12*c^2+42*c-54,
   -3*b^2-24*b*c+42*b-20*c^2+66*c-81,
   -12*b^2-40*b*c+66*b-18*c^2+92*c-108,
   -20*b^2-36*b*c+92*b-8*c^2+120*c-135,
   -18*b^2-16*b*c+120*b+120*c-162,
   -8*b^2+120*b+c^2+80*c-189,
   2*b*c+80*b+36*c-216,
   b^2+36*b+18*c-189,
   18*b+22*c-162,
   22*b+18*c-135,
   18*b+12*c-108,
   12*b+4*c-81,
   4*b-54,
   -27]

lemma either9_ok (b c : ℤ) : decode (either9 b c)=test9 (C (b:𝔽)*X+C (c:𝔽)) 1 X := by
  simp only [either9,decode,test9,linear9,square9,beta,psi,factorU,map_intCast]
  push_cast
  ring

def edge : List ℤ :=
  [-3,
   -6,
   -5,
   -2,
   1]

lemma edge_ok : decode (edge)=factorU X*(factorU X-4*(X+1)) := by
  simp only [edge,decode,factorU,map_intCast]
  push_cast
  ring

def units : List ℤ :=
  [1,
   1,
   1,
   1,
   1,
   1,
   1,
   1]

lemma units_ok : decode (units)=psi X := by
  simp only [units,decode,psi,factorU,map_intCast]
  push_cast
  ring

def tangent : List ℤ :=
  [28,
   140,
   384,
   812,
   1480,
   2388,
   3456,
   4372,
   4848,
   4900,
   4440,
   3372,
   2072,
   1172,
   816,
   676,
   436,
   216,
   56]

lemma tangent_ok : decode (tangent)=2*derivative (psi X)*linear9 X := by
  simp only [tangent,decode,linear9,beta,psi,factorU,derivative_mul,derivative_add,derivative_pow,derivative_X,derivative_one,map_intCast,map_natCast]
  push_cast
  ring

#print axioms mid5
#print axioms mid5_ok
#print axioms right5
#print axioms right5_ok
#print axioms either9
#print axioms either9_ok
#print axioms edge
#print axioms edge_ok
#print axioms units
#print axioms units_ok
#print axioms tangent
#print axioms tangent_ok
end
end SigmaDove

/- Enumeration of the finite field and fixed certificates at the two exceptional loci. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

lemma eleven {p : 𝔽 → Prop}
    (h0 : p (((0:ℤ):𝔽)))
    (h1 : p (((1:ℤ):𝔽)))
    (h2 : p (((2:ℤ):𝔽)))
    (h3 : p (((3:ℤ):𝔽)))
    (h4 : p (((4:ℤ):𝔽)))
    (h5 : p (((5:ℤ):𝔽)))
    (h6 : p (((6:ℤ):𝔽)))
    (h7 : p (((7:ℤ):𝔽)))
    (h8 : p (((8:ℤ):𝔽)))
    (h9 : p (((9:ℤ):𝔽)))
    (h10 : p (((10:ℤ):𝔽))) : ∀ x : 𝔽,p x := by
  intro x
  have h := ZMod.val_lt x
  have e := ZMod.natCast_zmod_val x
  generalize x.val=y at h e
  rw [←e]
  interval_cases y <;> assumption

lemma edge_test : ¬Thin (factorU X*(factorU X-4*(X+1)) : 𝔽[X]) := by
  rw [←edge_ok]
  exact sound (k:=1) (u:=[7,0,2]) (v:=[0,4,3,5]) (by decide +kernel)

lemma vanish_list (u v : List ℤ) (e : below 0 (plus (plus (times u units) (times v tangent)) [-1])=true) :
    decode u*psi X+decode v*(2*derivative (psi X)*linear9 X)=1 := by
  rw [below_zero,plus_ok,plus_ok,times_ok,times_ok,units_ok,tangent_ok] at e
  simp [decode] at e
  exact sub_eq_zero.mp e

lemma unit_test : IsCoprime (psi X : 𝔽[X]) (2*derivative (psi X)*linear9 X) := by
  exact ⟨_,_,vanish_list [7,1,1,7,7,5,10,4,6,2,4,5,2,6,5,6,4,9] [10,0,2,9,2,6,2] (by decide +kernel)⟩

#print axioms eleven
#print axioms edge_test
#print axioms vanish_list
#print axioms unit_test
end
end SigmaDove

/- All thirty-three finite parameter values for the three degree-five restrictions. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

lemma left5_one (b : ℤ) (u v : List ℤ) (h : good 4 (left5 b) u v=true) :
    ¬Thin (test5 0 (C (b:𝔽)) 1 X) := by
  rw [←left5_ok]
  exact sound h

theorem left5_all : ∀ b : 𝔽, ¬Thin (test5 0 (C b) 1 X) :=
  eleven (p:=fun b => ¬Thin (test5 0 (C b) 1 X))
    (left5_one 0 [9,7,5,8,1,8,6,4,10] [4,9,9,2,10,0,10,1,2,10] (by decide +kernel))
    (left5_one 1 [7,2,3,8,6,0,9,10,4] [3,5,8,8,0,2,10,10,7,4] (by decide +kernel))
    (left5_one 2 [7,4,0,7,7,3,10,2,7] [4,0,2,7,3,0,1,0,5,7] (by decide +kernel))
    (left5_one 3 [4,9,6,10,0,5,2,3,10] [8,3,8,1,6,5,10,3,1,10] (by decide +kernel))
    (left5_one 4 [7,5,3,4,4,10,6,1,9] [5,8,7,5,0,6,9,8,8,9] (by decide +kernel))
    (left5_one 5 [10,8,10,5,6,4,6,6,7] [8,0,5,2,2,2,5,8,9,7] (by decide +kernel))
    (left5_one 6 [4,6,8,6,6,1,10,1,4] [6,10,7,3,3,6,9,8,9,4] (by decide +kernel))
    (left5_one 7 [3,1,4,1,0,9,6,4] [9,8,10,4,0,8,2,3,4] (by decide +kernel))
    (left5_one 8 [8,2,1,2,2,0,5,8,2] [4,7,1,9,8,1,7,4,1,2] (by decide +kernel))
    (left5_one 9 [5,0,4,0,8,9,3,3,4] [8,0,9,3,10,8,10,5,0,4] (by decide +kernel))
    (left5_one 10 [2,2,5,3,1,8,7,9,8] [8,6,2,0,4,1,10,4,3,8] (by decide +kernel))


lemma mid5_one (b : ℤ) (u v : List ℤ) (h : good 4 (mid5 b) u v=true) :
    ¬Thin (test5 1 (C (b:𝔽)) 1 X) := by
  rw [←mid5_ok]
  exact sound h

theorem mid5_all : ∀ b : 𝔽, ¬Thin (test5 1 (C b) 1 X) :=
  eleven (p:=fun b => ¬Thin (test5 1 (C b) 1 X))
    (mid5_one 0 [5,5,2,1,10,6,1] [4,8,2,9,4,7,6,1] (by decide +kernel))
    (mid5_one 1 [6,6,7,7,8,0,1,1,7] [6,7,6,4,4,10,3,7,3,7] (by decide +kernel))
    (mid5_one 2 [1,4,10,6,0,2,3,5,2] [2,4,1,10,1,4,3,4,3,2] (by decide +kernel))
    (mid5_one 3 [1,5,6,1,3,9,3] [9,10,5,5,0,5,10,3] (by decide +kernel))
    (mid5_one 4 [4,1,5,5,4,0,1,3,1] [1,5,8,0,0,10,7,7,1,1] (by decide +kernel))
    (mid5_one 5 [8,8,8,9,8,6] [0,0,2,7,5,4,6] (by decide +kernel))
    (mid5_one 6 [7,8,4,6,10,10,1,4,3] [0,10,4,3,1,8,3,1,6,3] (by decide +kernel))
    (mid5_one 7 [0,5,5,5,9,10,2,2,10] [8,4,0,0,9,9,1,9,0,10] (by decide +kernel))
    (mid5_one 8 [0,9,9,6,10,0,9,3,10] [1,3,2,0,8,1,4,5,7,10] (by decide +kernel))
    (mid5_one 9 [8,7,1,9,6,7,1] [8,3,6,5,9,5,8,1] (by decide +kernel))
    (mid5_one 10 [1,3,3,5,5,10,7,4,6] [10,8,3,5,5,3,8,9,7,6] (by decide +kernel))


lemma right5_one (b : ℤ) (u v : List ℤ) (h : good 4 (right5 b) u v=true) :
    ¬Thin (test5 2 (C (b:𝔽)) 1 X) := by
  rw [←right5_ok]
  exact sound h

theorem right5_all : ∀ b : 𝔽, ¬Thin (test5 2 (C b) 1 X) :=
  eleven (p:=fun b => ¬Thin (test5 2 (C b) 1 X))
    (right5_one 0 [10,3,10,0,4,7,1,6] [7,6,10,7,3,7,9,6,6] (by decide +kernel))
    (right5_one 1 [0,3,9,3,7,3,4,8] [5,0,8,8,5,6,1,10,8] (by decide +kernel))
    (right5_one 2 [3,3,8,7,1,2,10,6,2] [9,5,1,8,0,9,0,7,0,2] (by decide +kernel))
    (right5_one 3 [10,2,8,5,0,8] [9,10,9,7,8,1,8] (by decide +kernel))
    (right5_one 4 [8,8,6,1,5,2,4,7,8] [9,9,4,2,3,1,7,4,0,8] (by decide +kernel))
    (right5_one 5 [5,10,1,3,4,5,0,6,5] [4,7,9,4,7,10,0,5,9,5] (by decide +kernel))
    (right5_one 6 [6,6,5,2,4,7,1,4,10] [0,10,9,6,3,4,7,6,0,10] (by decide +kernel))
    (right5_one 7 [0,10,5,1,9,8,8,9,5] [9,5,10,6,6,9,1,8,2,5] (by decide +kernel))
    (right5_one 8 [8,5,7,6,10,3,5,2] [10,8,2,4,0,8,3,9,2] (by decide +kernel))
    (right5_one 9 [7,0,0,10,8,5,1,8] [3,0,2,2,1,6,0,9,8] (by decide +kernel))
    (right5_one 10 [0,2,8,3,7,1,4,9] [3,10,3,9,7,5,10,4,9] (by decide +kernel))

#print axioms left5_one
#print axioms left5_all
#print axioms mid5_one
#print axioms mid5_all
#print axioms right5_one
#print axioms right5_all
end
end SigmaDove

/- Each nonzero linear polynomial over the field of eleven elements fails the degree-nine test. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {a b c u v w : List ℤ} {s t : ℤ} {m n k : ℕ}

def regular (b c : 𝔽) := Thin (test9 (C b*X+C c) 1 X) → C b*X+C c=0

lemma check_one (b c : ℤ) (u v : List ℤ) (h : good 6 (either9 b c) u v=true) :
    regular (b:𝔽) (c:𝔽) := by
  intro e
  rw [←either9_ok] at e
  exact (sound h e).elim


lemma row0 : ∀ c : 𝔽,regular ((0:ℤ):𝔽) c :=
  eleven (p:=regular ((0:ℤ):𝔽))
    (by simp [regular])
    (check_one 0 1 [4,5,4,0,0,1,5,9,9,7,0,7,3] [6,10,7,3,7,1,8,0,2,0,6,3,8,10] (by decide +kernel))
    (check_one 0 2 [5,0,6,8,10,8,10,7,0,2,9,7,4] [3,0,8,7,7,10,10,1,8,1,3,5,9,6] (by decide +kernel))
    (check_one 0 3 [5,1,3,7,7,8,2,10,0,1,6,5,8] [9,9,9,7,6,3,1,7,4,4,6,3,10,1] (by decide +kernel))
    (check_one 0 4 [7,2,5,8,10,5,6,2,3,10,4,9,7] [9,8,0,1,0,3,6,4,9,6,2,5,4,5] (by decide +kernel))
    (check_one 0 5 [0,6,8,8,2,10,9,7,0,1,0,1,3] [10,2,7,9,3,0,8,10,5,5,1,5,10,10] (by decide +kernel))
    (check_one 0 6 [0,3,8,7,2,1,2,5,0,5,1,3,1] [7,6,3,8,4,9,0,9,3,3,6,1,0,7] (by decide +kernel))
    (check_one 0 7 [5,6,8,1,0,3,4,0,8,3,6,9,6] [10,2,5,3,5,6,9,7,4,4,4,1,3,9] (by decide +kernel))
    (check_one 0 8 [3,5,5,5,1,8,9,3,4,6,4,4,4] [4,0,9,6,5,2,10,10,5,7,5,5,10,6] (by decide +kernel))
    (check_one 0 9 [8,4,6,5,5,8,5,9,2,5,10,0,5] [9,1,0,5,1,4,5,2,7,3,7,2,5,2] (by decide +kernel))
    (check_one 0 10 [10,8,6,0,5,0,8,1,5,7,1,6,8] [6,2,10,5,8,9,3,8,10,8,2,10,6,1] (by decide +kernel))


lemma row1 : ∀ c : 𝔽,regular ((1:ℤ):𝔽) c :=
  eleven (p:=regular ((1:ℤ):𝔽))
    (check_one 1 0 [8,5,8,7,1,6,7,5,1,8,8,4,5] [2,10,6,7,9,10,9,5,2,5,6,4,9,2] (by decide +kernel))
    (check_one 1 1 [2,0,2,4,9,0,5,3,2,3,2,7] [0,9,6,6,4,9,8,1,6,8,6,5,5] (by decide +kernel))
    (check_one 1 2 [2,5,8,3,5,2,10,6,8,10,4] [8,7,3,6,4,0,4,9,7,9,2,6] (by decide +kernel))
    (check_one 1 3 [4,2,8,10,4,0,8,3,5,0,2,8,4] [4,7,7,5,2,1,10,2,3,5,0,0,10,6] (by decide +kernel))
    (check_one 1 4 [4,4,8,4,3,6,6,3,5,9,10,2,7] [4,9,3,7,6,2,3,3,4,8,2,3,5,5] (by decide +kernel))
    (check_one 1 5 [2,7,10,8,0,7,0,8,3,9,4,9,4] [2,7,2,6,3,0,0,9,0,4,4,6,6,6] (by decide +kernel))
    (check_one 1 6 [0,9,8,8,10,3,6,2,5,10,10,3,2] [7,8,4,4,10,7,2,4,1,9,0,7,9,3] (by decide +kernel))
    (check_one 1 7 [8,5,8,6,2,9,2,1,4,5,8,7,4] [9,4,5,9,7,6,0,4,5,2,8,0,3,6] (by decide +kernel))
    (check_one 1 8 [8,2,1,7,6,9,3,7,5,8,5,1,3] [4,1,2,7,4,3,10,2,8,9,7,4,0,10] (by decide +kernel))
    (check_one 1 9 [9,5,5,9,5,9,6,7,8,1,6] [1,6,5,8,8,9,4,0,8,4,4,9] (by decide +kernel))
    (check_one 1 10 [4,6,0,5,1,9,3,6,5,1,1,9] [1,7,10,3,5,0,3,2,9,10,4,8,8] (by decide +kernel))


lemma row2 : ∀ c : 𝔽,regular ((2:ℤ):𝔽) c :=
  eleven (p:=regular ((2:ℤ):𝔽))
    (check_one 2 0 [7,2,7,4,8,9,4,5,9,1,5,0,10] [2,9,7,5,3,1,7,3,7,3,1,4,2,4] (by decide +kernel))
    (check_one 2 1 [4,2,3,8,0,3,9,0,0,6,5,9,10] [7,3,4,5,3,2,4,7,7,10,9,0,10,4] (by decide +kernel))
    (check_one 2 2 [3,7,3,10,7,5,9,4,4,6,4,3,6] [7,10,3,2,7,8,7,5,10,10,1,7,9,9] (by decide +kernel))
    (check_one 2 3 [10,6,8,7,1,10,2,1,7,8,0,5,8] [10,10,8,6,7,7,8,6,9,2,10,1,8,1] (by decide +kernel))
    (check_one 2 4 [6,4,2,8,1,1,8,0,10,9,9,4] [5,0,3,3,3,3,4,7,8,7,0,0,6] (by decide +kernel))
    (check_one 2 5 [1,8,3,5,2,9,10,2,7,6,7,7,2] [4,3,8,6,1,2,6,3,0,2,7,1,1,3] (by decide +kernel))
    (check_one 2 6 [4,6,3,8,5,0,9,10,2,3,6,1,6] [5,2,6,4,5,9,0,0,7,9,10,8,6,9] (by decide +kernel))
    (check_one 2 7 [4,0,2,3,5,3,2,3,1,1,2,0,4] [10,0,9,6,4,0,9,1,2,1,0,10,3,6] (by decide +kernel))
    (check_one 2 8 [7,0,8,1,1,2,0,2,1,10,8,4,6] [5,7,7,8,10,4,1,10,2,1,8,2,5,9] (by decide +kernel))
    (check_one 2 9 [9,2,4,2,0,0,1,1,2,9,3,8,10] [6,10,2,3,10,8,9,2,1,0,2,1,3,4] (by decide +kernel))
    (check_one 2 10 [0,8,5,5,0,9,7,0,1,7,0,3,4] [5,7,6,2,1,8,6,1,5,0,9,9,2,6] (by decide +kernel))


lemma row3 : ∀ c : 𝔽,regular ((3:ℤ):𝔽) c :=
  eleven (p:=regular ((3:ℤ):𝔽))
    (check_one 3 0 [10,6,8,1,6,0,1,8,2,6,7,10,5] [4,5,10,8,7,1,2,1,10,9,8,3,3,2] (by decide +kernel))
    (check_one 3 1 [2,1,6,10,4,0,10,4,2,8,10,1,4] [10,5,10,3,2,10,6,3,0,6,3,5,4,6] (by decide +kernel))
    (check_one 3 2 [4,3,0,9,2,3,3,8,0,7,6,4,9] [10,1,2,1,3,10,9,7,5,1,2,7,2,8] (by decide +kernel))
    (check_one 3 3 [3,4,3,6,2,5,9,10,2,6,4,7,10] [10,9,10,8,9,8,3,1,8,2,6,7,3,4] (by decide +kernel))
    (check_one 3 4 [8,1,4,6,9,6,2,0,4,10,4,8,8] [5,9,7,3,8,0,6,10,8,3,0,3,6,1] (by decide +kernel))
    (check_one 3 5 [0,8,0,3,0,1,0,0,1,0,3,3,4] [2,10,4,7,8,9,6,8,9,7,0,0,7,6] (by decide +kernel))
    (check_one 3 6 [4,2,5,2,10,5,9,7,10,4,9,0,9] [5,10,3,8,3,3,5,0,8,2,6,0,7,8] (by decide +kernel))
    (check_one 3 7 [8,9,8,6,5,6,9,9,6,3,6,9,2] [6,5,7,5,1,1,1,7,8,1,9,7,1,3] (by decide +kernel))
    (check_one 3 8 [0,9,3,10,6,1,6,8,1,3,2,10,6] [2,9,6,2,9,9,9,4,3,10,6,0,5,9] (by decide +kernel))
    (check_one 3 9 [2,2,2,9,1,5,7,7,0,1,5,5,9] [7,8,3,0,10,1,8,10,5,9,6,0,9,8] (by decide +kernel))
    (check_one 3 10 [3,2,9,10,3,2,8,4,3,6,8] [8,2,1,0,3,2,4,5,1,2,3,1] (by decide +kernel))


lemma row4 : ∀ c : 𝔽,regular ((4:ℤ):𝔽) c :=
  eleven (p:=regular ((4:ℤ):𝔽))
    (check_one 4 0 [1,7,9,3,8,4,8,9,8,1,9,6,8] [3,4,2,1,1,3,2,9,0,4,1,1,2,1] (by decide +kernel))
    (check_one 4 1 [9,9,3,8,5,1,10,4,8,4,9,5,1] [3,9,5,9,3,8,2,2,6,1,4,9,8,7] (by decide +kernel))
    (check_one 4 2 [2,4,10,2,5,10,0,4,0,0,6,6,10] [1,2,3,1,7,5,10,6,2,7,8,0,3,4] (by decide +kernel))
    (check_one 4 3 [0,1,4,2,7,0,3,4,8,0,7,3,2] [4,4,6,6,9,8,9,8,9,7,5,8,0,3] (by decide +kernel))
    (check_one 4 4 [9,6,6,0,1,2,1,7,2,5,8,9,8] [6,5,6,9,8,9,4,6,4,6,2,4,1,1] (by decide +kernel))
    (check_one 4 5 [0,7,5,4,5,7,9,4,9,0,5,0,5] [1,5,7,0,6,9,7,8,10,5,2,6,8,2] (by decide +kernel))
    (check_one 4 6 [9,5,9,3,10,7,10,4,1,3,3,8,4] [8,0,7,8,8,0,4,3,8,9,10,3,3,6] (by decide +kernel))
    (check_one 4 7 [2,10,7,1,2,8,4,0,2,1,3,10] [5,6,2,8,6,2,9,7,0,10,6,4,4] (by decide +kernel))
    (check_one 4 8 [1,7,4,4,7,1,0,4,5,10,6,0,2] [4,6,1,0,0,7,2,2,7,8,9,8,1,3] (by decide +kernel))
    (check_one 4 9 [4,10,1,2,3,4,6,2,5,1,3,0,4] [10,4,1,8,1,6,9,7,1,2,7,7,2,6] (by decide +kernel))
    (check_one 4 10 [7,10,6,10,6,4,9,4,10,8,3,0,9] [9,8,8,3,4,4,10,8,5,0,6,1,10,8] (by decide +kernel))


lemma row5 : ∀ c : 𝔽,regular ((5:ℤ):𝔽) c :=
  eleven (p:=regular ((5:ℤ):𝔽))
    (check_one 5 0 [5,6,2,0,3,7,3,2,8,5,5,2,5] [3,0,1,7,10,0,5,3,4,0,5,7,9,2] (by decide +kernel))
    (check_one 5 1 [2,8,2,4,4,5,0,3,9,1,8,8,5] [0,6,6,7,8,4,9,0,0,7,10,7,7,2] (by decide +kernel))
    (check_one 5 2 [8,1,10,4,6,1,3,1,4,8,1,1,2] [4,1,3,8,9,2,3,5,3,9,4,10,5,3] (by decide +kernel))
    (check_one 5 3 [9,8,7,0,0,9,2,5,2,3,1,6,7] [1,1,9,1,3,8,2,5,5,2,7,5,2,5] (by decide +kernel))
    (check_one 5 4 [9,7,10,4,7,7,0,2,2,7,10,10,10] [10,6,9,0,10,8,9,2,6,1,2,9,5,4] (by decide +kernel))
    (check_one 5 5 [10,1,1,1,6,8,9,0,10,8,7,4,2] [5,7,6,4,3,9,9,5,4,10,0,9,4,3] (by decide +kernel))
    (check_one 5 6 [10,1,9,3,1,10,7,8,4,3,3,2] [0,2,0,4,7,0,1,2,8,3,9,8,3] (by decide +kernel))
    (check_one 5 7 [2,9,3,8,8,9,3,8,5,5,8,9] [9,6,1,4,9,1,7,3,6,10,9,3,8] (by decide +kernel))
    (check_one 5 8 [5,8,4,6,5,6,10,3,4,4,10,0,10] [2,8,4,5,9,8,1,3,7,4,7,9,1,4] (by decide +kernel))
    (check_one 5 9 [0,3,0,8,2,2,6,1,0,4,4,2,3] [10,9,10,4,9,0,9,7,5,10,2,2,0,10] (by decide +kernel))
    (check_one 5 10 [7,9,2,7,6,3,10,4,2,6,7,8,3] [4,4,9,6,2,5,10,4,9,5,1,8,9,10] (by decide +kernel))


lemma row6 : ∀ c : 𝔽,regular ((6:ℤ):𝔽) c :=
  eleven (p:=regular ((6:ℤ):𝔽))
    (check_one 6 0 [10,0,6,5,8,6,10,0,7,4,9,2,1] [5,2,4,2,3,5,5,7,4,5,1,6,6,7] (by decide +kernel))
    (check_one 6 1 [0,0,3,2,1,4,1,8,1,1,4,0,5] [6,1,0,5,8,10,7,2,9,6,7,6,4,2] (by decide +kernel))
    (check_one 6 2 [4,3,0,10,3,2,5,2,7,7,9,9,3] [9,5,10,4,2,7,5,2,0,10,10,4,6,10] (by decide +kernel))
    (check_one 6 3 [2,0,9,10,3,10,1,3,1,8,2,4,7] [6,7,3,4,4,2,1,1,9,3,7,6,5,5] (by decide +kernel))
    (check_one 6 4 [2,8,4,0,9,3,2,5,3,1,0,8,4] [10,1,2,0,0,2,7,8,5,1,5,10,2,6] (by decide +kernel))
    (check_one 6 5 [2,4,1,9,7,8,5,1,7,7,10,10,6] [5,6,10,6,9,0,4,4,7,1,7,6,0,9] (by decide +kernel))
    (check_one 6 6 [10,3,6,4,7,9,10,5,0,10,9,9,5] [2,1,10,5,7,7,6,4,4,6,4,4,1,2] (by decide +kernel))
    (check_one 6 7 [0,2,7,4,7,10,7,5,9,5,4,4,9] [1,9,6,4,5,4,1,6,3,7,8,10,0,8] (by decide +kernel))
    (check_one 6 8 [3,8,9,3,3,7,6,8,1,4,3,10] [1,10,4,8,1,7,7,7,7,4,3,7,4] (by decide +kernel))
    (check_one 6 9 [2,8,7,2,3,1,0,7,8,2,6,4] [1,7,9,9,0,9,3,9,10,7,2,10,6] (by decide +kernel))
    (check_one 6 10 [1,9,2,3,1,2,9,9,9,9,4,4,10] [1,10,0,5,4,6,3,5,2,6,1,1,3,4] (by decide +kernel))


lemma row7 : ∀ c : 𝔽,regular ((7:ℤ):𝔽) c :=
  eleven (p:=regular ((7:ℤ):𝔽))
    (check_one 7 0 [2,0,3,9,10,9,3,9,7,9,0,9,10] [2,1,5,3,3,6,9,8,5,9,1,5,1,4] (by decide +kernel))
    (check_one 7 1 [5,3,4,2,6,9,6,2,0,0,4,6,4] [7,10,7,10,8,0,0,1,6,8,8,4,4,6] (by decide +kernel))
    (check_one 7 2 [3,3,9,8,10,3,6,2,8,5,1,4] [3,8,1,8,5,5,5,5,0,0,8,2,6] (by decide +kernel))
    (check_one 7 3 [4,4,1,0,10,9,4,3,9,5,0,2,2] [8,3,4,1,1,5,10,9,2,0,0,2,6,3] (by decide +kernel))
    (check_one 7 4 [5,2,3,3,3,8,5,3] [2,9,5,2,8,7,9,1,10] (by decide +kernel))
    (check_one 7 5 [1,8,3,9,0,7,0,6,10,2,7,4,10] [0,9,2,5,0,0,0,0,8,9,0,1,10,4] (by decide +kernel))
    (check_one 7 6 [10,8,10,10,10,3,3,1,3,7,0,6,3] [2,3,6,1,4,8,5,3,4,6,8,8,8,10] (by decide +kernel))
    (check_one 7 7 [4,8,0,9,8,6,6,1,7,0,6,5] [2,4,4,6,7,3,7,10,8,0,7,0,2] (by decide +kernel))
    (check_one 7 8 [9,7,10,10,6,4,8,4,2,2,8,8,9] [9,7,1,7,6,5,10,7,6,4,7,0,9,8] (by decide +kernel))
    (check_one 7 9 [10,4,10,4,0,8,7,3,5,3,0,9,3] [0,0,1,9,4,6,2,8,2,3,9,2,7,10] (by decide +kernel))
    (check_one 7 10 [8,0,7,3,8,10,9,3,1,1,0,6,2] [10,4,8,5,1,3,5,1,7,0,2,10,1,3] (by decide +kernel))


lemma row8 : ∀ c : 𝔽,regular ((8:ℤ):𝔽) c :=
  eleven (p:=regular ((8:ℤ):𝔽))
    (check_one 8 0 [10,4,0,7,4,5,10,4,8,8,1,9,6] [6,5,3,1,0,5,4,7,8,0,6,0,8,9] (by decide +kernel))
    (check_one 8 1 [8,8,9,4,9,10,10,10,7,10,2,8,2] [9,10,2,6,6,6,0,2,0,9,2,2,1,3] (by decide +kernel))
    (check_one 8 2 [6,10,10,7,4,0,7,4,9,2,9,10,8] [5,2,6,5,2,9,0,3,10,4,0,2,4,1] (by decide +kernel))
    (check_one 8 3 [1,10,4,10,1,7,5,9,0,0,6,7,7] [10,5,8,0,8,9,4,9,4,2,9,2,5,5] (by decide +kernel))
    (check_one 8 4 [5,6,4,4,1,6,5,3,5,0,2,5] [9,7,5,4,9,3,1,8,1,0,2,3,2] (by decide +kernel))
    (check_one 8 5 [4,10,9,0,4,8,10,6,8,8,1,5,7] [10,0,7,8,1,7,0,1,4,1,2,2,2,5] (by decide +kernel))
    (check_one 8 6 [6,7,1,1,5,3,9,7,8,4,9,1] [2,0,1,8,0,10,4,7,8,4,7,8,7] (by decide +kernel))
    (check_one 8 7 [1,2,9,10,5,5,9,4,1,7,10,9] [2,9,2,5,9,2,7,1,0,4,9,4,8] (by decide +kernel))
    (check_one 8 8 [8,4,5,0,8,6,2,7,0,2,7,3,2] [10,7,8,5,4,1,5,8,8,2,10,6,10,3] (by decide +kernel))
    (check_one 8 9 [10,2,5,5,4,2,10,10,2,5,1,5,2] [3,6,3,9,2,4,10,9,9,0,1,2,2,3] (by decide +kernel))
    (check_one 8 10 [3,1,6,9,6,9,6,0,2,7,8,9,9] [7,1,4,1,8,4,6,8,0,5,4,1,8,8] (by decide +kernel))


lemma row9 : ∀ c : 𝔽,regular ((9:ℤ):𝔽) c :=
  eleven (p:=regular ((9:ℤ):𝔽))
    (check_one 9 0 [2,9,9,10,5,2,2,4,3,2,5,6,3] [0,0,8,6,6,10,10,2,9,7,3,3,10,10] (by decide +kernel))
    (check_one 9 1 [5,4,6,1,3,5,1,8,1,3,9,9,10] [1,3,5,10,9,8,7,4,7,6,10,7,4,4] (by decide +kernel))
    (check_one 9 2 [2,3,1,3,3,7,7,10,10,6,0,5] [7,8,6,6,0,4,6,1,7,8,3,9,2] (by decide +kernel))
    (check_one 9 3 [3,6,2,2,7,3,1,9,7,9,5,9,10] [3,3,6,5,1,10,6,0,10,7,2,7,4,4] (by decide +kernel))
    (check_one 9 4 [9,9,4,9,10,7,1,6,3,3,6,1,7] [5,10,1,6,7,4,2,7,8,8,4,0,2,5] (by decide +kernel))
    (check_one 9 5 [3,4,0,10,10,3,4,0,8,0,5,8] [10,1,2,2,10,9,9,0,8,8,0,1,1] (by decide +kernel))
    (check_one 9 6 [0,2,0,2,0,0,7,3,0,3,10,5,6] [7,6,5,4,4,6,8,6,8,2,6,2,4,9] (by decide +kernel))
    (check_one 9 7 [7,10,4,8,3,3,8,7,8,10,3,1,8] [1,7,7,9,10,10,0,4,10,3,10,1,6,1] (by decide +kernel))
    (check_one 9 8 [4,3,9,2,6,10,3,10,9,8,2,3,3] [9,2,2,7,4,5,2,8,6,4,8,8,0,10] (by decide +kernel))
    (check_one 9 9 [9,6,10,9,10,3,9,6,7,7,2,6,2] [8,2,8,3,2,4,2,9,7,5,9,9,6,3] (by decide +kernel))
    (check_one 9 10 [3,3,10,9,8,9,6,3,7,9,0,2,9] [2,10,8,8,2,7,2,9,0,9,9,10,6,8] (by decide +kernel))


lemma row10 : ∀ c : 𝔽,regular ((10:ℤ):𝔽) c :=
  eleven (p:=regular ((10:ℤ):𝔽))
    (check_one 10 0 [1,2,1,9,6,8,8,1,2,5,2,9,6] [8,9,4,1,10,8,7,1,5,4,0,9,1,9] (by decide +kernel))
    (check_one 10 1 [2,8,8,1,4,1,2,10,7,1,1,6,6] [0,5,0,8,3,8,10,1,7,7,6,4,2,9] (by decide +kernel))
    (check_one 10 2 [10,6,5,7,8,5,5,6,5,9,9,3,9] [6,3,5,3,9,2,10,6,10,10,6,0,5,8] (by decide +kernel))
    (check_one 10 3 [2,3,1,0,10,9,4,5,6,4,8,10,3] [3,8,5,5,6,8,2,8,3,3,6,10,6,10] (by decide +kernel))
    (check_one 10 4 [6,1,4,3,4,10,7,8,10,7,4,2,6] [3,7,4,5,7,4,9,6,2,1,4,5,7,9] (by decide +kernel))
    (check_one 10 5 [9,5,1,8,2,10,2,2,2,4,4,7,10] [9,9,6,7,8,5,4,2,9,3,7,0,8,4] (by decide +kernel))
    (check_one 10 6 [5,6,5,9,0,8,7,0,4,9,7,9,3] [10,9,3,4,10,5,3,8,2,2,7,1,10,10] (by decide +kernel))
    (check_one 10 7 [5,10,3,3,6,2,10,6,10,10,2,1,3] [4,3,3,3,7,5,7,0,2,0,2,3,9,10] (by decide +kernel))
    (check_one 10 8 [4,3,2,6,2,5,4,10,5,5,8,0,6] [0,5,2,9,10,8,10,2,5,7,0,0,4,9] (by decide +kernel))
    (check_one 10 9 [7,8,6,8,9,6,2,2,5,2,9,5,6] [1,8,3,5,9,2,2,10,4,2,0,7,6,9] (by decide +kernel))
    (check_one 10 10 [3,8,2,10,6,4,3,8,6,6,8,2] [3,10,4,8,10,3,0,5,2,0,2,6,3] (by decide +kernel))

theorem finite_nine {E : 𝔽[X]} (l : E.natDegree≤1) (w : Thin (test9 E 1 X)) : E=0 := by
  have g : ∀ b c : 𝔽, regular b c :=
    eleven (p:=fun b => ∀ c, regular b c) row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10
  have h : E=C (E.coeff 1)*X+C (E.coeff 0) := by
    simpa [Finset.sum_range_succ,add_comm] using E.as_sum_range_C_mul_X_pow' (by omega : E.natDegree<2)
  rw [h] at w ⊢
  exact g _ _ w

#print axioms regular
#print axioms check_one
#print axioms row0
#print axioms row1
#print axioms row2
#print axioms row3
#print axioms row4
#print axioms row5
#print axioms row6
#print axioms row7
#print axioms row8
#print axioms row9
#print axioms row10
#print axioms finite_nine
end
end SigmaDove
