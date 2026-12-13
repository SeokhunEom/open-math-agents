import Mathlib

/-! The norm u squared plus u times v plus v squared is coprime to either entry of a primitive pair. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def normF (u v : ℤ) := u^2+u*v+v^2
def lin (u v : ℤ) := 2*u+v

lemma disc (u v : ℤ) : lin u v^2+3*v^2=4*normF u v := by
  unfold lin normF
  ring

lemma positive (h : 0< v) (u : ℤ) : 0< normF u v := by
  nlinarith [disc u v,sq_nonneg (lin u v)]

lemma primitive (cp : IsCoprime u v) :
    IsCoprime (normF u v) u ∧ IsCoprime (normF u v) v := by
  constructor
  · rw [show normF u v=v^2+u*(u+v) by unfold normF;ring]
    exact cp.symm.pow_left.add_mul_left_left _
  rw [show normF u v=u^2+v*(u+v) by unfold normF;ring]
  exact cp.pow_left.add_mul_left_left _

def Pin (u v x p : ℤ) :=
  normF u v^2*(p+1)=v^2*(normF u v-lin u v*(v*x-u))

lemma Pin.divisor (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v∣lin u v*(v*x-u) := by
  have h : normF u v∣v^2*(normF u v-lin u v*(v*x-u)) := by
    rw [←e]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) (by decide : 2≠0)) _
  have r := (primitive cp).2.pow_right.dvd_of_dvd_mul_left h
  exact (dvd_sub_right (dvd_refl _)).mp r

lemma Pin.triple (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v ∣ 3*(v*x-u) := by
  apply (primitive cp).2.pow_right (n:=2) |>.dvd_of_dvd_mul_left
  obtain ⟨w,h⟩ := e.divisor cp
  refine ⟨4*(v*x-u)-lin u v*w,?_⟩
  linear_combination (v*x-u)*disc u v - lin u v*h

lemma Pin.integral (e : Pin u v x p) (cp : IsCoprime u v) :
    normF u v^2 ∣ 3*lin u v*(v*x-u)^3 := by
  obtain ⟨j,r⟩ := e.divisor cp
  obtain ⟨k,s⟩ := e.triple cp
  refine ⟨j*k*(v*x-u),?_⟩
  linear_combination 3*(v*x-u)^2*r + normF u v*j*(v*x-u)*s

#print axioms primitive
#print axioms Pin.divisor
#print axioms Pin.triple
#print axioms Pin.integral
end
end SigmaRatio

/-! A second description of the slope forces the next primitive norm to divide twenty-seven. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

def Limited (u v x : ℤ) := normF u v^2∣3*lin u v*(v*x)^3

lemma Pin.small (e : Pin u v x p) (cp : IsCoprime u v) (l : Limited u v x) :
    normF u v ∣ 27 := by
  let D := normF u v
  let A := lin u v
  have h : D ∣ 3*A*(v*x)^3 :=
    dvd_trans (dvd_pow (dvd_refl _) (by decide : 2≠0)) l
  obtain ⟨k,g⟩ := h
  obtain ⟨w,f⟩ := e.divisor cp
  change A*(v*x-u)=D*w at f
  have t : D∣3*A^3*u^3 := by
    refine ⟨A^2*(k-3*w*((v*x)^2+v*x*u+u^2)),?_⟩
    linear_combination A^2*g-3*A^2*((v*x)^2+v*x*u+u^2)*f
  obtain ⟨r,b⟩ := (primitive cp).1.pow_right.dvd_of_dvd_mul_right t
  apply (primitive cp).2.pow_right (n:=4) |>.dvd_of_dvd_mul_right
  refine ⟨A*r-12*(A^2-3*v^2),?_⟩
  change 3*A^3=D*r at b
  have q : A^2+3*v^2=4*D := disc u v
  change 27*v^4=D*(A*r-12*(A^2-3*v^2))
  linear_combination A*b-3*(A^2-3*v^2)*q

lemma not_nine (cp : IsCoprime u v) : ¬9∣normF u v := by
  rintro ⟨w,h⟩
  have pr : Prime (3 : ℤ) := by norm_num
  have dl : (3 : ℤ)∣(u-v)^2 := by
    refine ⟨3*w-u*v,?_⟩
    unfold normF at h
    linear_combination h
  obtain ⟨k,z⟩ := pr.dvd_of_dvd_pow dl
  have du : (3 : ℤ)∣u*v := by
    refine ⟨w-k^2,?_⟩
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    unfold normF at h
    linear_combination h-(u-v+3*k)*z
  have both : 3∣u ∧ 3∣v := by
    rcases pr.dvd_or_dvd du with d|d
    · exact ⟨d,(dvd_sub_right d).mp ⟨k,z⟩⟩
    exact ⟨(dvd_sub_left d).mp ⟨k,z⟩,d⟩
  exact pr.not_isUnit (cp.isUnit_of_dvd' both.1 both.2)

lemma tiny (v0 : 0< v) (cp : IsCoprime u v) (d : normF u v∣27) :
    normF u v≤3 := by
  have l := positive v0 u
  have no := not_nine cp
  have up := Int.le_of_dvd (by decide : (0:ℤ)<27) d
  generalize normF u v = D at *
  interval_cases D <;> norm_num at *

#print axioms Pin.small
#print axioms not_nine
#print axioms tiny
end
end SigmaRatio

/-! Small primitive norms contradict the two odd entries or the restriction at three. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

lemma Pin.forbid_prim (e : Pin u v x p) (cp : IsCoprime u v) (vp : 0< v)
    (xp : 0< x) (pp : 0< p) (xo : Odd x) (po : Odd p)
    (nx : ¬3∣x) (l : Limited u v x) : False := by
  have d := tiny vp cp (e.small cp l)
  have vp2 : v≤2 := by nlinarith [disc u v,sq_nonneg (lin u v)]
  have ab : -3≤ lin u v ∧ lin u v≤3 := by
    have lt : lin u v^2≤9 := by nlinarith [disc u v]
    constructor <;> nlinarith [sq_nonneg (lin u v+3),sq_nonneg (lin u v-3)]
  unfold lin at ab
  have lo : -2≤ u := by omega
  have hi : u≤1 := by omega
  obtain ⟨i,hi'⟩ := xo
  obtain ⟨j,hj⟩ := po
  unfold Pin normF lin at e
  unfold normF at d
  interval_cases v <;> interval_cases u <;> (try norm_num at d e) <;> omega

lemma reduce_pair (vp : 0< v) (u : ℤ) :
    ∃ g u' v' : ℤ, 0< g ∧ 0< v' ∧ IsCoprime u' v' ∧ u=g*u' ∧ v=g*v' := by
  obtain ⟨i,r⟩ := Int.gcd_dvd_left u v
  obtain ⟨j,s⟩ := Int.gcd_dvd_right u v
  have pos : 0<(Int.gcd u v:ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_right u vp.ne'
  refine ⟨_,i,j,pos,Int.pos_of_mul_pos_right (s ▸ vp) pos,?_,r,s⟩
  refine ⟨Int.gcdA u v,Int.gcdB u v,?_⟩
  apply mul_left_cancel₀ pos.ne'
  linear_combination -(Int.gcd_eq_gcd_ab u v)-Int.gcdA u v*r-Int.gcdB u v*s

#print axioms Pin.forbid_prim
#print axioms reduce_pair
end
end SigmaRatio

/-! The equations and divisibilities have degree four in the pair, so no normalization is required in the hypotheses. -/

namespace SigmaRatio
noncomputable section
open Finset Function
open scoped Classical

variable {u v b x y z p q a c r s t m n : ℤ}

variable {g : ℤ}

lemma normF_scale (g u v : ℤ) : normF (g*u) (g*v)=g^2*normF u v := by
  unfold normF
  ring

lemma lin_scale (g u v : ℤ) : lin (g*u) (g*v)=g*lin u v := by
  unfold lin
  ring

lemma Pin.cancel (e : Pin (g*u) (g*v) x p) (gp : 0< g) : Pin u v x p := by
  unfold Pin at *
  rw [normF_scale,lin_scale] at e
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination e

lemma Limited.cancel (e : Limited (g*u) (g*v) x) (gp : 0< g) : Limited u v x := by
  obtain ⟨k,h⟩ := e
  rw [normF_scale,lin_scale] at h
  refine ⟨k,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 4 gp.ne')
  linear_combination h

lemma Pin.gain (e : Pin u v x p) (vp : 0< v) :
    normF u v^2∣3*lin u v*(v*x-u)^3 := by
  obtain ⟨g,i,j,gp,_,cp,rfl,rfl⟩ := reduce_pair vp u
  obtain ⟨k,h⟩ := (e.cancel gp).integral cp
  rw [normF_scale,lin_scale]
  refine ⟨k,?_⟩
  linear_combination g^4*h

lemma Pin.forbid (e : Pin u v x p) (vp : 0< v) (xp : 0< x) (pp : 0< p)
    (xo : Odd x) (po : Odd p) (nx : ¬3∣x) (l : Limited u v x) : False := by
  obtain ⟨g,i,j,gp,jp,cp,rfl,rfl⟩ := reduce_pair vp u
  exact (e.cancel gp).forbid_prim cp jp xp pp xo po nx (l.cancel gp)

#print axioms Pin.cancel
#print axioms Limited.cancel
#print axioms Pin.gain
#print axioms Pin.forbid
end
end SigmaRatio

/-! A chain segment determines an exact congruence for the initial cofactor. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {x y z a b c d e f n k i j : ℕ}

def tri (x : ℕ) := x^2+x+1

def Link (x y a b : ℕ) := b*y^2+1=(a+1)*tri x

lemma disjoint (p : y.Prime) (t : y%3=2) (x : ℕ) : y.Coprime (tri x) := by
  let _ : Fact (Nat.Prime y) := ⟨p⟩
  rw [p.coprime_iff_not_dvd]
  intro d
  have h := (ZMod.natCast_eq_zero_iff (tri x) y).mpr d
  simp only [tri,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at h
  have h3 : (x:ZMod y)^3=1 := by
    linear_combination ((x:ZMod y)-1)*h
  have nz : (x:ZMod y)≠0 := fun z => by simp [z] at h3
  have u := ZMod.pow_card_sub_one_eq_one nz
  have hy : y-1=3*(y/3)+1 := by omega
  rw [hy,pow_succ,pow_mul,h3,one_pow,one_mul] at u
  rw [u] at h
  have d3 : y∣3 := (ZMod.natCast_eq_zero_iff 3 y).mp (by norm_num at h ⊢; exact h)
  have := (Nat.prime_dvd_prime_iff_eq p Nat.prime_three).mp d3
  omega

lemma Link.back (h : Link x y a b) (g : Link x y d e) (t : b ≡ e [MOD n])
    (r : (n*y^2).Coprime (tri x)) : a ≡ d [MOD n*y^2] := by
  have ht : b*y^2 ≡ e*y^2 [MOD n*y^2] := by
    rw [Nat.ModEq,mul_comm b,mul_comm e,mul_comm n, Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact congrArg (y^2*·) t
  have l := ht.add_right 1
  rw [show b*y^2+1=_ from h,show e*y^2+1=_ from g] at l
  exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (l.cancel_right_of_coprime r)

theorem recover (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) :
    a ≡ d [MOD z^2*y^2] := by
  have h1 : c ≡ f [MOD 1] := by rw [Nat.ModEq]; omega
  have hz := g.back g' h1 (by simpa using (disjoint pz tz y).pow_left 2)
  rw [one_mul] at hz
  exact h.back h' hz (((disjoint pz tz x).pow_left 2).mul_left ((disjoint py ty x).pow_left 2))

lemma recover_unique (nx : n< x) (ny : n< y) (nz : n< z)
    (py : y.Prime) (ty : y%3=2) (pz : z.Prime) (tz : z%3=2)
    (ha : a*x^2≤ n^5) (hd : d*x^2≤ n^5)
    (h : Link x y a b) (g : Link y z b c)
    (h' : Link x y d e) (g' : Link y z e f) : a=d := by
  have size : n^5< z^2*y^2*x^2 := by
    have hw : n^5≤ n^6 := by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    apply hw.trans_lt
    rw [show n^6=n^2*n^2*n^2 by ring]
    exact Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left nz (by decide))
        (Nat.pow_lt_pow_left ny (by decide))) (Nat.pow_lt_pow_left nx (by decide))
  exact (recover py ty pz tz h g h' g').eq_of_lt_of_lt
    (Nat.lt_of_mul_lt_mul_right (ha.trans_lt size)) (Nat.lt_of_mul_lt_mul_right (hd.trans_lt size))

#print axioms disjoint
#print axioms recover
#print axioms recover_unique
end
end SigmaShape

/-! A rational root describes the input and the slope of the cofactor as a function of the base. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def norm (t : ℚ) := t^2+t+1

structure Tangent (x a : ℤ) (u h t : ℚ) : Prop where
  point : ((a:ℚ)+1)*norm t^2=norm t-(2*t+1)*(x-t)
  slope : h*norm t^2=-(2*t+1)*u

lemma norm_pos (t : ℚ) : 0< norm t := by
  unfold norm
  nlinarith [sq_nonneg (2*t+1)]

lemma Tangent.clear (p : Tangent x a u h t) {m n : ℤ}
    (r : (n:ℚ)*t=m) :
    Pin m n x a ∧
      h*(normF m n:ℚ)^2=-(lin m n:ℚ)*n^3*u := by
  have s : (normF m n:ℚ)=(n:ℚ)^2*norm t := by
    unfold normF norm
    push_cast
    rw [←r]
    ring
  have j : (lin m n:ℚ)=(n:ℚ)*(2*t+1) := by
    unfold lin
    push_cast
    rw [←r]
    ring
  constructor
  · unfold Pin
    apply Int.cast_injective (α:=ℚ)
    push_cast
    rw [s,j,←r]
    linear_combination (n:ℚ)^4*p.point
  rw [s,j]
  linear_combination (n:ℚ)^4*p.slope

lemma represent (t : ℚ) : ∃ m n : ℤ, 0< n ∧ (n:ℚ)*t=m := by
  refine ⟨t.num,t.den,by exact_mod_cast t.den_pos,?_⟩
  rw [Int.cast_natCast,mul_comm,Rat.mul_den_eq_num]

#print axioms Tangent.clear
#print axioms represent
end
end SigmaFlat

/-! The root gives an integral cubic after translation. Without translation, integrality is impossible for the middle pair. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma Tangent.int_cubic (p : Tangent x a u h t) :
    ∃ j : ℤ, 3*h*((x:ℚ)-t)^3=-u*(j:ℚ) := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  obtain ⟨j,hj⟩ := pin.gain np
  refine ⟨j,?_⟩
  have gd : (3:ℚ)*lin m n*((n:ℚ)*x-m)^3=(normF m n:ℚ)^2*j := by
    exact_mod_cast hj
  rw [←eq] at gd
  have hd : (normF m n:ℚ) ≠ 0 := by exact_mod_cast (SigmaRatio.positive np m).ne'
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination 3*((x:ℚ)-t)^3*sl-u*gd

lemma Tangent.no_int (p : Tangent x a u h t) (hu : u≠0)
    (xp : 0< x) (ap : 0< a) (xo : Odd x) (ea : Odd a) (nx : ¬3∣x)
    (j : ℤ) (ej : 3*h*(x:ℚ)^3= -u*(j:ℚ)) : False := by
  obtain ⟨m,n,np,eq⟩ := represent t
  obtain ⟨pin,sl⟩ := p.clear eq
  apply pin.forbid np xp ap xo ea nx
  refine ⟨j,?_⟩
  apply Int.cast_injective (α:=ℚ)
  push_cast
  apply mul_left_cancel₀ hu
  linear_combination 3*(x:ℚ)^3*sl-(normF m n:ℚ)^2*ej

#print axioms Tangent.int_cubic
#print axioms Tangent.no_int
end
end SigmaFlat

/-! The top two coefficients in the transition identity show that the two base slopes vanish together. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

def RowAt (x y a b u v h k s : ℚ) : Prop :=
  (b+s*k)*(y+s*v)^2+1=(a+s*h+1)*norm (x+s*u)

variable {X Y A B : ℚ}

lemma coeff (g : ∀ s : ℚ, RowAt X Y A B u v h k s) :
    k*v^2=h*u^2 ∧ B*v^2+2*k*Y*v=(A+1)*u^2+h*(2*X+1)*u ∧
    2*B*Y*v+k*Y^2=h*norm X+(A+1)*(2*X+1)*u := by
  unfold RowAt norm at *
  have p := g 1
  have m := g (-1)
  have z := g 0
  have q := g 2
  refine ⟨?_,?_,?_⟩
  · linear_combination (q-3*p+3*z-m)/6
  · linear_combination (p+m-2*z)/2
  · linear_combination (6*p-2*m-3*z-q)/6

lemma same (g : ∀ s : ℚ, RowAt X Y A B u v h k s)
    (pa : 0< A) (pb : 0< B) : u=0 ↔ v=0 := by
  obtain ⟨i,j,_⟩ := coeff g
  constructor
  · rintro rfl
    by_contra nv
    have nk : k=0 := (mul_eq_zero.mp (by simpa using i : k*v^2=0)).resolve_right
      (pow_ne_zero 2 nv)
    rw [nk] at j
    exact (mul_pos pb (sq_pos_of_ne_zero nv)).ne (by simpa using j.symm)
  rintro rfl
  by_contra nu
  have nh : h=0 := (mul_eq_zero.mp (by simpa using i.symm : h*u^2=0)).resolve_right
    (pow_ne_zero 2 nu)
  rw [nh] at j
  exact (mul_pos (by linarith : 0< A+1) (sq_pos_of_ne_zero nu)).ne (by simpa using j)

#print axioms coeff
#print axioms same
end
end SigmaFlat

/-! At the zero of the next base, the double factor fixes the two tangent equations. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

variable {X Y A B : ℚ}

lemma shifted (g : ∀ s : ℚ, RowAt X Y A B u v h k s) (t : ℚ) :
    ∀ s : ℚ, RowAt (X+t*u) (Y+t*v) (A+t*h) (B+t*k) u v h k s := by
  intro s
  unfold RowAt norm at *
  convert g (t+s) using 1 <;> ring

lemma at_root (g : ∀ s : ℚ, RowAt X 0 A B u v h k s) :
    (A+1)*norm X=1 ∧ h*norm X^2= -(2*X+1)*u := by
  have c : (A+1)*norm X=1 := by simpa [RowAt] using (g 0).symm
  have d := (coeff g).2.2
  refine ⟨c,?_⟩
  linear_combination -norm X*d-(2*X+1)*u*c

lemma tangent (g : ∀ s : ℚ, RowAt x y a b u v h k s) (t : ℚ)
    (r : (y:ℚ)+t*v=0) : Tangent x a u h (x+t*u) := by
  have f := shifted g t
  rw [r] at f
  obtain ⟨m,n⟩ := at_root f
  refine ⟨?_,n⟩
  linear_combination norm (x+t*u)*m-t*n

#print axioms shifted
#print axioms at_root
#print axioms tangent
end
end SigmaFlat

/-! Two consecutive affine identities through one admissible integer point force every base slope to vanish. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

lemma cubic_transfer (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (nu : u≠0) (nv : v≠0) : ∃ j : ℤ, 3*k*(y:ℚ)^3= -v*(j:ℚ) := by
  let t : ℚ := -y/v
  have r : (y:ℚ)+t*v=0 := by rw [show t=(-y:ℚ)/v from rfl,div_mul_cancel₀ _ nv]; ring
  obtain ⟨j,m⟩ := (tangent g t r).int_cubic
  refine ⟨j,?_⟩
  have e : (y:ℚ)= -(t*v) := eq_neg_of_add_eq_zero_left r
  rw [e]
  apply mul_left_cancel₀ nu
  linear_combination v*m-3*u*v*t^3*(coeff g).1

theorem two (g : ∀ s : ℚ, RowAt x y a b u v h k s)
    (f : ∀ s : ℚ, RowAt y z b c v w k l s)
    (pa : 0< a) (pb : 0< b) (pc : 0< c)
    (py : 0< y) (yo : Odd y) (bo : Odd b) (ny : ¬3∣y) :
    u=0 ∧ v=0 ∧ w=0 := by
  have i := same g (by exact_mod_cast pa) (by exact_mod_cast pb)
  have j := same f (by exact_mod_cast pb) (by exact_mod_cast pc)
  by_cases nv : v=0
  · exact ⟨i.mpr nv,nv,j.mp nv⟩
  obtain ⟨d,hd⟩ := cubic_transfer g (mt i.mp nv) nv
  have nw := mt j.mpr nv
  have r : (z:ℚ)+(-z/w)*w=0 := by rw [div_mul_cancel₀ _ nw]; ring
  exact ((tangent f _ r).no_int nv py pb yo bo ny d hd).elim

#print axioms cubic_transfer
#print axioms two
end
end SigmaFlat

/-! Four incidences imply an identity because the equation has degree at most three. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {x y z a b c : ℤ} {u v w h k l t : ℚ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/47583886fc5d1cd6d437f2e13443badd31c0e694/proofs/opg-extremal-4-neighbour-bootstrap-percolation-in-the-hypercube.R2.H1.lean#L147-L157 (via LTS Wiki)
private lemma eq_zero_of_four_roots {P : Polynomial ℚ} (hdeg : P.natDegree ≤ 3)
    (R : Finset ℚ) (hcard : 4 ≤ R.card) (hroots : ∀ r ∈ R, P.IsRoot r) :
    P = 0 := by
  by_contra hne
  have hsub : R.val ⊆ P.roots := by
    intro r hr
    exact (Polynomial.mem_roots hne).mpr (hroots r (Finset.mem_def.mpr hr))
  have hle : R.val ≤ P.roots := (Multiset.le_iff_subset R.nodup).mpr hsub
  have hc1 : R.card ≤ P.roots.card := Multiset.card_le_card hle
  have hc2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
  omega

variable {X₀ Y₀ A B : ℚ} {R : Finset ℚ}

theorem interpolate (sz : 4≤ R.card)
    (g : ∀ s ∈ R, RowAt X₀ Y₀ A B u v h k s) :
    ∀ s : ℚ, RowAt X₀ Y₀ A B u v h k s := by
  let P : Polynomial ℚ :=
    (C B+X*C k)*(C Y₀+X*C v)^2+1-
    (C A+X*C h+1)*((C X₀+X*C u)^2+(C X₀+X*C u)+1)
  have bound : P.natDegree≤3 := by
    unfold P
    compute_degree!
  have ev (s : ℚ) : P.eval s=0 ↔ RowAt X₀ Y₀ A B u v h k s := by
    simp [P,RowAt,norm,sub_eq_zero]
    rw [mul_comm k s,mul_comm v s,mul_comm h s,mul_comm u s]
  have zero := eq_zero_of_four_roots bound R sz (fun s h => (ev s).mpr (g s h))
  intro s
  exact (ev s).mp (by rw [zero,eval_zero])

theorem four (sz : 4≤ R.card)
    (g : ∀ s ∈ R, RowAt x y a b u v h k s)
    (f : ∀ s ∈ R, RowAt y z b c v w k l s)
    (pa : 0< a) (pb : 0< b) (pc : 0< c)
    (py : 0< y) (yo : Odd y) (bo : Odd b) (ny : ¬3∣y) :
    u=0 ∧ v=0 ∧ w=0 :=
  two (interpolate sz g) (interpolate sz f) pa pb pc py yo bo ny

#print axioms interpolate
#print axioms four
end
end SigmaFlat

/-! Three bases recover the entire record. Only the last two bases need to be primes. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {N : ℕ}

abbrev Vec := Fin 6 → ℚ

structure Record (N : ℕ) where
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  pa : 0< a
  pb : 0< b
  pc : 0< c
  py : y.Prime
  pz : z.Prime
  my : y%3=2
  mz : z%3=2
  yo : Odd y
  bo : Odd b
  nx : N< x
  ny : N< y
  nz : N< z
  size : a*x^2≤ N^5
  first : SigmaShape.Link x y a b
  second : SigmaShape.Link y z b c

def vec (r : Record N) : Vec := ![r.x,r.y,r.z,r.a,r.b,r.c]

lemma step_unique {x y a b d : ℕ} (p : 0< y)
    (i : SigmaShape.Link x y a b) (j : SigmaShape.Link x y a d) : b=d := by
  unfold SigmaShape.Link at *
  exact Nat.eq_of_mul_eq_mul_right (pow_pos p 2) (Nat.add_right_cancel (i.trans j.symm))

lemma unique (r s : Record N) (x : r.x=s.x) (y : r.y=s.y) (z : r.z=s.z) :
    vec r=vec s := by
  have e := s.size
  have f := s.first
  have g := s.second
  rw [←x] at e
  rw [←x,←y] at f
  rw [←y,←z] at g
  have a := SigmaShape.recover_unique r.nx r.ny r.nz r.py r.my r.pz r.mz
    r.size e r.first r.second f g
  rw [←a] at f
  have b := step_unique r.py.pos r.first f
  rw [←b] at g
  have c := step_unique r.pz.pos r.second g
  simp only [vec,x,y,z,a,b,c]

#print axioms step_unique
#print axioms unique
end
end SigmaFlat

/-! If four scalar parameters realize records, every point of the line has the same three base coordinates. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {N : ℕ}

def Realizes (N : ℕ) (w : Vec) : Prop := ∃ r : Record N, vec r=w

lemma read (r : Record N) (d : Vec) (s : ℚ)
    (g : Realizes N (vec r+s • d)) :
    RowAt r.x r.y r.a r.b (d 0) (d 1) (d 3) (d 4) s ∧
    RowAt r.y r.z r.b r.c (d 1) (d 2) (d 4) (d 5) s := by
  obtain ⟨t,h⟩ := g
  have eq (i : Fin 6) : vec r i+s*d i=vec t i := congrFun h.symm i
  have f : vec t 4*(vec t 1)^2+1=((vec t 3+1))*norm (vec t 0) := by
    change (t.b:ℚ)*t.y^2+1=(t.a+1)*((t.x:ℚ)^2+t.x+1)
    exact_mod_cast (show t.b*t.y^2+1=(t.a+1)*(t.x^2+t.x+1) from t.first)
  have e : vec t 5*(vec t 2)^2+1=((vec t 4+1))*norm (vec t 1) := by
    change (t.c:ℚ)*t.z^2+1=(t.b+1)*((t.y:ℚ)^2+t.y+1)
    exact_mod_cast (show t.c*t.z^2+1=(t.b+1)*(t.y^2+t.y+1) from t.second)
  rw [←eq 4,←eq 1,←eq 3,←eq 0] at f
  rw [←eq 5,←eq 2,←eq 4,←eq 1] at e
  unfold RowAt
  constructor
  · convert f using 1 <;> simp [vec]
  · convert e using 1 <;> simp [vec]

lemma fixed (r : Record N) (d : Vec) {R : Finset ℚ} (sz : 4≤ R.card)
    (g : ∀ s ∈ R, Realizes N (vec r+s • d)) :
    d 0=0 ∧ d 1=0 ∧ d 2=0 := by
  have i := r.my
  exact four sz (fun s h => (read r d s (g s h)).1)
    (fun s h => (read r d s (g s h)).2)
    (by exact_mod_cast r.pa) (by exact_mod_cast r.pb) (by exact_mod_cast r.pc)
    (by exact_mod_cast r.py.pos) (by exact_mod_cast r.yo) (by exact_mod_cast r.bo)
    (by omega)

#print axioms read
#print axioms fixed
end
end SigmaFlat

/-! Any rational affine line meets the box in at most three records, irrespective of its coefficients. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial SigmaRatio
open scoped Classical

variable {N : ℕ}

lemma centered (r : Record N) {d : Vec} (ne : d≠0)
    (R : Finset ℚ) (g : ∀ s ∈ R, Realizes N (vec r+s • d)) :
    R.card≤3 := by
  by_contra! sz
  obtain ⟨p,q,t⟩ := fixed r d sz g
  have m : R ⊆ {0} := by
    intro s hs
    obtain ⟨a,ha⟩ := g s hs
    have eq (i : Fin 6) (hi : d i=0) : vec a i=vec r i := by
      rw [ha,Pi.add_apply,Pi.smul_apply,hi,smul_zero,add_zero]
    have x : a.x=r.x := by simpa [vec] using eq 0 p
    have y : a.y=r.y := by simpa [vec] using eq 1 q
    have z : a.z=r.z := by simpa [vec] using eq 2 t
    have e : s • d=0 := by
      apply add_left_cancel (a:=vec r)
      rw [←ha,add_zero,unique a r x y z]
    exact mem_singleton.mpr ((smul_eq_zero.mp e).resolve_right ne)
  have h := card_le_card m
  simp at h
  omega

theorem three (P d : Vec) (ne : d≠0)
    (R : Finset ℚ) (g : ∀ s ∈ R, Realizes N (P+s • d)) :
    R.card≤3 := by
  rcases R.eq_empty_or_nonempty with e|⟨t,ht⟩
  · simp [e]
  obtain ⟨r,hr⟩ := g t ht
  let sub : ℚ ↪ ℚ := ⟨fun s => s-t,fun _ _ h => sub_left_inj.mp h⟩
  rw [←card_map (f:=sub)]
  apply centered r ne
  intro a ha
  obtain ⟨s,hs,rfl⟩ := mem_map.mp ha
  change Realizes N (vec r+(s-t) • d)
  rw [hr,sub_smul,add_assoc,add_sub_cancel]
  exact g s hs

#print axioms centered
#print axioms three
end
end SigmaFlat

/-! A rational scale with square plus linear term over a linear denominator has no finite pole. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {A B D E W Y P Q R : ℚ[X]}

lemma denom_unit (a : A≠0) (ad : A.natDegree≤1) (q : Q≠0)
    (cp : IsCoprime P Q) (e : P*(P+W*Q)*A=D*Q^2) : IsUnit Q := by
  have t : Q^2∣P*(P+W*Q)*A := e.symm ▸ dvd_mul_left _ _
  have j : Q^2∣A :=
    ((cp.mul_left (cp.add_mul_right_left W)).symm.pow_left).dvd_of_dvd_mul_left t
  have k := natDegree_le_of_dvd j a
  rw [natDegree_pow] at k
  rw [isUnit_iff_degree_eq_zero,degree_eq_natDegree q,show Q.natDegree=0 by omega]
  simp

lemma divide (a : A≠0) (ad : A.natDegree≤1) (q : Q≠0)
    (e : P*(P+W*Q)*A=D*Q^2) : Q∣P := by
  obtain ⟨U,V,p,r,h⟩ := extract_gcd P Q
  generalize gcd P Q = G at p r
  have g : G≠0 := fun z => q (by rw [r,z,zero_mul])
  have v : V≠0 := fun z => q (by rw [r,z,mul_zero])
  have rel : U*(U+W*V)*A=D*V^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 g)
    rw [p,r] at e
    linear_combination e
  have u := denom_unit a ad v ((gcd_isUnit_iff _ _).mp h) rel
  rw [p,r]
  exact mul_dvd_mul_left _ u.dvd

#print axioms denom_unit
#print axioms divide
end
end SigmaFlat

/-! Once the denominator cancels, the degree of the quadratic identity forces the scale to be affine. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {A B D E W Y P Q R : ℚ[X]}

lemma low (a : A≠0) (w : W.natDegree≤1) (d : D.natDegree≤3)
    (e : R*(R+W)*A=D) : R.natDegree≤1 := by
  by_contra! h
  have nr : R≠0 := by rintro rfl; simp at h
  have j := natDegree_add_eq_left_of_natDegree_lt (w.trans_lt h)
  have nw : R+W≠0 := by
    intro z
    rw [z,natDegree_zero] at j
    omega
  rw [←e,natDegree_mul (mul_ne_zero nr nw) a,natDegree_mul nr nw,j] at d
  omega

theorem linear_scale (a : A≠0) (ad : A.natDegree≤1) (w : W.natDegree≤1)
    (d : D.natDegree≤3) (q : Q≠0) (e : P*(P+W*Q)*A=D*Q^2) :
    ∃ i j : ℚ, P=Q*(C i*X+C j) := by
  obtain ⟨R,rfl⟩ := divide a ad q e
  have f : R*(R+W)*A=D := by
    apply mul_left_cancel₀ (pow_ne_zero 2 q)
    linear_combination e
  obtain ⟨i,j,h⟩ := exists_eq_X_add_C_of_natDegree_le_one (low a w d f)
  exact ⟨i,j,by rw [h]⟩

#print axioms low
#print axioms linear_scale
end
end SigmaFlat

/-! Eliminate the common reciprocal scale from two normalized cubic equations. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ}

structure Equations where
  W : ℚ[X]
  Y : ℚ[X]
  A : ℚ[X]
  B : ℚ[X]
  D : ℚ[X]
  E : ℚ[X]
  hw : W.natDegree≤1
  hy : Y.natDegree≤1
  ha : A.natDegree≤1
  hb : B.natDegree≤1
  hd : D.natDegree≤3
  he : E.natDegree≤3

namespace Equations

variable {f : Equations} {t s : ℚ}

def T (f : Equations) := (f.Y-f.W)*f.B
def P (f : Equations) := f.A*f.E-f.B*f.D
def Q (f : Equations) := f.A*f.T
def test (f : Equations) := f.P*(f.P+f.W*f.Q)-f.D*f.T*f.Q

structure Fit (f : Equations) (t s : ℚ) : Prop where
  a : f.A.eval t≠0
  b : f.B.eval t≠0
  w : f.Y.eval t≠f.W.eval t
  first : f.D.eval t=s*(s+f.W.eval t)*f.A.eval t
  second : f.E.eval t=s*(s+f.Y.eval t)*f.B.eval t

lemma Fit.reg (h : f.Fit t s) : f.Q.eval t≠0 := by
  simp only [Q,T,eval_mul,eval_sub]
  exact mul_ne_zero h.a (mul_ne_zero (sub_ne_zero.mpr h.w) h.b)

lemma Fit.scale (h : f.Fit t s) : f.P.eval t=f.Q.eval t*s := by
  simp only [P,Q,T,eval_mul,eval_sub,h.first,h.second]
  ring

lemma Fit.zero (h : f.Fit t s) : f.test.eval t=0 := by
  simp only [test,eval_mul,eval_sub,eval_add,h.scale,h.first]
  rw [show f.Q.eval t=f.A.eval t*f.T.eval t by rw [Q,eval_mul]]
  ring

lemma degree (f : Equations) : f.test.natDegree≤8 := by
  have t : f.T.natDegree≤2 :=
    natDegree_mul_le_of_le (natDegree_sub_le_of_le f.hy f.hw) f.hb
  have p : f.P.natDegree≤4 := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le f.ha f.he) (natDegree_mul_le_of_le f.hb f.hd)
  have q : f.Q.natDegree≤3 := natDegree_mul_le_of_le f.ha t
  exact natDegree_sub_le_of_le
    (natDegree_mul_le_of_le p (natDegree_add_le_of_le p (natDegree_mul_le_of_le f.hw q)))
    (natDegree_mul_le_of_le (natDegree_mul_le_of_le f.hd t) q)

end Equations

#print axioms Equations.Fit.scale
#print axioms Equations.Fit.zero
#print axioms Equations.degree
end
end SigmaFlat

/-! Nine distinct directions give an affine formula for the reciprocal scale. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ}

namespace Equations

variable {f : Equations}

lemma unique {t s r : ℚ} (h : f.Fit t s) (g : f.Fit t r) : s=r :=
  mul_left_cancel₀ h.reg (h.scale.symm.trans g.scale)

lemma vanishing (z : f.test=0) : f.P*(f.P+f.W*f.Q)*f.A=f.D*f.Q^2 := by
  have k : f.P*(f.P+f.W*f.Q)=f.D*f.T*f.Q := sub_eq_zero.mp z
  rw [k]
  unfold Q
  ring

theorem many {ι : Type} [Fintype ι] {t s : ι → ℚ}
    (m : 8< Fintype.card ι) (inj : Function.Injective t)
    (g : ∀ i, f.Fit (t i) (s i)) : ∃ a b : ℚ, ∀ i, s i=a*t i+b := by
  have z := f.test.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
    (fun i => (g i).zero) (f.degree.trans_lt m)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0< Fintype.card ι)
  have d : f.A≠0 := fun h => (g i).a (by rw [h,eval_zero])
  have q : f.Q≠0 := fun h => (g i).reg (by rw [h,eval_zero])
  obtain ⟨a,b,h⟩ := linear_scale d f.ha f.hw f.hd q (vanishing z)
  refine ⟨a,b,fun j => ?_⟩
  apply mul_left_cancel₀ (g j).reg
  rw [←(g j).scale,h,eval_mul,eval_add,eval_mul,eval_C,eval_X,eval_C]

end Equations

#print axioms Equations.unique
#print axioms Equations.many
end
end SigmaFlat

/-! In a plane the normalized coordinates are linear in a single directional parameter. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ}

def entry (p d : Vec) (i : Fin 6) : ℚ[X] := C (p i)+X*C (d i)

lemma entry_deg (p d : Vec) (i : Fin 6) : (entry p d i).natDegree≤1 := by
  unfold entry
  compute_degree!

def chart (p d : Vec) : Equations where
  W := entry p d 0
  Y := entry p d 1
  A := entry p d 0+entry p d 3
  B := entry p d 1+entry p d 4
  D := entry p d 4*entry p d 1^2-entry p d 3*entry p d 0^2
  E := entry p d 5*entry p d 2^2-entry p d 4*entry p d 1^2
  hw := entry_deg _ _ _
  hy := entry_deg _ _ _
  ha := natDegree_add_le_of_le (entry_deg _ _ _) (entry_deg _ _ _)
  hb := natDegree_add_le_of_le (entry_deg _ _ _) (entry_deg _ _ _)
  hd := by unfold entry;compute_degree!
  he := by unfold entry;compute_degree!

lemma scaled {x y a b : ℕ} {X Y A B s : ℚ} (g : SigmaShape.Link x y a b)
    (sx : X=s*x) (sy : Y=s*y) (sa : A=s*a) (sb : B=s*b) :
    B*Y^2-A*X^2=s*(s+X)*(X+A) := by
  have h : (b:ℚ)*y^2+1=(a+1)*((x:ℚ)^2+x+1) := by
    unfold SigmaShape.Link SigmaShape.tri at g
    exact_mod_cast g
  rw [sx,sy,sa,sb]
  linear_combination s^3*h

lemma fit {p d : Vec} {s t : ℚ} (r : Record N)
    (xy : r.x≠r.y) (ns : s≠0) (h : p+t • d=s • vec r) :
    (chart p d).Fit t s := by
  have e (i : Fin 6) : (entry p d i).eval t=s*vec r i := by
    simp only [entry,eval_add,eval_mul,eval_C,eval_X]
    exact congrFun h i
  constructor
  · change ((entry p d 0+entry p d 3).eval t)≠0
    rw [eval_add,e,e,←mul_add]
    apply mul_ne_zero ns
    change (r.x:ℚ)+r.a≠0
    have := r.pa
    positivity
  · change ((entry p d 1+entry p d 4).eval t)≠0
    rw [eval_add,e,e,←mul_add]
    apply mul_ne_zero ns
    change (r.y:ℚ)+r.b≠0
    have := r.pb
    positivity
  · change (entry p d 1).eval t≠(entry p d 0).eval t
    rw [e,e]
    exact fun he => xy (by simpa [vec] using (mul_left_cancel₀ ns he).symm)
  · simp only [chart,eval_mul,eval_add,eval_sub,eval_pow]
    exact scaled r.first (e 0) (e 1) (e 3) (e 4)
  · simp only [chart,eval_mul,eval_add,eval_sub,eval_pow]
    exact scaled r.second (e 1) (e 2) (e 4) (e 5)

#print axioms scaled
#print axioms fit
end
end SigmaFlat

/-! Normalize the first coordinate in a linear plane and recover an affine line when the reciprocal scale is affine. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ} {v : Fin 9 → Vec} {s t : Fin 9 → ℚ}

theorem param (V : Submodule ℚ Vec) (le : Module.finrank ℚ V≤2)
    (m : ∀ i, v i∈V) (x : ∀ i, v i 0≠0) :
    ∃ p d : Vec, ∃ t s : Fin 9 → ℚ, ∀ i, s i≠0 ∧ p+t i • d=s i • v i := by
  let pr : Vec →ₗ[ℚ] ℚ := LinearMap.proj (φ:=fun _ : Fin 6 => ℚ) 0
  let U := V ⊓ LinearMap.ker pr
  have lt : U< V := by
    refine lt_of_le_not_ge inf_le_left (fun c => ?_)
    have k := (Submodule.mem_inf.mp (c (m 0))).2
    exact x 0 (LinearMap.mem_ker.mp k)
  have h := Submodule.finrank_lt_finrank_of_lt lt
  obtain ⟨d,r⟩ := finrank_le_one_iff.mp (show Module.finrank ℚ U≤1 by omega)
  let s (i : Fin 9) := (v i 0)⁻¹
  let p := s 0 • v 0
  have b (i : Fin 9) : (s i • v i) 0=1 := inv_mul_cancel₀ (x i)
  have c (i : Fin 9) : s i • v i-p∈U := by
    refine ⟨V.sub_mem (V.smul_mem _ (m i)) (V.smul_mem _ (m 0)),LinearMap.mem_ker.mpr ?_⟩
    change (s i • v i) 0-(s 0 • v 0) 0=0
    rw [b i,b 0,sub_self]
  choose t ht using fun i => r ⟨_,c i⟩
  refine ⟨p,d.val,t,s,fun i => ⟨inv_ne_zero (x i),?_⟩⟩
  have e : t i • d.val=s i • v i-p := congrArg Subtype.val (ht i)
  rw [e,add_sub_cancel]

lemma back {p d : Vec} {a b : ℚ} (h : ∀ i, p+t i • d=s i • v i)
    (n : ∀ i, s i≠0) (e : ∀ i, s i=a*t i+b) :
    ∃ q : Vec, ∃ r : Fin 9 → ℚ, ∀ i, v i=v 0+r i • q := by
  refine ⟨d-a • v 0,fun i => (t i-t 0)/s i,fun i => ?_⟩
  apply (smul_right_inj (n i)).mp
  rw [smul_add,smul_smul,mul_div_cancel₀ _ (n i)]
  have j := h 0
  rw [←h i,e i]
  rw [e 0] at j
  rw [show p=(a*t 0+b) • v 0-t 0 • d from eq_sub_of_add_eq j]
  module

#print axioms param
#print axioms back
end
end SigmaFlat

/-! Eight records suffice in any linear plane. The records are unscaled tuples of bases and cofactors. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ} {v : Fin 9 → Vec} {s t : Fin 9 → ℚ}

def Good (N : ℕ) (w : Vec) : Prop := ∃ r : Record N, r.x≠r.y ∧ vec r=w

lemma no_nine (V : Submodule ℚ Vec) (le : Module.finrank ℚ V≤2)
    (m : ∀ i, v i∈V) (g : ∀ i, Good N (v i)) (inj : Function.Injective v) : False := by
  choose r ne eq using g
  have x (i : Fin 9) : v i 0≠0 := by
    rw [←eq i]
    have := (r i).nx
    change ((r i).x:ℚ)≠0
    exact_mod_cast (by omega : (r i).x≠0)
  obtain ⟨p,d,t,s,h⟩ := param V le m x
  have u (i : Fin 9) : (chart p d).Fit (t i) (s i) :=
    fit (r i) (ne i) (h i).1 (by rw [eq i];exact (h i).2)
  have it : Function.Injective t := by
    intro i j ht
    have e := u i
    rw [ht] at e
    have c := Equations.unique e (u j)
    apply inj
    apply (smul_right_inj (h i).1).mp
    rw [←(h i).2,ht,(h j).2,c]
  obtain ⟨a,b,hs⟩ := Equations.many (by simp) it u
  obtain ⟨q,z,e⟩ := back (fun i => (h i).2) (fun i => (h i).1) hs
  have qn : q≠0 := by
    rintro rfl
    have he := inj (show v 1=v 0 by simpa using e 1)
    exact (by decide : (1 : Fin 9)≠0) he
  have iz : Function.Injective z := by
    intro i j y
    apply inj
    exact (e i).trans (by rw [y];exact (e j).symm)
  have l := three (N:=N) (v 0) q qn (univ.image z) (by
    intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact ⟨r i,(eq i).trans (e i)⟩)
  rw [card_image_of_injective _ iz,card_univ,Fintype.card_fin] at l
  omega

theorem eight (N : ℕ) (V : Submodule ℚ Vec) (le : Module.finrank ℚ V≤2) :
    ∃ S : Finset Vec, S.card≤8 ∧ ∀ w∈V, Good N w → w∈S := by
  let T := {w : Vec | w∈V ∧ Good N w}
  have no (e : Fin 9 ↪ T) : False :=
    no_nine (v:=fun i => (e i).val) V le (fun i => (e i).property.1)
      (fun i => (e i).property.2) (fun _ _ h => e.injective (Subtype.ext h))
  have ft : T.Finite := by
    by_contra inf
    exact no (Fin.valEmbedding.trans (Set.Infinite.natEmbedding T inf))
  let := ft.fintype
  refine ⟨ft.toFinset,?_,fun _ m g => ft.mem_toFinset.mpr ⟨m,g⟩⟩
  rw [ft.card_toFinset]
  by_contra! lo
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 9)≤ Fintype.card T by rw [Fintype.card_fin];omega)
  exact no e

#print axioms no_nine
#print axioms eight
end
end SigmaFlat

/-! First differences of three successive prime pairs in a fixed plane. -/

namespace SigmaFlat
noncomputable section
open Finset Polynomial
open scoped Classical

variable {N : ℕ}

def tuple (a q : ℕ → ℕ) : Vec := ![q 0,q 1,q 2,a 0,a 1,a 2]

def Box (N : ℕ) (a q : ℕ → ℕ) : Prop :=
  (∀ i≤2, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
    a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) ∧
  (∀ i< 2, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

lemma Box.good {a q : ℕ → ℕ} (h : Box N a q) (n : 2≤ N) : Good N (tuple a q) := by
  obtain ⟨a0,q0,k,_,_,_,x,s⟩ := h.1 0 (by decide)
  obtain ⟨a1,q1,_,_,e,y,p,_⟩ := h.1 1 (by decide)
  obtain ⟨a2,q2,_,_,f,_,r,_⟩ := h.1 2 (by decide)
  have i : a 1*q 1^2+1=(a 0+1)*(q 0^2+q 0+1) := h.2 0 (by decide)
  have j : q 0≠q 1 := by
    intro eq
    rw [←eq] at i
    have d : q 0∣a 0 := by
      have z : a 0+q 0*((a 0+1)*(q 0+1))=q 0*(a 1*q 0) := by
        linarith only [i]
      exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr ⟨_,z⟩
    exact k ((Nat.prime_dvd_prime_iff_eq q0 a0).mp d).symm
  exact ⟨⟨q 0,q 1,q 2,a 0,a 1,a 2,a0.pos,a1.pos,a2.pos,q1,q2,e,f,
    q1.odd_of_ne_two (by omega),a1.odd_of_ne_two (by omega),x,p,r,s,i,h.2 1 (by decide)⟩,j,rfl⟩

def diff (v : Vec) : ℤ × ℤ :=
  ((v 1).num-(v 0).num,(v 4).num-(v 3).num)

theorem plane (n : 2≤ N) (V : Submodule ℚ Vec) (le : Module.finrank ℚ V≤2) :
    ∃ S : Finset (ℤ × ℤ), S.card≤8 ∧ ∀ a q, Box N a q → tuple a q∈V →
      ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0)∈S := by
  obtain ⟨T,b,g⟩ := eight N V le
  refine ⟨T.image diff,card_image_le.trans b,?_⟩
  intro a q h m
  exact mem_image.mpr ⟨_,g _ m (h.good n),by simp [diff,tuple]⟩

theorem affine (n : 2≤ N) (P d : Vec) (ne : d≠0) (R : Finset ℚ)
    (g : ∀ t∈R, ∃ a q, Box N a q ∧ tuple a q=P+t • d) : R.card≤3 := by
  apply three (N:=N) P d ne
  intro t ht
  obtain ⟨a,q,h,r⟩ := g t ht
  obtain ⟨u,_,s⟩ := h.good n
  exact ⟨u,s.trans r⟩

#print axioms Box.good
#print axioms plane
#print axioms affine
end
end SigmaFlat
