import SigmaUltralogAffineAll

/-! At a prime dividing both the next term and the relative derivative, two further polynomials vanish. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

def cross {T : Type} [CommRing T] (x a : T) := 2*x^2+x-a*(x+2)
def cubic {T : Type} [CommSemiring T] (x : T) := 2*x^3+4*x^2+6*x+3
def slope {T : Type} [CommSemiring T] (x : T) := 6*x^2+8*x+6
def disc {T : Type} [CommRing T] (m : T) := 12*m^3-76*m^2+216*m-27
def nextVal {T : Type} [CommSemiring T] (x a : T) := a*(x^2+x+1)+x^2+x

variable {T : Type} [Field T] {x a : T}

lemma vanish (e : nextVal x a=0) (h : cross x a=0) (xp : x≠0) : cubic x=0 := by
  apply mul_left_cancel₀ xp
  unfold nextVal at e
  unfold cross at h
  unfold cubic
  linear_combination (x+2)*e+(x^2+x+1)*h

lemma simple (e : cubic x=0) (pn : (15:T)≠0) : slope x≠0 := by
  intro f
  apply pn
  unfold cubic at e
  unfold slope at f
  linear_combination (-12*x-7)*e+(4*x^2+5*x+6)*f

lemma common (e : nextVal x a=0) (z : cubic x=0) : disc (a*x^2)=0 := by
  let G := x^2+x+1
  have one : (a+1)*G=1 := by unfold G;unfold nextVal at e;linear_combination e
  have gn : G≠0 := right_ne_zero_of_mul (one.symm ▸ one_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero 3 gn)
  have u : G*(a*x^2) = -x^3*(x+1) := by
    unfold G
    unfold nextVal at e
    linear_combination x^2*e
  let v := G*(a*x^2)
  have ex : G^3*disc (a*x^2) = 12*v^3-76*G*v^2+216*G^2*v-27*G^3 := by
    unfold disc v
    ring
  rw [ex,show v= -x^3*(x+1) from u]
  unfold G
  unfold cubic at z
  linear_combination -(2*x^3+4*x^2+6*x+3)*(3*x^6-3*x^5+10*x^4+5*x^3+10*x^2-3*x+3)*z

#print axioms vanish
#print axioms simple
#print axioms common
end
end SigmaRank

/-! Prime bases in a single transition and the two possible behaviors at the next prime. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}

structure Cell (N x a y b : ℕ) : Prop where
  level : 256≤ N
  px : x.Prime
  pa : a.Prime
  py : y.Prime
  bp : 0< b
  ne : x≠a
  low : N< x
  high : N< y
  cap : a*x^2≤ N^5
  eq : b*y^2=nextVal x a

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma big : 256< y := h0.level.trans_lt h0.high
lemma xbig : 256< x := h0.level.trans_lt h0.low
lemma xp : 0< x := h0.px.pos
lemma ap : 0< a := h0.pa.pos
lemma yp : 0< y := h0.py.pos

lemma next : nextVal x a=b*y^2 := h0.eq.symm

lemma xc : x.Coprime a := (Nat.coprime_primes h0.px h0.pa).mpr h0.ne

lemma yx : ¬y∣x := by
  intro h
  have yx := (Nat.prime_dvd_prime_iff_eq h0.py h0.px).mp h
  have dx : x∣nextVal x a := by rw [h0.next,yx];exact dvd_mul_of_dvd_right (dvd_pow_self x (by decide)) _
  have f := Nat.dvd_sub dx (show x∣x*(a*x+a+x+1) from dvd_mul_right ..)
  rw [show nextVal x a=x*(a*x+a+x+1)+a by unfold nextVal;ring,Nat.add_sub_cancel_left] at f
  exact h0.ne ((Nat.prime_dvd_prime_iff_eq h0.px h0.pa).mp f)

lemma nz : cross (x:ℤ) (a:ℤ)≠0 := by
  intro e
  have z : x∣2*a := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨2*x+1-a,?_⟩
    unfold cross at e
    push_cast
    linear_combination -e
  have p := h0.xc.dvd_of_dvd_mul_right z
  have u := Nat.le_of_dvd (by decide : 0<2) p
  have := h0.xbig
  omega

lemma exceptional (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    y∣cubic x ∧ (↑y:ℤ)∣disc (↑(a*x^2):ℤ) ∧ ¬ y∣slope x := by
  have : Fact y.Prime := ⟨h0.py⟩
  have e : nextVal (x:ZMod y) (a:ZMod y)=0 := by
    have r := congrArg (Nat.cast (R:=ZMod y)) h0.eq
    simpa [nextVal] using r.symm
  have z : cross (x:ZMod y) (a:ZMod y)=0 := by
    have f : (↑y:ℤ)∣cross (x:ℤ) (a:ℤ) := Int.natAbs_dvd_natAbs.mp d
    have k := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr f
    simpa [cross] using k
  have xp : (x:ZMod y)≠0 := fun f => h0.yx ((ZMod.natCast_eq_zero_iff ..).mp f)
  have w := vanish e z xp
  refine ⟨(ZMod.natCast_eq_zero_iff ..).mp ?_,
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ?_,?_⟩
  · simpa [cubic] using w
  · simpa [disc] using common e w
  have n : (15:ZMod y)≠0 := by
    have g : ¬ y∣15 := fun t => (by have := h0.big;omega : 15< y).not_ge
      (Nat.le_of_dvd (by decide) t)
    simpa using (ZMod.natCast_eq_zero_iff 15 y).not.mpr g
  intro hy
  apply simple w n
  simpa [slope] using (ZMod.natCast_eq_zero_iff ..).mpr hy
end Cell

#print axioms Cell.yx
#print axioms Cell.nz
#print axioms Cell.exceptional
end
end SigmaRank

/-! Both critical polynomials have positive values of order strictly below the sixteenth power of the next base. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}

def invariant (m : ℕ) := (disc (m:ℤ)).toNat

lemma invariant_pos {m : ℕ} (lm : 256≤ m) :
    0< disc (m:ℤ) ∧ disc (m:ℤ)≤228*(m:ℤ)^3 := by
  have l : (256:ℤ)≤ m := by exact_mod_cast lm
  have h := mul_le_mul_of_nonneg_right l (sq_nonneg (m:ℤ))
  have u := mul_le_mul_of_nonneg_right l (show 0≤(m:ℤ) by omega)
  unfold disc
  constructor <;> nlinarith [sq_nonneg (m:ℤ)]

lemma invariant_size (lm : 256≤ m) : 0< invariant m ∧ invariant m≤228*m^3 := by
  obtain ⟨l,h⟩ := invariant_pos lm
  rw [←Int.ofNat_lt,←Int.ofNat_le,invariant,Int.toNat_of_nonneg l.le]
  push_cast
  exact ⟨l,h⟩

lemma magnitude (hn : 256≤ N) (hy : N< y) (cap : m≤ N^5) :
    228*m^3< y^16 := by
  calc
    _ ≤ N*(N^5)^3 := by gcongr;omega
    _ = N^16 := by ring
    _ < _ := Nat.pow_lt_pow_left hy (by decide)

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma input_high : 256≤ a*x^2 := by
  have t := Nat.le_self_pow (by decide : 2≠0) x
  exact h0.xbig.le.trans (t.trans (Nat.le_mul_of_pos_left _ h0.ap))

lemma x_cap : x≤ N^5 :=
  (Nat.le_self_pow (by decide : 2≠0) _).trans ((Nat.le_mul_of_pos_left _ h0.ap).trans h0.cap)

lemma cube_bound : cubic x< y^16 := by
  apply lt_of_le_of_lt _ (magnitude h0.level h0.high h0.x_cap)
  have k := h0.px.one_lt
  have i := Nat.pow_le_pow_right h0.xp (by decide : 2≤3)
  have j := Nat.le_self_pow (by decide : 3≠0) x
  unfold cubic
  omega

lemma invariant_bound : invariant (a*x^2)< y^16 := by
  apply lt_of_le_of_lt (invariant_size h0.input_high).2
  exact magnitude h0.level h0.high h0.cap

lemma cast : (invariant (a*x^2):ℤ)=disc (↑(a*x^2):ℤ) :=
  Int.toNat_of_nonneg (invariant_pos h0.input_high).1.le
end Cell

#print axioms Cell.cube_bound
#print axioms Cell.invariant_bound
#print axioms Cell.cast
end
end SigmaRank

/-! At the exceptional prime the orders of the two critical polynomials are bounded. Their ratio with switched exponents is a unit. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}

def PowerPart (p v : ℕ) (e : Fin 16) :=
  0< e.val ∧ ∃ c : ℕ, p.Coprime c ∧ v=p^e.val*c

lemma exists_part (py : y.Prime) (vp : 0< v) (div : y∣v) (hi : v< y^16) :
    ∃ e, PowerPart y v e := by
  obtain ⟨j,c,n,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd vp.ne' y py.ne_one
  have lo : 0< j := by
    by_contra! z
    rw [show j=0 by omega,pow_zero,one_mul] at h
    exact n (h ▸ div)
  have le : y^j≤ v := Nat.le_of_dvd vp ⟨_,h⟩
  have ub : j<16 := by
    by_contra! fail
    exact hi.not_ge ((Nat.pow_le_pow_right py.pos fail).trans le)
  exact ⟨⟨j,ub⟩,lo,c,py.coprime_iff_not_dvd.mpr n,h⟩

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma orders (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ∃ j k : Fin 16, PowerPart y (cubic x) j ∧ PowerPart y (invariant (a*x^2)) k ∧
      y.Coprime (k.val*x*slope x) := by
  obtain ⟨d1,d2,n⟩ := h0.exceptional d
  rw [←h0.cast,Int.natCast_dvd_natCast] at d2
  obtain ⟨j,e⟩ := exists_part h0.py (by unfold cubic;positivity) d1 h0.cube_bound
  obtain ⟨k,f⟩ := exists_part h0.py (invariant_size h0.input_high).1 d2 h0.invariant_bound
  have ck : y.Coprime k.val := by
    apply h0.py.coprime_iff_not_dvd.mpr
    intro h
    have l := Nat.le_of_dvd f.1 h
    have z := h0.big
    omega
  exact ⟨j,k,e,f,(ck.mul_right (h0.py.coprime_iff_not_dvd.mpr h0.yx)).mul_right
    (h0.py.coprime_iff_not_dvd.mpr n)⟩
end Cell

#print axioms exists_part
#print axioms Cell.orders
end
end SigmaRank

/-! Four possible logarithmic functions for each free base, with the input product held fixed. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

inductive Chart where
  | base
  | other
  | next
  | critical (j k : Fin 16)
deriving DecidableEq, Fintype

def point {T : Type} [Field T] (x a : T) : Chart → T
  | .base => x
  | .other => a
  | .next => nextVal x a
  | .critical j k => cubic x^(k.val+1)/disc (a*x^2)^(j.val+1)

def factor {T : Type} [Field T] (x a : T) : Chart → T
  | .base => 1
  | .other => -2
  | .next => cross x a/nextVal x a
  | .critical _ k => ((k.val+1:ℕ):T)*x*slope x/cubic x

variable {x a y b N M r s t u v k j h m n : ℕ}

lemma cast_cubic (x : ℕ) : cubic (x:ℚ)=((cubic x:ℕ):ℚ) := by simp [cubic]
lemma cast_slope (x : ℕ) : slope (x:ℚ)=((slope x:ℕ):ℚ) := by simp [slope]
lemma cast_cross (x a : ℕ) : cross (x:ℚ) (a:ℚ)=((cross (x:ℤ) (a:ℤ):ℤ):ℚ) := by
  simp [cross]
lemma cast_next (x a : ℕ) : nextVal (x:ℚ) (a:ℚ)=((nextVal x a:ℕ):ℚ) := by simp [nextVal]

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma cast_disc : disc ((a:ℚ)*x^2)=(invariant (a*x^2):ℚ) := by
  have r := congrArg (Int.cast (R:=ℚ)) h0.cast
  simpa [disc] using r.symm

lemma point_ne (j : Chart) : point (x:ℚ) (a:ℚ) j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  have hp := (invariant_size h0.input_high).1
  cases j with
  | base | other => simp only [point]; positivity
  | next => simp only [point,nextVal]; positivity
  | critical i j =>
    rw [point,h0.cast_disc]
    unfold cubic
    positivity

lemma factor_ne (j : Chart) : factor (x:ℚ) (a:ℚ) j≠0 := by
  have xp := h0.xp
  have ap := h0.ap
  cases j with
  | base | other => norm_num [factor]
  | next =>
    rw [factor,cast_cross]
    exact div_ne_zero (Int.cast_ne_zero.mpr h0.nz) (h0.point_ne .next)
  | critical i j =>
    unfold factor cubic slope
    positivity
end Cell

#print axioms Cell.point_ne
#print axioms Cell.factor_ne
end
end SigmaRank

/-! Coprimality gives a unit at the chosen place. Equal weighted orders cancel in the critical chart. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}
variable {P : FinPlace ℚ}

lemma ord_strict {z : ℤ} (n : z≠0) (h : P.abv (z:ℚ)≠1) : 0< ord P z := by
  exact neg_pos.mpr (Real.log_neg (ord.pos P n) (lt_of_le_of_ne (ord.unit_bound P z) h))

lemma unit_of {z : ℤ} (h : 0< ord P (x:ℤ)) (n : z≠0) (c : IsCoprime (x:ℤ) z) :
    P.abv (z:ℚ)=1 := by
  by_contra bad
  obtain ⟨r,s,e⟩ := c
  have l := ord.linear P r s one_ne_zero e.symm
  rw [ord_one] at l
  exact l.not_gt (lt_min h (ord_strict n bad))

lemma unit_nat (h : 0< ord P (x:ℤ)) (n : 0< y) (c : x.Coprime y) :
    P.abv (y:ℚ)=1 := by
  rw [←Int.cast_natCast]
  exact unit_of h (by omega) (Int.isCoprime_iff_nat_coprime.mpr c)

lemma part_val {e : Fin 16} (h : 0< ord P (y:ℤ)) (z : 0< v) (f : PowerPart y v e) :
    P.abv (v:ℚ)=P.abv (y:ℚ)^e.val := by
  obtain ⟨_,c,co,r⟩ := f
  have cp : 0< c := Nat.pos_of_mul_pos_left (r ▸ z)
  rw [r,Nat.cast_mul,Nat.cast_pow,map_mul,map_pow,unit_nat h cp co,mul_one]

lemma switch_val {i j : Fin 16} (h : 0< ord P (y:ℤ)) (zp : 0< y)
    (sp : 0< s) (tp : 0< t) (u : PowerPart y s i) (v : PowerPart y t j) :
    P.abv ((s:ℚ)^j.val/(t:ℚ)^i.val)=1 := by
  have n := P.abv.pos (by exact_mod_cast zp.ne' : (y:ℚ)≠0)
  rw [map_div₀,map_pow,map_pow,part_val h sp u,part_val h tp v,←pow_mul,
    ←pow_mul,mul_comm i.val j.val,div_self (by positivity)]

#print axioms ord_strict
#print axioms unit_nat
#print axioms switch_val
end
end SigmaRank

/-! Away from a critical residue the numerator is a unit. One copy of the next prime pays for the whole support. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}
variable {P : FinPlace ℚ}

lemma fee_bound (z : ℚ) (v : Place ℚ) : fee z v≤ step v := by
  by_cases d : v.abv z=1
  · rw [fee_zero d]
    exact step_nonneg _
  exact (fee_eq d).le

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma regular (pos : 0< ord P (y:ℤ)) (d : ¬ y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ord P (y:ℤ)+fee (point (x:ℚ) a .next) P.place ≤ log (P.abv (factor (x:ℚ) a .next)) := by
  have u := unit_of pos h0.nz (Int.isCoprime_iff_nat_coprime.mpr
    (h0.py.coprime_iff_not_dvd.mpr d))
  have by0 : (b:ℤ)≠0 := by exact_mod_cast h0.bp.ne'
  have yy0 : (y:ℤ)≠0 := by exact_mod_cast h0.yp.ne'
  have limit : step P.place≤ ord P y := by
    apply ord.nonunit P yy0
    intro h
    rw [ord,h,Real.log_one,neg_zero] at pos
    exact lt_irrefl _ pos
  have p := P.abv.pos (show ((b*y^2:ℕ):ℚ)≠0 by exact_mod_cast (Nat.mul_pos h0.bp
    (pow_pos h0.yp 2)).ne')
  have z := ord.sq P by0 yy0
  rw [factor,cast_next,h0.next,cast_cross,map_div₀,u,Real.log_div one_ne_zero p.ne',
    Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) (b*y^2)]
  change _ ≤ ord P ((b*y^2:ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_pow,z]
  linarith [fee_bound (point (x:ℚ) a .next) P.place,ord.nonneg P (b:ℤ)]
end Cell

#print axioms fee_bound
#print axioms Cell.regular
end
end SigmaRank

/-! Local gain at every finite place, including ramification. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {x a y b N M r s t u v k j h m n : ℕ}
variable {P : FinPlace ℚ}

def Pays (P : FinPlace ℚ) (x a y : ℕ) (i : Chart) :=
  ord P (y:ℤ)+fee (point (x:ℚ) a i) P.place ≤ log (P.abv (factor (x:ℚ) a i))

namespace Cell
variable (h0 : Cell N x a y b)
include h0

lemma special (pos : 0< ord P (y:ℤ)) (d : y∣(cross (x:ℤ) (a:ℤ)).natAbs) :
    ∃ i, Pays P x a y i := by
  obtain ⟨j,k,hj,hk,co⟩ := h0.orders d
  have jp := hj.1
  have kp := hk.1
  let J : Fin 16 := ⟨j.val-1,by omega⟩
  let K : Fin 16 := ⟨k.val-1,by omega⟩
  have je : J.val+1=j.val := by dsimp [J];omega
  have ke : K.val+1=k.val := by dsimp [K];omega
  have cp : 0< cubic x := by unfold cubic;positivity
  have fp : 0< k.val*x*slope x := by
    have := h0.xp
    unfold slope
    positivity
  refine ⟨.critical J K,?_⟩
  have hv : P.place.abv (point (x:ℚ) a (.critical J K))=1 := by
    rw [point,je,ke,cast_cubic,h0.cast_disc]
    exact switch_val pos h0.yp cp (invariant_size h0.input_high).1 hj hk
  have gain := mark_order P co (h0.exceptional d).1 cp fp pos
  rw [Pays,fee_zero hv,add_zero,factor,ke,cast_cubic,cast_slope]
  simpa only [Nat.cast_mul] using gain

lemma price (P : FinPlace ℚ) : ∃ i, Pays P x a y i := by
  by_cases pos : 0< ord P (y:ℤ)
  · by_cases d : y∣(cross (x:ℤ) (a:ℤ)).natAbs
    · exact h0.special pos d
    exact ⟨.next,h0.regular pos d⟩
  have le := le_of_not_gt pos
  by_cases good : P.abv (x:ℚ)=1
  · refine ⟨.base,?_⟩
    rw [Pays,point,factor,fee_zero (v:=P.place) good,add_zero,map_one,Real.log_one]
    exact le
  have px := ord_strict (by exact_mod_cast h0.xp.ne' : (x:ℤ)≠0)
    (by rw [Int.cast_natCast];exact good : P.abv (((x:ℤ):ℚ))≠1)
  have pr : x.Coprime 2 := by
    apply h0.px.coprime_iff_not_dvd.mpr
    intro d
    have z := Nat.le_of_dvd (by decide : 0<2) d
    have := h0.xbig
    omega
  have tw : P.abv (2:ℚ)=1 := by simpa using unit_nat px (by decide) pr
  refine ⟨.other,?_⟩
  rw [Pays,point,factor,fee_zero (v:=P.place) (unit_nat px h0.ap h0.xc),add_zero,
    map_neg_eq_map,tw,Real.log_one]
  exact le
end Cell

#print axioms Cell.special
#print axioms Cell.price
end
end SigmaRank

/-! Use the support of the first term once and otherwise sum single coordinate costs. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I T A : Type} [Field T]
variable {X d w : ℕ}

def coords (X : T) (x a : I → T) (c : I → Chart) (j : Option I) : T :=
  j.elim X (fun i => point (x i) (a i) (c i))

def volume [Fintype I] (x a : I → T) (c : I → Chart) : T :=
  ∏ i, factor (x i) (a i) (c i)

variable [Fintype I]

lemma sum_fees (v : FinPlace ℚ) (f : Option I → ℚ) (paid : v.abv (d:ℚ)=1 → v.abv (f none)=1) :
    penalty v.place f ≤ fee (d:ℚ) v.place + ∑ i, fee (f (some i)) v.place := by
  by_cases ok : ∀ i, v.abv (f (some i))=1
  · refine le_trans (baseline v f (d:=d) ?_) (le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => fee_nn ..))
    intro h j
    cases j
    · exact paid h
    exact ok _
  push Not at ok
  obtain ⟨i,hi⟩ := ok
  have one := Finset.single_le_sum (f:=fun j => fee (f (some j)) v.place)
    (fun j _ => fee_nn ..) (Finset.mem_univ i)
  rw [fee_eq (v:=v.place) hi] at one
  exact (penalty_le ..).trans (one.trans (le_add_of_nonneg_left (fee_nn ..)))

lemma covers (v : FinPlace ℚ) (dvd : X∣d^2) (h : v.abv (d:ℚ)=1) : v.abv (X:ℚ)=1 := by
  exact unit_dvd v dvd (by rw [Nat.cast_pow,map_pow,h,one_pow])

lemma select_bound [Finite A] (F : A → I → ℚ) (J : A → ℚ) (fnz : ∀ k i, F k i≠0)
    (dp : 0< d) (pick : ∀ v, ∃ k, benefit w d 1 v ≤ log (v.abv (J k))-penalty v (F k))
    (L : ℝ) (h : ∀ sel : Place ℚ → A, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (J (sel v))) - penalty v (F (sel v))) ≤ L) :
    log (w:ℝ)-log (rad d:ℝ) ≤ L := by
  choose sel hs using pick
  have left : HasMean (benefit w d 1) (log (w:ℝ)-SigmaUltralog.cost (d:ℚ)) := by
    have m := (((hasMean_arch (P:=Place ℚ) (log (w:ℝ))).sub
      (hasMean_log (w:ℚ))).add (hasMean_log (1:ℚ))).sub
      (fee_mean (by exact_mod_cast dp.ne' : (d:ℚ)≠0))
    rw [sub_zero,add_zero] at m
    exact m
  have right : HasMean (fun v => log (v.abv (J (sel v)))-penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v)))-penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty fnz sel),rfl⟩
  exact (sub_le_sub_left (cost_rad dp) _).trans ((left.le right hs).trans (h sel))

#print axioms sum_fees
#print axioms covers
#print axioms select_bound
end
end SigmaRank

/-! At a finite place, choose the chart separately for each column and multiply their gains. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} [Fintype I] {X d N : ℕ}
variable {x a y b : I → ℕ}


def inputs (X : ℕ) (x a : I → ℕ) :=
  coords (X:ℚ) (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

def weights (x a : I → ℕ) :=
  volume (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

lemma ord_prod (v : FinPlace ℚ) (h : ∀ i,0< y i) :
    ord v (↑(∏ i, y i):ℤ)=∑ i, ord v (↑(y i)) := by
  simp only [ord,Int.cast_natCast]
  rw [Nat.cast_prod,map_prod]
  rw [Real.log_prod,Finset.sum_neg_distrib]
  intro i _
  exact (v.abv.pos (by exact_mod_cast (h i).ne' : (y i:ℚ)≠0)).ne'

lemma batch (g : ∀ i, Cell N (x i) (a i) (y i) (b i)) (dvd : X∣d^2) (v : FinPlace ℚ) :
    ∃ c, ord v (↑(∏ i, y i):ℤ)-fee (d:ℚ) v.place ≤
      log (v.abv (weights x a c))-penalty v.place (inputs X x a c) := by
  choose c hc using fun i => (g i).price v
  refine ⟨c,?_⟩
  have p := sum_fees v (inputs X x a c) (covers v dvd)
  have z := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (show
    ord v (y i)+fee (inputs X x a c (some i)) v.place ≤
      log (v.abv (factor (x i:ℚ) (a i) (c i))) from hc i)
  rw [Finset.sum_add_distrib] at z
  unfold weights volume
  rw [ord_prod v (fun i => (g i).yp),map_prod,Real.log_prod]
  · linarith only [p,z]
  intro i _
  exact (v.abv.pos ((g i).factor_ne (c i))).ne'

#print axioms ord_prod
#print axioms batch
end
end SigmaRank

/-! The lower estimate for the sum of local logarithmic Jacobians. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} [Fintype I] {X d N : ℕ}
variable {x a y b : I → ℕ}


lemma alternatives (g : ∀ i, Cell N (x i) (a i) (y i) (b i)) (dvd : X∣d^2)
    (v : Place ℚ) : ∃ c, benefit (∏ i, y i) d 1 v ≤
      log (v.abv (weights x a c))-penalty v (inputs X x a c) := by
  let w := ∏ i, y i
  cases v with
  | inf v =>
    refine ⟨fun _ => .base,?_⟩
    have z : weights x a (fun _ => .base)=1 := by simp [weights,volume,factor]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact batch g dvd v

def profit (d : ℕ) (y : I → ℕ) := log ((∏ i, y i:ℕ):ℝ)-log (rad d:ℝ)

lemma lower (g : ∀ i, Cell N (x i) (a i) (y i) (b i)) (dvd : X∣d^2)
    (xp : 0< X) (dp : 0< d) (L : ℝ)
    (h : ∀ sel : Place ℚ → I → Chart, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (weights x a (sel v))) - penalty v (inputs X x a (sel v))) ≤ L) :
    profit d y ≤ L := by
  apply select_bound (inputs X x a) (weights x a) _ dp (alternatives g dvd) L h
  intro c j
  cases j with
  | none => exact (show (X:ℚ)≠0 by exact_mod_cast xp.ne')
  | some i => exact (g i).point_ne (c i)

#print axioms alternatives
#print axioms lower
end
end SigmaRank

/-! Evaluate the relative logarithmic derivatives at fixed input. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] [CharZero K] {x a : K}
variable (δ : Derivation ℚ K K)

def ld (x : K) : K := δ x/x

lemma ld_mul (hx : x≠0) (ha : a≠0) : ld δ (a*x)=ld δ a+ld δ x := by
  simp only [ld,δ.leibniz,smul_eq_mul]
  field_simp
  ring

lemma ld_div (hx : x≠0) (ha : a≠0) : ld δ (a/x)=ld δ a-ld δ x := by
  simp only [ld,δ.leibniz_div,smul_eq_mul]
  field_simp

lemma ld_pow (hx : x≠0) (n : ℕ) : ld δ (x^n)=n*ld δ x := by
  induction n with
  | zero => simp [ld]
  | succ n ih => rw [pow_succ,ld_mul δ hx (pow_ne_zero _ hx),ih,Nat.cast_succ];ring

lemma at_fixed (hx : x≠0) (ha : a≠0) (fixed : δ (a*x^2)=0) :
    ld δ a=(-2)*ld δ x := by
  have z : ld δ (a*x^2)=0 := by rw [ld,fixed,zero_div]
  rw [ld_mul δ (pow_ne_zero _ hx) ha,ld_pow δ hx] at z
  push_cast at z
  linear_combination z

lemma next_diff (hx : x≠0) (ha : a≠0) (fixed : δ (a*x^2)=0) :
    δ (nextVal x a)=cross x a*ld δ x := by
  have z := at_fixed δ hx ha fixed
  rw [ld,div_eq_iff ha] at z
  have w : δ x=ld δ x*x := by rw [ld,div_mul_cancel₀ _ hx]
  unfold nextVal cross
  simp only [δ.leibniz,δ.leibniz_pow,map_add,δ.map_one_eq_zero,nsmul_eq_mul,smul_eq_mul,z,w]
  norm_num
  ring

#print axioms ld_pow
#print axioms at_fixed
#print axioms next_diff
end
end SigmaRank

/-! The critical chart retains its logarithmic slope because the denominator only depends on the input. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] [CharZero K] {x a : K}
variable (δ : Derivation ℚ K K)

lemma diff_cubic (x : K) : δ (cubic x)=slope x*δ x := by
  unfold cubic slope
  simp only [map_add,δ.leibniz,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
  norm_num [show δ 2=0 by simpa using δ.map_natCast 2,
    show δ 4=0 by simpa using δ.map_natCast 4,
    show δ 6=0 by simpa using δ.map_natCast 6,
    show δ 3=0 by simpa using δ.map_natCast 3]
  ring

lemma diff_disc {t : K} (h : δ t=0) : δ (disc t)=0 := by
  unfold disc
  simp only [map_add,map_sub,δ.leibniz,δ.leibniz_pow,smul_eq_mul,nsmul_eq_mul,h]
  norm_num [show δ 12=0 by simpa using δ.map_natCast 12,
    show δ 76=0 by simpa using δ.map_natCast 76,
    show δ 216=0 by simpa using δ.map_natCast 216,
    show δ 27=0 by simpa using δ.map_natCast 27]

lemma diff_point (ok : ∀ j, point x a j≠0) (fixed : δ (a*x^2)=0) (j : Chart) :
    ld δ (point x a j)=factor x a j*ld δ x := by
  have hx : x≠0 := ok .base
  have ha : a≠0 := ok .other
  cases j with
  | base => rw [point,factor,one_mul]
  | other => exact at_fixed δ hx ha fixed
  | next =>
    rw [point,factor,ld,next_diff δ hx ha fixed]
    ring
  | critical j k =>
    have n := ok (.critical j k)
    rw [point] at n
    have cn : cubic x≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),zero_div]
    have dn : disc (a*x^2)≠0 := by
      intro h
      apply n
      rw [h,zero_pow (by omega),div_zero]
    have z : ld δ (disc (a*x^2))=0 := by rw [ld,diff_disc δ fixed,zero_div]
    rw [point,factor,ld_div δ (pow_ne_zero _ dn) (pow_ne_zero _ cn),ld_pow δ cn,ld_pow δ dn,
      z,mul_zero,sub_zero,ld,diff_cubic,ld]
    field_simp

#print axioms diff_cubic
#print axioms diff_disc
#print axioms diff_point
end
end SigmaRank

/-! Independence follows by considering the last nonzero coefficient in a finite relation. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Set
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

theorem by_time (t : I → ℕ) (v : I → V) (ht : Function.Injective t)
    (S : I → Submodule K V) (h : ∀ i, v i∉ S i) (before : ∀ i j, t j< t i → v j∈ S i) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s f eq i hi
  by_contra bad
  let active := s.filter (fun j => f j≠0)
  have hit : i∈active := Finset.mem_filter.mpr ⟨hi,bad⟩
  obtain ⟨m,hm,ge⟩ := active.exists_max_image t ⟨i,hit⟩
  obtain ⟨ms,mnz⟩ := Finset.mem_filter.mp hm
  rw [←Finset.sum_erase_add _ _ ms] at eq
  have lower : ∑ j ∈ s.erase m,f j • v j ∈ S m := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    by_cases z : f j=0
    · rw [z,zero_smul];exact Submodule.zero_mem _
    have le := ge j (Finset.mem_filter.mpr ⟨mem,z⟩)
    exact Submodule.smul_mem _ _ (before m j (lt_of_le_of_ne le (fun e => ne (ht e))))
  apply h m
  apply ((S m).smul_mem_iff mnz).mp
  rw [eq_neg_of_add_eq_zero_right eq]
  exact Submodule.neg_mem _ lower

#print axioms by_time
end
end SigmaRank

/-! Select the first vector and each subsequent one that is outside its predecessors' span. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Set
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

variable (K) (h : V) (x : Fin k → V)

def earlier (t : ℕ) := Submodule.span K (insert h (x '' {i | i.val < t}))

def free := {i : Fin k | x i ∉ earlier K h x i.val}

def picked (j : Option (free K h x)) : V := j.elim h (fun i => x i.val)

def time (j : Option (free K h x)) : ℕ := j.elim 0 (fun i => i.val.val+1)

def initial (j : Option (free K h x)) : Submodule K V :=
  j.elim ⊥ (fun i => earlier K h x i.val.val)

theorem picked_li (hn : h≠0) : LinearIndependent K (picked K h x) := by
  apply by_time (time K h x) _ _ (initial K h x)
  · intro j
    cases j with
    | none => exact fun e => hn (Submodule.mem_bot K |>.mp e)
    | some i => exact i.property
  · intro i j lt
    cases i with
    | none => exact False.elim ((Nat.not_lt_zero _) lt)
    | some i =>
      cases j with
      | none => exact Submodule.subset_span (mem_insert ..)
      | some j =>
        have r : j.val.val+1< i.val.val+1 := lt
        exact Submodule.subset_span (mem_insert_of_mem _ ⟨j.val,Nat.lt_of_succ_lt_succ r,rfl⟩)
  intro i j
  cases i <;> cases j <;> simp [time,Subtype.ext_iff,Fin.ext_iff]

#print axioms picked_li
end
end SigmaRank

/-! A subspace containing the chosen entries of any prefix contains every entry of the prefix. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Set
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

variable (K) (h : V) (x : Fin k → V)

theorem to_span (S : Submodule K V) (hs : h∈S) (t : ℕ)
    (g : ∀ i : free K h x, i.val.val < t → x i.val∈S) :
    earlier K h x t ≤ S := by
  induction t with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨i,hi,rfl⟩)
    · exact hs
    exact False.elim (Nat.not_lt_zero i.val hi)
  | succ t ih =>
    have p := ih fun i l => g i (by omega)
    apply Submodule.span_le.mpr
    rintro _ (rfl|⟨i,hi,rfl⟩)
    · exact hs
    change i.val < t+1 at hi
    by_cases l : i.val < t
    · exact p (Submodule.subset_span (mem_insert_of_mem _ ⟨i,l,rfl⟩))
    by_cases f : x i∈ earlier K h x i.val
    · rw [show i.val=t by omega] at f
      exact p f
    exact g ⟨i,f⟩ hi

theorem picked_top (full : Submodule.span K (insert h (range x))=⊤) :
    ⊤ ≤ Submodule.span K (range (picked K h x)) := by
  rw [←full]
  have le := to_span K h x (Submodule.span K (range (picked K h x)))
    (Submodule.subset_span ⟨none,rfl⟩) k fun i _ => Submodule.subset_span ⟨some i,rfl⟩
  apply le_trans _ le
  apply Submodule.span_mono
  rintro _ (rfl|⟨i,rfl⟩)
  · exact mem_insert ..
  exact mem_insert_of_mem _ ⟨i,i.isLt,rfl⟩

theorem chron_basis (hn : h≠0) (full : Submodule.span K (insert h (range x))=⊤) :
    ∃ b : Basis (Option (free K h x)) K V, b none=h ∧ ∀ i, b (some i)=x i.val := by
  refine ⟨Basis.mk (picked_li K h x hn) (picked_top K h x full),?_⟩
  rw [Basis.coe_mk]
  exact ⟨rfl,fun _ => rfl⟩

#print axioms to_span
#print axioms picked_top
#print axioms chron_basis
end
end SigmaRank

/-! The initial column is unchanged. All other columns have known diagonal entries. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

open Set
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V] {k : ℕ}

theorem tri [LinearOrder I] [Fintype I] (b : Basis (Option I) K V)
    (v : Option I → V) (f : I → K) (z : v none=b none)
    (step : ∀ i j : I, j≤ i →
      b.coord (some i) (v (some j))=f j*b.coord (some i) (b (some j))) :
    b.det v=∏ i, f i := by
  let o : LinearOrder (Option I) := WithBot.linearOrder
  let : LT (Option I) := o.toLT
  have t : (b.toMatrix v).IsUpperTriangular := by
    intro i j lt
    cases i with
    | none => exact False.elim (not_lt_bot (a:=(show WithBot I from j)) lt)
    | some i =>
      cases j with
      | none => simp [Basis.toMatrix_apply,z]
      | some j =>
        have l : j< i := WithBot.coe_lt_coe.mp lt
        rw [Basis.toMatrix_apply,←Basis.coord_apply,step i j l.le]
        simp [Basis.coord_apply,l.ne]
  rw [Basis.det_apply,Matrix.det_of_isUpperTriangular t,Fintype.prod_option]
  have hn : b.toMatrix v none none=1 := by simp [Basis.toMatrix_apply,z]
  rw [hn,one_mul]
  apply Finset.prod_congr rfl
  intro i _
  rw [Basis.toMatrix_apply,←Basis.coord_apply,step i i le_rfl]
  simp [Basis.coord_apply]

#print axioms tri
end
end SigmaRank

/-! The input of a row is killed by any derivation killing the initial value and the preceding bases. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] [CharZero K] {k : ℕ}
variable {X : ℕ → K} {x a : Fin k → K}

structure Path (X : ℕ → K) (x a : Fin k → K) : Prop where
  first : X 0≠0
  cur : ∀ i : Fin k, X i.val=a i*x i^2
  nxt : ∀ i : Fin k, X (i.val+1)=nextVal (x i) (a i)
  pts : ∀ i j, point (x i) (a i) j ≠ 0

variable (L : Ω[K⁄ℚ] →ₗ[K] K)
lemma coord_ld (t : K) : L (dlog ℚ t)=ld (L.compDer (D ℚ K)) t := by
  rw [dlog,map_smul,smul_eq_mul,ld,div_eq_inv_mul]
  rfl

lemma Path.fixed (r : Path X x a) (z : L (dlog ℚ (X 0))=0)
    (i : Fin k) (g : ∀ j : Fin k, j.val< i.val → L (dlog ℚ (x j))=0) :
    L.compDer (D ℚ K) (a i*x i^2)=0 := by
  let δ := L.compDer (D ℚ K)
  have start : δ (X 0)=0 := by
    rw [coord_ld,ld,div_eq_zero_iff] at z
    exact z.resolve_right r.first
  have h : ∀ t≤ i.val, δ (X t)=0 := by
    intro t
    induction t with
    | zero => exact fun _ => start
    | succ t ih =>
      intro lt
      let j : Fin k := ⟨t,lt_of_lt_of_le (Nat.lt_of_succ_le lt) i.isLt.le⟩
      have f : δ (a j*x j^2)=0 := by rw [←r.cur];exact ih (by omega)
      have u : ld δ (x j)=0 := by rw [←coord_ld];exact g j (Nat.lt_of_succ_le lt)
      rw [show X (t+1)=_ from r.nxt j,next_diff δ (x:=x j) (a:=a j)
        (r.pts j .base) (r.pts j .other) f,u,mul_zero]
  rw [←r.cur]
  exact h i.val le_rfl

#print axioms coord_ld
#print axioms Path.fixed
end
end SigmaRank

/-! Put the logarithmic derivatives in chronological order and take the determinant. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] [CharZero K] {k : ℕ}
variable {X : ℕ → K} {x a : Fin k → K}

abbrev selected (X : ℕ → K) (x : Fin k → K) :=
  ↥(free K (dlog ℚ (X 0)) (dlog ℚ ∘ x))

variable (b : Basis (Option (selected X x)) K Ω[K⁄ℚ])
variable (h : b none=dlog ℚ (X 0)) (p : ∀ i, b (some i)=dlog ℚ (x i.val))
include h p

lemma kills (i : selected X x) :
    earlier K (dlog ℚ (X 0)) (dlog ℚ ∘ x) i.val.val ≤ LinearMap.ker (b.coord (some i)) := by
  apply to_span
  · rw [LinearMap.mem_ker,←h]
    simp [Basis.coord_apply]
  intro j lt
  have ne : j≠i := by
    intro eq
    subst j
    exact lt_irrefl _ lt
  rw [LinearMap.mem_ker,Function.comp_apply,←p]
  simp [Basis.coord_apply,ne]

lemma Path.diagonal (r : Path X x a) (c : selected X x → Chart) :
    b.det (fun j => dlog ℚ (coords (X 0) (x ∘ Subtype.val) (a ∘ Subtype.val) c j))=
      volume (x ∘ Subtype.val) (a ∘ Subtype.val) c := by
  apply tri b _ _ h.symm
  intro i j le
  let L := b.coord (some i)
  have z : L (dlog ℚ (X 0))=0 := by rw [←h];simp [L,Basis.coord_apply]
  have f := r.fixed L z j.val (by
    intro t lt
    have u : t.val< i.val.val := lt_of_lt_of_le lt le
    exact LinearMap.mem_ker.mp ((kills b h p i)
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨t,u,rfl⟩))))
  rw [p]
  change L (dlog ℚ (point (x j.val) (a j.val) (c j))) = _ * L (dlog ℚ (x j.val))
  rw [coord_ld,coord_ld,diff_point _ (r.pts j.val) f]
  rfl

#print axioms kills
#print axioms Path.diagonal
end
end SigmaRank

/-! The rational charts specialize to the same ultrafield elements as their coordinatewise evaluations. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : K} {s t : ℕ → ℚ}

lemma transport_point (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (j : Chart) :
    φ (point x a j)=liftQ u (fun i => point (s i) (t i) j) := by
  cases j with
  | base => exact ex
  | other => exact ea
  | next =>
    change φ (nextVal x a)=liftQ u (nextVal s t)
    simp only [nextVal,map_add,map_mul,map_pow,map_one,ex,ea]
  | critical j k =>
    change φ (cubic x^(k.val+1)/disc (a*x^2)^(j.val+1))=
      liftQ u (cubic s^(k.val+1)/disc (t*s^2)^(j.val+1))
    simp only [map_div₀,cubic,disc,map_pow,map_mul,map_add,map_sub,map_ofNat,ex,ea,liftQ,mk_div]

lemma transport_factor (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (j : Chart) :
    φ (factor x a j)=liftQ u (fun i => factor (s i) (t i) j) := by
  cases j with
  | base => change φ 1=liftQ u 1;simp
  | other => change φ (-2)=liftQ u (-2);simp only [map_neg,map_ofNat]
  | next =>
    change φ (cross x a/nextVal x a)=liftQ u (cross s t/nextVal s t)
    simp only [map_div₀,cross,nextVal,map_pow,map_mul,map_add,map_sub,map_one,map_ofNat,ex,ea,liftQ,mk_div]
  | critical j k =>
    change φ (((k.val+1:ℕ):K)*x*slope x/cubic x)=
      liftQ u (((k.val+1:ℕ):ℕ → ℚ)*s*slope s/cubic s)
    simp only [map_div₀,slope,cubic,map_pow,map_mul,map_add,map_ofNat,map_natCast,ex,liftQ,mk_div]

#print axioms transport_point
#print axioms transport_factor
end
end SigmaRank

/-! Transport every entry of a chart and the full product of its slopes. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ}

lemma transport_coords (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) (j : Option I) :
    φ (coords X x a c j)=liftQ u (fun i => inputs (q i) (s i) (t i) c j) := by
  cases j with
  | none => exact ez
  | some j =>
    exact transport_point (s:=fun i => (s i j:ℚ)) (t:=fun i => (t i j:ℚ))
      (ex j) (ea j) (c j)

lemma transport_volume [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) :
    φ (volume x a c)=liftQ u (fun i => weights (s i) (t i) c) := by
  have e : (fun i => weights (s i) (t i) c)=
      ∏ j, (fun i => factor (s i j:ℚ) (t i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [volume,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact transport_factor (ex j) (ea j) (c j)

lemma nonzero {q : ℕ → ℚ} {w : K} (eq : φ w=liftQ u q) (nz : ∀ i,q i≠0) : w≠0 :=
  (map_ne_zero φ).mp (eq.symm ▸ mk_ne_zero.mpr (.of_forall nz))

#print axioms transport_coords
#print axioms transport_volume
#print axioms nonzero
end
end SigmaRank

/-! Apply the relative Jacobian theorem with the product of the column factors as determinant. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ}
variable [CharZero K] [Fintype I] [DecidableEq I]
variable {H : ℕ → ℝ} {d level : ℕ → ℕ} {y b : ℕ → I → ℕ}

theorem compare [Algebra.EssFiniteType ℚ K]
    (model : Model H φ) (B : Basis (Option I) K Ω[K⁄ℚ])
    (jac : ∀ c, B.det (fun j => dlog ℚ (coords X x a c j))=volume x a c)
    (g : ∀ i j, Cell (level i) (s i j) (t i j) (y i j) (b i j))
    (dp : ∀ i, 0< d i) (qp : ∀ i, 0< q i) (dvd : ∀ i, q i∣d i^2)
    (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) {ε : ℝ} (he : 0< ε) :
    ∀ᶠ i in u, profit (d i) (y i) ≤ charge ℚ ℚ + ε*H i := by
  let f := coords X x a
  let J := volume x a
  have hf (c j) : f c j≠0 := by
    apply nonzero (transport_coords ez ex ea c j)
    intro i
    cases j with
    | none => exact (show (q i:ℚ)≠0 by exact_mod_cast (qp i).ne')
    | some j => exact (g i j).point_ne (c j)
  have hj (c) : J c≠0 := by
    apply nonzero (transport_volume ex ea c)
    intro i
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (g i j).factor_ne (c j))
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have ne : Nonempty (I → Chart) := ⟨fun _ => .base⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht B f hf J (fun c => (jac c).symm) hj he
  have ev : ∀ᶠ i in u, ∀ c, weights (s i) (t i) c=(φ (J c)).rep i :=
    eventually_all.mpr fun c => mk_eq_iff.mp (transport_volume ex ea c).symm
  have ef : ∀ᶠ i in u, ∀ c j, inputs (q i) (s i) (t i) c j=(φ (f c j)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun j =>
      mk_eq_iff.mp (transport_coords ez ex ea c j).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply lower (g i) (dvd i) (qp i) (dp i)
  intro sel
  simpa only [←aj,←ax] using h sel

#print axioms compare
end
end SigmaRank

/-! Four powers of the scale pay for the initial coordinate. Each selected base gains at least one. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {I : Type} [Fintype I] {d m : ℕ} {y : I → ℕ}

lemma profit_floor (high : 0< m) (dp : 0< d) (h : d≤ m^4)
    (ym : ∀ i, m≤ y i) (size : 5≤ Fintype.card I) : log (m:ℝ) ≤ profit d y := by
  have z : m^5≤ ∏ i, y i := by
    calc
      m^5 ≤ m^Fintype.card I := Nat.pow_le_pow_right high size
      _ = ∏ _ : I,m := by rw [Finset.prod_const,Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod fun i _ => ym i
  have cost : rad d ≤ m^4 :=
    (Nat.le_of_dvd dp (show rad d∣d from UniqueFactorizationMonoid.radical_dvd_self)).trans h
  have l := log_le_nat (pow_pos high _) z
  have r := log_le_nat (show 0< rad d from Nat.radical_pos _) cost
  rw [Nat.cast_pow,Real.log_pow] at l r
  unfold profit
  push_cast at l r ⊢
  linarith

variable {H : ℕ → ℝ} {u : Ultrafilter ℕ}

lemma count_bound (limit : Tendsto H u atTop) (y : ℕ → I → ℕ) (d m : ℕ → ℕ)
    (hd : ∀ i, 0< d i) (hm : ∀ i, 0< m i) (cap : ∀ i, d i≤ m i^4)
    (g : ∀ i j, m i ≤ y i j) (hv : ∀ i, H i≤ 5*log (m i:ℝ))
    (bound : ∀ ε : ℝ, 0< ε →
      ∀ᶠ i in u, profit (d i) (y i)≤ charge ℚ ℚ+ε*H i) :
    Fintype.card I ≤ 4 := by
  by_contra! bad
  have t := (bound (1/20) (by norm_num)).and
    ((Tiny.const limit (charge ℚ ℚ)) (1/20) (by norm_num))
  obtain ⟨i,⟨b,c⟩,p⟩ := (t.and (limit.eventually (eventually_gt_atTop 0))).exists
  have low := profit_floor (hm i) (hd i) (cap i) (g i) (by omega)
  linarith [hv i]

#print axioms profit_floor
#print axioms count_bound
end
end SigmaRank

/-! A finite string in a quintic box, with arbitrary output cofactor at the last position. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {k m : ℕ} {s t : ℕ → ℕ}

def state (s t : ℕ → ℕ) (j : ℕ) := t j*s j^2
def chargeBase (s t : ℕ → ℕ) := t 0*s 0

structure Run (k m : ℕ) (s t : ℕ → ℕ) : Prop where
  len : 0< k
  row : ∀ j< k, Cell m (s j) (t j) (s (j+1)) (t (j+1))

namespace Run
variable (g : Run k m s t)
include g

lemma init : Cell m (s 0) (t 0) (s 1) (t 1) := g.row 0 g.len
lemma mp : 0< m := lt_of_lt_of_le (by decide) g.init.level
lemma dp : 0< chargeBase s t := Nat.mul_pos g.init.ap g.init.xp
lemma first : 0< state s t 0 := Nat.mul_pos g.init.ap (pow_pos g.init.xp _)
lemma lo : m≤ state s t 0 :=
  g.init.low.le.trans ((Nat.le_self_pow (by decide : 2≠0) _).trans
    (Nat.le_mul_of_pos_left _ g.init.ap))

lemma cap : chargeBase s t≤ m^4 := by
  apply Nat.le_of_mul_le_mul_right _ g.mp
  calc
    _ ≤ chargeBase s t*s 0 := Nat.mul_le_mul_left _ g.init.low.le
    _ = t 0*s 0^2 := by unfold chargeBase;ring
    _ ≤ m^5 := g.init.cap
    _ = _ := by ring

omit g in
lemma dvd (s t : ℕ → ℕ) : state s t 0∣chargeBase s t^2 := by
  refine ⟨t 0,?_⟩
  unfold state chargeBase
  ring

lemma range (j : Fin k) : 0< s j ∧ s j≤ m^5 ∧ m≤ s (j.val+1) :=
  ⟨(g.row j j.isLt).xp,(g.row j j.isLt).x_cap,(g.row j j.isLt).high.le⟩
end Run

#print axioms Run.lo
#print axioms Run.cap
#print axioms Run.dvd
#print axioms Run.range
end
end SigmaRank

/-! State and cofactor are obtained by field operations on the initial state and the bases. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}

def seqState (s t : ℕ → ℕ → ℕ) (j : ℕ) (i : ℕ) := state (s i) (t i) j
def seqD (s t : ℕ → ℕ → ℕ) (i : ℕ) := chargeBase (s i) (t i)

lemma eval_state {q a : ℕ → ℕ} (u : Ultrafilter ℕ) :
    N u (fun i => a i*q i^2)=N u a*(N u q)^2 := by
  simp only [sq,N_mul]

variable (g : ∀ i, Run k (m i) (s i) (t i))
include g

lemma eval_div (j : Fin k) {y : K}
    (e : φ y=N u (seqState s t j)) (ex : φ (x j)=N u (fun i => s i j)) :
    φ (y/x j^2)=N u (fun i => t i j) := by
  have nx := N_ne u (y:=fun i => s i j) fun i => ((g i).range j).1
  rw [map_div₀,map_pow,e,ex]
  unfold seqState state
  rw [eval_state,mul_div_cancel_right₀ _ (pow_ne_zero _ nx)]

lemma eval_next (j : Fin k) {y : K}
    (e : φ y=N u (fun i => t i j)) (ex : φ (x j)=N u (fun i => s i j)) :
    φ (nextVal (x j) y)=N u (seqState s t (j.val+1)) := by
  have h := transport_point (s:=fun i => (s i j:ℚ)) (t:=fun i => (t i j:ℚ)) ex e .next
  rw [point] at h
  rw [h,N]
  apply congrArg (liftQ u)
  funext i
  rw [point,cast_next,((g i).row j j.isLt).next]
  rfl

lemma represent (ez : φ z=N u (seqState s t 0))
    (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j)) :
    ∀ l≤ k, ∃ y, φ y=N u (seqState s t l) := by
  intro l
  induction l with
  | zero => exact fun _ => ⟨z,ez⟩
  | succ l ih =>
    intro h
    obtain ⟨w,e⟩ := ih (by omega)
    let j : Fin k := ⟨l,h⟩
    exact ⟨_,eval_next g j (eval_div g j e (ex j)) (ex j)⟩

#print axioms eval_div
#print axioms eval_next
#print axioms represent
end
end SigmaRank

/-! Lift each transition to the finitely generated model without adjoining extra coordinates. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}
variable (g : ∀ i, Run k (m i) (s i) (t i))
variable (ez : φ z=N u (seqState s t 0))
variable (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j))

include g ez ex
theorem lift_run :
    ∃ (X : ℕ → K) (a : Fin k → K), X 0=z ∧
    (∀ j, φ (a j)=N u (fun i => t i j)) ∧ Path X x a := by
  choose Y hy using represent g ez ex
  let X : ℕ → K := fun l => if h : l≤ k then Y l h else 0
  have hX (l) (le : l≤ k) : φ (X l)=N u (seqState s t l) := by
    rw [show X l=Y l le by simp [X,le]]
    exact hy l le
  let a := fun j : Fin k => X j/x j^2
  have ha (j : Fin k) : φ (a j)=N u (fun i => t i j) :=
    eval_div g j (hX j j.isLt.le) (ex j)
  refine ⟨X,a,φ.injective ((hX 0 (Nat.zero_le _)).trans ez.symm),ha,?_,?_,?_,?_⟩
  · apply nonzero (q:=fun i => (seqState s t 0 i:ℚ)) (hX 0 (Nat.zero_le _))
    intro i
    exact_mod_cast (show 0< seqState s t 0 i from (g i).first).ne'
  · intro j
    apply φ.injective
    rw [hX j j.isLt.le,map_mul,map_pow,ha,ex,←eval_state]
    rfl
  · intro j
    exact φ.injective ((hX _ j.isLt).trans (eval_next g j (ha j) (ex j)).symm)
  intro j c
  apply nonzero (transport_point (s:=fun i => (s i j:ℚ)) (t:=fun i => (t i j:ℚ))
    (ex j) (ha j) c)
  exact fun i => ((g i).row j j.isLt).point_ne c

#print axioms lift_run
end
end SigmaRank

/-! The initial state has positive relative height, so its logarithmic differential starts a basis. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}
variable [CharZero K]
variable (g : ∀ i, Run k (m i) (s i) (t i))
variable (ez : φ z=N u (seqState s t 0))
variable (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j))
variable {H : ℕ → ℝ} (hv : ∀ i, H i≤ 5*log (m i:ℝ))
variable (model : Model H φ)

include g ez hv model in
lemma starts : dlog ℚ z≠0 := by
  intro hz
  have lt : z∈model.L := (model.mem_iff z).mpr (by rw [hz];exact Submodule.zero_mem _)
  rw [model.mem_L,ez,littleN (y:=seqState s t 0) (fun i => (g i).first)] at lt
  obtain ⟨i,l,r⟩ := ((lt (1/10) (by norm_num)).and
    (model.lim.eventually (eventually_gt_atTop 0))).exists
  have lo := log_le_nat (g i).mp (g i).lo
  unfold seqState at l
  linarith [hv i]

theorem start_basis
    (first : dlog ℚ (X 0)≠0)
    (gen : IntermediateField.adjoin ℚ (insert (X 0) (Set.range x))=⊤) :
    ∃ b : Basis (Option (selected X x)) K Ω[K⁄ℚ],
      b none=dlog ℚ (X 0) ∧ ∀ i, b (some i)=dlog ℚ (x i.val) := by
  have full : dSpan ℚ (insert (X 0) (Set.range x))=⊤ :=
    dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))
  rw [←span_dlog_eq,Set.image_insert_eq,←Set.range_comp] at full
  exact chron_basis K _ _ first full

#print axioms starts
#print axioms start_basis
end
end SigmaRank

/-! In every such ultraproduct model the space of differentials has dimension at most five. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}
variable [CharZero K]
variable (g : ∀ i, Run k (m i) (s i) (t i))
variable (ez : φ z=N u (seqState s t 0))
variable (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j))
variable {H : ℕ → ℝ} (hv : ∀ i, H i≤ 5*log (m i:ℝ))
variable (model : Model H φ)

include g ex hv model

lemma selected_size [Algebra.EssFiniteType ℚ K]
    (eq : φ (X 0)=N u (seqState s t 0))
    (ea : ∀ j, φ (a j)=N u (fun i => t i j)) (p : Path X x a)
    (B : Basis (Option (selected X x)) K Ω[K⁄ℚ])
    (h : B none=dlog ℚ (X 0)) (r : ∀ i, B (some i)=dlog ℚ (x i.val)) :
    Fintype.card (selected X x) ≤4 := by
  let y := fun i (j : selected X x) => s i (j.val.val+1)
  apply count_bound model.lim y (seqD s t) m (fun i => (g i).dp) (fun i => (g i).mp)
    (fun i => (g i).cap) (fun i j => ((g i).range j.val).2.2) hv
  intro ε he
  exact SigmaRank.compare (I:=selected X x) (s:=fun i j => s i j.val.val)
    (t:=fun i j => t i j.val.val)
    (b:=fun i j => t i (j.val.val+1)) (level:=m)
    model B (p.diagonal B h r) (fun i j => (g i).row _ j.val.isLt)
    (fun i => (g i).dp) (fun i => (g i).first) (fun i => Run.dvd _ _) eq
    (fun j => ex j.val) (fun j => ea j.val) he

include ez in
theorem dimension [Algebra.EssFiniteType ℚ K]
    (gen : IntermediateField.adjoin ℚ (insert z (Set.range x))=⊤) :
    finrank K Ω[K⁄ℚ] ≤ 5 := by
  obtain ⟨X,a,eq,ea,p⟩ := lift_run g ez ex
  rw [←eq] at gen ez
  have hn := starts g ez hv model
  obtain ⟨b,h,r⟩ := start_basis hn gen
  have le := selected_size g ex hv model ez ea p b h r
  rw [Module.finrank_eq_card_basis b,Fintype.card_option]
  omega

#print axioms selected_size
#print axioms dimension
end
end SigmaRank

/-! An evaluation map on six coordinates cannot be injective in a field of differential dimension at most five. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}

abbrev Poly := MvPolynomial (Fin 6) ℚ
def evaluated (P : Poly) (v : Fin 6 → ℤ) := MvPolynomial.eval (fun j => (v j:ℚ)) P

variable {v : Fin 6 → K} {w : ℕ → Fin 6 → ℤ} [CharZero K]

lemma transport_poly (P : Poly) (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    φ (MvPolynomial.aeval v P)=liftQ u (fun i => evaluated P (w i)) := by
  let f : Fin 6 → ℕ → ℚ := fun j i => (w i j:ℚ)
  have app (i : ℕ) : MvPolynomial.aeval f P i=evaluated P (w i) := by
    let π := Pi.evalRingHom (fun _ => ℚ) i
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval f π.toRatAlgHom) P
    rw [AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] at h
    exact h
  have v1 := DFunLike.congr_fun (MvPolynomial.comp_aeval v φ.toRatAlgHom) P
  have v2 := DFunLike.congr_fun (MvPolynomial.comp_aeval f (liftQ u).toRatAlgHom) P
  have eq : (fun j => φ.toRatAlgHom (v j))=(fun j => (liftQ u).toRatAlgHom (f j)) :=
    funext ev
  rw [eq,←v2,AlgHom.comp_apply] at v1
  rw [←funext app]
  exact v1

lemma annihilates [Algebra.EssFiniteType ℚ K] (dim : finrank K Ω[K⁄ℚ] ≤5)
    (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    ∃ P : Poly, P≠0 ∧ ∀ᶠ i in u, evaluated P (w i)=0 := by
  have dep : ¬AlgebraicIndependent ℚ v := by
    intro ai
    have le := (li_dlog_iff.mpr ai).fintype_card_le_finrank
    rw [Fintype.card_fin] at le
    omega
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,h,n⟩ := dep
  refine ⟨P,n,mk_eq_zero.mp ?_⟩
  change liftQ u (fun i => evaluated P (w i))=0
  rw [←transport_poly P ev,h,map_zero]

#print axioms transport_poly
#print axioms annihilates
end
end SigmaRank

/-! The state, the prime base and its cofactor are available at every input position. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ}
variable {X : ℕ → K} {x a : Fin k → K} {z : K}
variable (ex : ∀ j : Fin k, φ (x j)=N u (fun i => s i j))

inductive Tag (k : ℕ)
  | zero
  | base (j : Fin k)
  | cofactor (j : Fin k)
  | entry (j : Fin k)
deriving DecidableEq, Fintype

def readAt (s t : ℕ → ℕ) : Tag k → ℕ
  | .zero => 0
  | .base j => s j
  | .cofactor j => t j
  | .entry j => state s t j

abbrev Difference (k : ℕ) := Tag k × Tag k

def observe (s t : ℕ → ℕ) (e : Fin 6 → Difference k) (j : Fin 6) : ℤ :=
  (readAt s t (e j).1:ℤ)-readAt s t (e j).2

lemma read_le {m : ℕ} {s t : ℕ → ℕ} (h : Run k m s t) (i : Tag k) :
    readAt s t i ≤ m^5 := by
  cases i with
  | zero => exact Nat.zero_le _
  | base j => exact (h.range j).2.1
  | cofactor j =>
    have row := h.row j j.isLt
    exact (Nat.le_mul_of_pos_right _ (pow_pos row.xp 2)).trans row.cap
  | entry j => exact (h.row j j.isLt).cap

def readK (x a : Fin k → K) : Tag k → K
  | .zero => 0
  | .base j => x j
  | .cofactor j => a j
  | .entry j => a j*x j^2

include ex in
lemma read_map (ea : ∀ j, φ (a j)=N u (fun i => t i j)) (d : Tag k) :
    φ (readK x a d)=N u (fun i => readAt (s i) (t i) d) := by
  cases d with
  | zero =>
    simp [readK,N,readAt]
    exact (map_zero (liftQ u)).symm
  | base l => exact ex l
  | cofactor l => exact ea l
  | entry l =>
    rw [readK,map_mul,map_pow,ea,ex,←eval_state]
    rfl

include ex in
lemma signed_map (ea : ∀ j, φ (a j)=N u (fun i => t i j)) (e : Fin 6 → Difference k) (j : Fin 6) :
    φ (readK x a (e j).1-readK x a (e j).2)=
      liftQ u (fun i => (observe (s i) (t i) e j:ℚ)) := by
  rw [map_sub,read_map ex ea,read_map ex ea]
  unfold N
  rw [←map_sub]
  apply congrArg (liftQ u)
  funext i
  simp [observe]

#print axioms signed_map
#print axioms read_le
#print axioms read_map
end
end SigmaRank

/-! Every six observations on a sequence of expanding boxes satisfy a fixed relation along the ultrafilter. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {k : ℕ} {s t : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {u : Ultrafilter ℕ}

theorem limit_relation (tm : Tendsto m u atTop) (g : ∀ i, Run k (m i) (s i) (t i))
    (e : Fin 6 → Difference k) :
    ∃ P : Poly, P≠0 ∧ ∀ᶠ i in u, evaluated P (observe (s i) (t i) e)=0 := by
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  let q := fun i (j : Fin k) => s i j
  obtain ⟨K,f,cz,fg,φ,z,x,ez,ex,model,gen⟩ := makeModel hl (N u (seqState s t 0)) (Z u q)
    (bounded_input hl (fun i => (g i).first)
      (fun i => log_le_nat (g i).first (g i).init.cap))
    (fun j => bounded_input hl (X:=fun i => s i j) (fun i => ((g i).range j).1)
      (fun i => log_le_nat ((g i).range j).1 ((g i).range j).2.1))
  have dim := dimension g ez ex hv model gen
  obtain ⟨X,a,_,ea,_⟩ := lift_run g ez ex
  exact annihilates (w:=fun i => observe (s i) (t i) e)
    (v:=fun j => readK x a (e j).1-readK x a (e j).2) dim (signed_map ex ea e)

#print axioms limit_relation
end
end SigmaRank

/-! Enumerate nonzero polynomials and take finite products to obtain one polynomial independent of the scale. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {k : ℕ}

theorem uniform (e : Fin 6 → Difference k) :
    ∃ P : Poly, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ s t, Run k m s t →
      evaluated P (observe s t e)=0 := by
  obtain ⟨f,hf⟩ := exists_surjective_nat Poly
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => f j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, f j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big s t g missed using fun i : ℕ => fail (p i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := limit_relation tm g e
  obtain ⟨j,rfl⟩ := hf P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold evaluated p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

#print axioms uniform
end
end SigmaRank

/-! Remove the cutoff and multiply over the finitely many selections of six entries. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {k : ℕ}

def plane (n : ℤ) : Poly := MvPolynomial.X 0 - MvPolynomial.C (n:ℚ)

lemma plane_ne (n : ℤ) : plane n≠0 := by
  intro h
  have z := congrArg (MvPolynomial.eval (fun _ => (n:ℚ)+1)) h
  simp [plane] at z

lemma plane_hit (w : Fin 6 → ℤ) : evaluated (plane (w 0)) w=0 := by
  simp [evaluated,plane]

theorem all_sizes (e : Fin 6 → Difference k) :
    ∃ P : Poly, P≠0 ∧ ∀ m s t, Run k m s t → evaluated P (observe s t e)=0 := by
  obtain ⟨P,np,L,h⟩ := uniform e
  let R := Finset.Icc (-((L^5:ℕ):ℤ)) ((L^5:ℕ):ℤ)
  refine ⟨P*∏ n ∈ R, plane n,mul_ne_zero np
    (Finset.prod_ne_zero_iff.mpr fun n _ => plane_ne _),?_⟩
  intro m s t r
  rw [evaluated,map_mul,mul_eq_zero]
  by_cases hi : L< m
  · exact Or.inl (h m hi s t r)
  right
  have le : m^5≤ L^5 := Nat.pow_le_pow_left (le_of_not_gt hi) _
  have h1 := (read_le r (e 0).1).trans le
  have h2 := (read_le r (e 0).2).trans le
  have mem : observe s t e 0∈R := by
    rw [Finset.mem_Icc,observe]
    omega
  rw [map_prod]
  exact Finset.prod_eq_zero mem
    (plane_hit (observe s t e))

theorem six (k : ℕ) :
    ∃ P : Poly, P≠0 ∧ ∀ m s t, Run k m s t →
      ∀ e : Fin 6 → Difference k, evaluated P (observe s t e)=0 := by
  choose P nz h using fun e : Fin 6 → Difference k => all_sizes e
  refine ⟨∏ e, P e,Finset.prod_ne_zero_iff.mpr (fun e _ => nz e),?_⟩
  intro m s t r e
  rw [evaluated,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ e) (h e m s t r)

#print axioms plane_ne
#print axioms all_sizes
#print axioms six
end
end SigmaRank

/-! A single polynomial for every selection of six coordinates or signed differences in the boxes of the third reduction. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

variable {k : ℕ} {a q : ℕ → ℕ}

def Available (k : ℕ) (q a : ℕ → ℕ) (n : ℕ) : Prop :=
  n=0 ∨ ∃ i≤ k, n=q i ∨ n=a i ∨ n=a i*q i^2

lemma find_tag {n : ℕ} (h : Available k q a n) :
    ∃ i : Tag (k+1), readAt q a i=n := by
  rcases h with rfl|⟨i,l,e|e|e⟩
  · exact ⟨.zero,rfl⟩
  · exact ⟨.base ⟨i,Nat.lt_succ_of_le l⟩,e.symm⟩
  · exact ⟨.cofactor ⟨i,Nat.lt_succ_of_le l⟩,e.symm⟩
  exact ⟨.entry ⟨i,Nat.lt_succ_of_le l⟩,e.symm⟩

theorem polynomial (k : ℕ) :
    ∃ P : MvPolynomial (Fin 6) ℚ, P≠0 ∧ ∀ {N : ℕ} {a q : ℕ → ℕ}, 256≤ N →
    (∀ i≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
      a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
    (∀ i< k+1, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    ∀ u v : Fin 6 → ℕ, (∀ i, Available k q a (u i)) → (∀ i, Available k q a (v i)) →
      MvPolynomial.eval (fun i => (u i:ℚ)-v i) P=0 := by
  obtain ⟨P,np,vanish⟩ := six (k+1)
  refine ⟨P,np,?_⟩
  intro N a q big box step u v hu hv
  have run : Run (k+1) N q a := by
    refine ⟨Nat.succ_pos _,?_⟩
    intro i hi
    obtain ⟨pa,pq,ne,_,_,_,low,cap⟩ := box i hi.le
    obtain ⟨pb,py,_,_,_,_,high,_⟩ := box (i+1) hi
    refine ⟨big,pq,pa,py,pb.pos,ne.symm,low,high,cap,?_⟩
    apply Nat.add_right_cancel (m:=1)
    rw [step i hi]
    unfold nextVal
    ring
  choose l hl using fun i => find_tag (hu i)
  choose r hr using fun i => find_tag (hv i)
  have eq := vanish N q a run (fun i => (l i,r i))
  simpa only [evaluated,observe,hl,hr,Int.cast_sub,Int.cast_natCast] using eq

#print axioms find_tag
#print axioms polynomial
end
end SigmaRank

/-! The same polynomial works for arbitrary mixtures of the two signed differences, including nonadjacent edges. -/

namespace SigmaRank
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)

def choice (q a : ℕ → ℕ) (b : Bool) (j : ℕ) := if b then a j else q j

lemma choice_ok {j k : ℕ} {q a : ℕ → ℕ} {b : Bool} (h : j≤ k) :
    Available k q a (choice q a b j) := by
  refine Or.inr ⟨j,h,?_⟩
  cases b <;> simp [choice]

theorem gaps (k : ℕ) :
    ∃ P : MvPolynomial (Fin 6) ℚ, P≠0 ∧ ∀ {N : ℕ} {a q : ℕ → ℕ}, 256≤ N →
    (∀ i≤ k+1, (a i).Prime ∧ (q i).Prime ∧ a i≠q i ∧
      a i%12=1 ∧ q i%3=2 ∧ N< a i ∧ N< q i ∧ a i*q i^2≤ N^5) →
    (∀ i< k+1, a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1)) →
    ∀ (j : Fin 6 → ℕ) (b : Fin 6 → Bool), (∀ i, j i< k) →
      MvPolynomial.eval (fun i => ((if b i then (a (j i+1):ℤ)-a (j i)
        else (q (j i+1):ℤ)-q (j i):ℤ):ℚ)) P=0 := by
  obtain ⟨P,n,h⟩ := polynomial k
  refine ⟨P,n,?_⟩
  intro N a q m box step j b hj
  have z := h m box step (fun i => choice q a (b i) (j i+1))
    (fun i => choice q a (b i) (j i)) (fun i => choice_ok (hj i))
    (fun i => choice_ok (hj i).le)
  convert z using 2
  apply congrArg MvPolynomial.eval
  funext i
  cases b i <;> simp [choice]

#print axioms choice_ok
#print axioms gaps
end
end SigmaRank
