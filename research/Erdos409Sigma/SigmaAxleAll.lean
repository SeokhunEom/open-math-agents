import SigmaSpokeProof
import SigmaAxleTools

/-! Uniformly bounded fibres for the two squared primes in long constant runs. See direct at the end. -/

/- Common divisors of the five Jacobian numerators. -/

/- Integer elimination for the gradient of the excess divisor sum. -/

namespace SigmaAxle
noncomputable section
variable {R : Type*} [CommRing R] {q r s m e d t w : R}

lemma certificate (a : e*((s-1)*m+s^2+s+1)=0)
    (b : e*(s*(m+2*s+1)+2*m*(s-1))=0)
    (c : e*((s^2-4*m)*(m+2*s+1))=0) : 84*e=0 := by
  have x : e*(s*m-s-2)=0 := by linear_combination b - 2*a
  have y : e*(m-s^2-2*s-3)=0 := by linear_combination x - a
  have z : e*(s^3+2*s^2+2*s-2)=0 := by linear_combination x - s*y
  have u : e*((-3*s^2-8*s-12)*(s+2)^2)=0 := by
    linear_combination c + (4*(m+2*s+1)+3*s^2+8*s+12)*y
  linear_combination (-234-314*s-156*s^2-27*s^3)*z + (8-10*s-9*s^2)*u

lemma gradient (a : e*((q+r-1)*(q*r)+(q+r)^2+(q+r)+1)=0)
    (b : e*(q*(q*r+2*(q+r)+1)+q*r*(q+r-1))=0)
    (c : e*(r*(q*r+2*(q+r)+1)+q*r*(q+r-1))=0) : 84*e=0 := by
  apply certificate a
  · linear_combination b+c
  linear_combination (q-r)*b - (q-r)*c

lemma distance (a : w*(m^2-1)=0) (b : w*((s-1)*m+s^2+s+1)=0)
    (c : w*(m+2*s+1)=0) : 16*w=0 := by
  linear_combination (3*m+1)*(m+2*s+1)*c - (3*m+19)*a - 4*(3*m+1)*b

lemma intersection (a : w*((q*r)^2-1)=0)
    (b : w*((q+r-1)*(q*r)+(q+r)^2+(q+r)+1)=0)
    (c : w*(q-r)=0) : 8*w*(q+1)=0 := by
  have u : w*((q+r)*(q*r+1)+3*(q*r)+1)=0 := by
    linear_combination b - (q-r)*c
  have v : 2*w*(q*r-1)=0 := by
    linear_combination (q+r+3)*a - (q*r-1)*u
  linear_combination 2*u - (q+r+3)*v + 4*c

#print axioms certificate
#print axioms gradient
#print axioms distance
#print axioms intersection
end
end SigmaAxle

/- Five integral multiples of the Jacobians and the common zero condition. -/

namespace SigmaAxle
noncomputable section
variable {R : Type*} [CommRing R] {q r s m e d t w : R}

inductive Chart | base | prod | left | right | cross
deriving DecidableEq

instance : Fintype Chart where
  elems := {.base,.prod,.left,.right,.cross}
  complete := by intro j; cases j <;> simp

def dif (q r : R) : R := (q+r-1)*(q*r)+(q+r)^2+(q+r)+1

def edge (q r : R) : R := (q*r)^2-1

def shift (q r : R) : R := q*r+2*(q+r)+1

def partialQ (q r : R) : R := q*shift q r + q*r*(q+r-1)

def partialR (q r : R) : R := r*shift q r + q*r*(q+r-1)

def volume (q r : R) : Chart → R
  | .base => dif q r * edge q r
  | .prod => 2*(q*r)^2 * dif q r
  | .left => edge q r * partialQ q r
  | .right => edge q r * partialR q r
  | .cross => 2*(q*r)^2 * (q-r) * shift q r

def row (q r : R) : Chart → Fin 2 → R
  | .base => ![q,r]
  | .prod => ![q,edge q r]
  | .left => ![dif q r,r]
  | .right => ![q,dif q r]
  | .cross => ![dif q r,edge q r]

lemma eliminate (a : ∀ j, volume q r j=0) : 10752*(q+1)=0 ∧ 10752*(r+1)=0 := by
  have A := a .base
  have B := a .prod
  have C := a .left
  have D := a .right
  have E := a .cross
  simp only [volume,partialQ,partialR,dif,edge,shift] at A B C D E
  rw [mul_comm] at A
  have e := gradient A C D
  have d : 2*((q+r-1)*(q*r)+(q+r)^2+(q+r)+1)=0 := by
    linear_combination B - 2*A
  have c : 16*(84*(q-r))=0 := by
    refine distance (m:=q*r) (s:=q+r) ?_ ?_ ?_
    · linear_combination (q-r)*e
    · linear_combination (42*(q-r))*d
    linear_combination 42*E - (q-r)*(q*r+2*(q+r)+1)*e
  have u : 8*1344*(q+1)=0 := by
    apply intersection (r:=r)
    · linear_combination 16*e
    · linear_combination 672*d
    linear_combination c
  constructor
  · linear_combination u
  linear_combination u-8*c

lemma map_volume {S : Type*} [CommRing S] (f : R →+* S) (q r : R) (j : Chart) :
    f (volume q r j)=volume (f q) (f r) j := by
  cases j <;> simp [volume,dif,edge,partialQ,partialR,shift,map_ofNat]

lemma map_row {S : Type*} [CommRing S] (f : R →+* S) (q r : R) (j : Chart) (i : Fin 2) :
    f (row q r j i)=row (f q) (f r) j i := by
  cases j <;> fin_cases i <;> simp [row,dif,edge]

#print axioms eliminate
#print axioms map_volume
#print axioms map_row
end
end SigmaAxle

/- Any ideal containing the scaled Jacobians contains a fixed multiple of the shifted gcd. -/

namespace SigmaAxle
noncomputable section
variable {q r p : ℕ}

def toll (q r : ℕ) := 10752 * Nat.gcd (q+1) (r+1)

lemma toll_pos (q r : ℕ) : 0 < toll q r :=
  Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))

lemma holds (I : Ideal ℤ) (h : ∀ j, volume (q:ℤ) (r:ℤ) j ∈ I) :
    (toll q r:ℤ) ∈ I := by
  let f := Ideal.Quotient.mk I
  have t (j : Chart) : volume (f q) (f r) j = 0 := by
    rw [← map_volume]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h j)
  obtain ⟨l,u⟩ := eliminate t
  have a : (10752:ℤ) * ↑(q+1:ℕ) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_ofNat,Nat.cast_add,Nat.cast_one,map_add,map_one]
    exact l
  have b : (10752:ℤ) * ↑(r+1:ℕ) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_mul,map_ofNat,Nat.cast_add,Nat.cast_one,map_add,map_one]
    exact u
  rw [toll,Nat.cast_mul,Nat.cast_ofNat,Nat.gcd_eq_gcd_ab,mul_add,← mul_assoc,← mul_assoc]
  exact I.add_mem (I.mul_mem_right _ a) (I.mul_mem_right _ b)

lemma cost_dvd (p : ℤ) (h : ∀ j, p ∣ volume (q:ℤ) (r:ℤ) j) : p ∣ (toll q r:ℤ) :=
  Ideal.mem_span_singleton.mp (holds (Ideal.span {p}) fun j => Ideal.mem_span_singleton.mpr (h j))

#print axioms toll_pos
#print axioms holds
#print axioms cost_dvd
end
end SigmaAxle

/- All five rows have positive integral entries and all five determinants are nonzero. -/

namespace SigmaAxle
noncomputable section
variable {q r p : ℕ}
open SigmaSpoke

def minus (q r : ℕ) : ℕ := (q*r)^2-1

lemma minus_pos (u : 1 < q) (v : 1 < r) : 0 < minus q r :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (one_lt_mul_of_lt_of_le u v.le) (by decide : (2:ℕ)≠0))

lemma cast_edge (u : 1 < q) (v : 1 < r) : (minus q r:ℚ)=edge (q:ℚ) r := by
  have a : 1 ≤ (q*r)^2 := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (minus_pos u v))
  rw [minus,Nat.cast_sub a,Nat.cast_pow,Nat.cast_mul,Nat.cast_one]
  rfl

lemma cast_dif (q r : ℕ) : (delta q r:ℚ)=dif (q:ℚ) r := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (tri_eval q r)
  unfold tri at h
  push_cast at h
  unfold dif
  linear_combination h

lemma large (q r : ℕ) : q*r*(q+r+1)+1 ≤ delta q r := by
  have h := tri_eval q r
  unfold tri at h
  nlinarith

lemma dif_pos (q r : ℕ) : 0 < delta q r := Nat.succ_le_iff.mp
  (le_trans (Nat.succ_le_succ (Nat.zero_le _)) (large q r))

lemma volume_ne (u : 1 < q) (v : 1 < r) (h : q ≠ r) (j : Chart) :
    volume (q:ℚ) r j ≠ 0 := by
  have p : 1 < (q:ℚ) := by exact_mod_cast u
  have f : 1 < (r:ℚ) := by exact_mod_cast v
  have m : 0 < (q:ℚ)+r-1 := by linarith
  have e : 0 < edge (q:ℚ) r := by rw [← cast_edge u v]; exact_mod_cast minus_pos u v
  have s : 0 < dif (q:ℚ) r := by rw [← cast_dif]; exact_mod_cast dif_pos q r
  have c : (q:ℚ)-r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  cases j <;> simp only [volume,partialQ,partialR,shift] <;> positivity

lemma row_ne (u : 1 < q) (v : 1 < r) (j : Chart) (i : Fin 2) :
    row (q:ℚ) r j i ≠ 0 := by
  have e : 0 < edge (q:ℚ) r := by rw [← cast_edge u v]; exact_mod_cast minus_pos u v
  have s : 0 < dif (q:ℚ) r := by rw [← cast_dif]; exact_mod_cast dif_pos q r
  cases j <;> fin_cases i <;> simp [row,e.ne',s.ne',show q ≠ 0 by omega,show r ≠ 0 by omega]

#print axioms cast_edge
#print axioms cast_dif
#print axioms large
#print axioms volume_ne
#print axioms row_ne
end
end SigmaAxle

/- The product of the four row entries has small prime support under the congruence condition. -/

namespace SigmaAxle
noncomputable section
variable {q r p : ℕ}
open SigmaSpoke

def fuel (q r : ℕ) := q*r*minus q r*delta q r

def mass (q r : ℕ) := delta q r*minus q r

lemma fuel_pos (u : 1 < q) (v : 1 < r) : 0 < fuel q r :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (minus_pos u v)) (dif_pos ..)

lemma mass_pos (u : 1 < q) (v : 1 < r) : 0 < mass q r :=
  Nat.mul_pos (dif_pos ..) (minus_pos u v)

lemma mass_eq (u : 1 < q) (v : 1 < r) : (mass q r : ℚ) = volume (q:ℚ) r .base := by
  rw [mass,Nat.cast_mul,cast_dif,cast_edge u v]
  rfl

lemma fuel_dvd (q r : ℕ) :
    q ∣ fuel q r ∧ r ∣ fuel q r ∧ minus q r ∣ fuel q r ∧ delta q r ∣ fuel q r := by
  unfold fuel
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _,
    dvd_mul_of_dvd_left (dvd_mul_left ..) _,dvd_mul_left ..⟩

lemma covered (u : 1 < q) (v : 1 < r) (c : regular q r) (pr : p.Prime) (h : p ∣ fuel q r) :
    p ∣ q*r*minus q r := by
  rcases pr.dvd_mul.mp h with d|d
  · exact d
  have e : (q*r)^2 ≡ 1 [MOD p] := by rw [mul_pow]; exact c p pr d
  have f : 1 ≤ (q*r)^2 := Nat.le_of_lt (Nat.sub_pos_iff_lt.mp (minus_pos u v))
  exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' f).mp e.symm) _

#print axioms fuel_pos
#print axioms mass_pos
#print axioms mass_eq
#print axioms fuel_dvd
#print axioms covered
end
end SigmaAxle

/- A lower bound for the arithmetic Jacobian of a pair satisfying the support condition. -/

/- At each finite place a scaled determinant has the required absolute value. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {q r p d m g : ℕ}

def ball (v : FinPlace ℚ) (a : ℝ) (h : 0 ≤ a) : Ideal ℤ where
  carrier := {t | v.abv (t:ℚ) ≤ a}
  add_mem' {x y} u w := by
    change v.abv ((↑(x+y:ℤ)):ℚ) ≤ a
    rw [Int.cast_add]
    exact (v.isNonarchimedean ..).trans (max_le u w)
  zero_mem' := by change v.abv ((↑(0:ℤ)):ℚ) ≤ a; simpa using h
  smul_mem' x y w := by
    change v.abv ((↑(x*y:ℤ)):ℚ) ≤ a
    rw [Int.cast_mul,map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg ..) (ord.unit_bound v x)).trans w

lemma paid (v : FinPlace ℚ) (q r : ℕ) :
    ∃ j : Chart, v.abv (toll q r:ℚ) ≤ v.abv (volume (q:ℚ) r j) := by
  let f (j : Chart) := v.abv (volume (q:ℚ) r j)
  obtain ⟨j,_,b⟩ := Finset.exists_max_image Finset.univ f ⟨.base,Finset.mem_univ _⟩
  let I := ball v (f j) (apply_nonneg ..)
  have k (t : Chart) : volume (q:ℤ) r t ∈ I := by
    change v.abv (↑(volume (q:ℤ) r t):ℚ) ≤ f j
    have e := map_volume (Int.castRingHom ℚ) (q:ℤ) (r:ℤ) t
    simp only [Int.coe_castRingHom,Int.cast_natCast] at e
    rw [e]
    exact b t (Finset.mem_univ _)
  refine ⟨j,?_⟩
  rw [← Int.cast_natCast (R:=ℚ)]
  exact holds I k

lemma charge_row (v : FinPlace ℚ) (u : 1 < q) (z : 1 < r) (j : Chart) :
    penalty v.place (row (q:ℚ) r j) ≤ fee (fuel q r:ℚ) v.place := by
  apply baseline
  intro h i
  obtain ⟨a,b,c,d⟩ := fuel_dvd q r
  have m := unit_dvd v a h
  have n := unit_dvd v b h
  have e := unit_dvd v c h
  have f := unit_dvd v d h
  rw [cast_edge u z] at e
  rw [cast_dif] at f
  cases j <;> fin_cases i <;> simp [row,m,n,e,f]

#print axioms paid
#print axioms charge_row
end
end SigmaAxle

/- Combine a finite choice of rows with the logarithmic charge for their prime divisors. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {q r p d m g : ℕ}

def factor {K : Type*} [Field K] (x y : K) (j : Chart) :=
  volume x y j / volume x y .base

def gain (q r : ℕ) := log (mass q r:ℝ) - log (toll q r:ℝ) - log (rad (fuel q r):ℝ)

def profit (q r : ℕ) (v : Place ℚ) :=
  arch v (log (mass q r:ℝ) - log (toll q r:ℝ)) -
    log (v.abv (mass q r:ℚ)) + log (v.abv (toll q r:ℚ)) - fee (fuel q r:ℚ) v

lemma choice (u : 1 < q) (z : 1 < r) (h : q ≠ r) (v : Place ℚ) :
    ∃ j, profit q r v ≤ log (v.abv (factor (q:ℚ) r j)) - penalty v (row (q:ℚ) r j) := by
  cases v with
  | inf v =>
    refine ⟨.base,?_⟩
    unfold profit factor
    rw [arch_eq (show (Place.inf v).IsInf from rfl),
      ← Int.cast_natCast (R:=ℚ) (mass q r),← Int.cast_natCast (R:=ℚ) (toll q r),
      inf_log,inf_log,Int.cast_natCast,Int.cast_natCast,
      div_self (volume_ne u z h .base),map_one,Real.log_one]
    have b : penalty (Place.inf v) (row (q:ℚ) r .base) ≤ 0 := penalty_le ..
    have a := fee_nn (fuel q r:ℚ) (Place.inf v)
    linarith
  | fin v =>
    obtain ⟨j,d⟩ := paid v q r
    refine ⟨j,?_⟩
    unfold profit factor
    rw [arch_eq_zero (show ¬(Place.fin v).IsInf from by intro e; cases e),
      Place.abv_fin,map_div₀,Real.log_div (v.abv.pos (volume_ne u z h j)).ne'
        (v.abv.pos (volume_ne u z h .base)).ne',mass_eq u z]
    have s := Real.log_le_log (v.abv.pos (by exact_mod_cast
      (toll_pos q r).ne' : (toll q r:ℚ) ≠ 0)) d
    exact sub_le_sub (by linarith) (charge_row v u z j)

theorem lower (u : 1 < q) (z : 1 < r) (h : q ≠ r)
    (L : ℝ) (a : ∀ sel : Place ℚ → Chart, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (factor (q:ℚ) r (sel v))) - penalty v (row (q:ℚ) r (sel v))) ≤ L) :
    gain q r ≤ L := by
  choose sel hs using choice u z h
  have left : HasMean (profit q r) (log (mass q r:ℝ)-log (toll q r:ℝ)-SigmaUltralog.cost (fuel q r:ℚ)) := by
    have m := (((hasMean_arch (P:=Place ℚ) (log (mass q r:ℝ)-log (toll q r:ℝ))).sub
      (hasMean_log (mass q r:ℚ))).add (hasMean_log (toll q r:ℚ))).sub
      (fee_mean (by exact_mod_cast (fuel_pos u z).ne' : (fuel q r:ℚ)≠0))
    rw [sub_zero,add_zero] at m
    exact m
  let F := row (q:ℚ) r
  let J := factor (q:ℚ) r
  have right : HasMean (fun v => log (v.abv (J (sel v)))-penalty v (F (sel v)))
      (∑ᶠ v : Place ℚ, v.weight * (log (v.abv (J (sel v)))-penalty v (F (sel v)))) :=
    ⟨(finiteSupport_log J sel).sub (finiteSupport_penalty (row_ne u z) sel),rfl⟩
  exact (sub_le_sub_left (cost_rad (fuel_pos u z)) _).trans ((left.le right hs).trans (a sel))

#print axioms choice
#print axioms lower
end
end SigmaAxle

/- A uniform positive fraction of the logarithmic height survives the radical charge. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {q r p d m g : ℕ}

structure Fit (q r : ℕ) : Prop where
  first : 1 < q
  last : 1 < r
  distinct : q ≠ r
  support : SigmaSpoke.regular q r

lemma cancel_fuel (h : Fit q r) :
    (q+r+2)*rad (fuel q r) ≤ 2*mass q r := by
  have a : 0 < q*r*minus q r :=
    mul_pos (mul_pos (by have := h.first;omega) (by have := h.last;omega))
      (minus_pos h.first h.last)
  have c : rad (fuel q r) ∣ q*r*minus q r := by
    rw [rad,Nat.radical_dvd_iff a.ne']
    intro p b
    have k := Nat.prime_of_mem_primeFactors b
    exact Nat.mem_primeFactors.mpr ⟨k,covered h.first h.last h.support k
      (Nat.dvd_of_mem_primeFactors b),a.ne'⟩
  have e : q*r*(q+r+2) ≤ 2*delta q r := by nlinarith [large q r]
  calc
    _ ≤ (q+r+2)*(q*r*minus q r) := Nat.mul_le_mul_left _ (Nat.le_of_dvd a c)
    _ = q*r*(q+r+2)*minus q r := by ring
    _ ≤ 2*delta q r*minus q r := Nat.mul_le_mul_right _ e
    _ = _ := mul_assoc .. 

theorem saving : ∃ C : ℝ, ∀ q r : ℕ, Fit q r →
    log ((q+r+2:ℕ):ℝ) ≤ 10 * gain q r + C := by
  obtain ⟨K,w⟩ := SigmaSpoke.Lift.law
  let B : ℕ := 10752^10*(K*48^22+1)
  have bp : 0 < B := by unfold B;positivity
  refine ⟨10*log 2 + log (B:ℝ),?_⟩
  intro q r h
  let N := q+r+2
  have t : toll q r^10 ≤ B*N^9 := by
    have a := SigmaSpoke.bound w h.support h.first h.last
    rw [toll,mul_pow,show B=10752^10*(K*48^22+1) from rfl,mul_assoc]
    exact Nat.mul_le_mul_left _ (a.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  have np : 0 < N := by unfold N;omega
  have rp : 0 < rad (fuel q r) := Nat.radical_pos _
  have mp := mass_pos h.first h.last
  have a := log_le_nat (Nat.mul_pos np rp) (cancel_fuel h)
  have b := log_le_nat (pow_pos (toll_pos q r) 10) t
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at a
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_pow,Real.log_pow,
    Real.log_mul (by positivity) (by positivity),Real.log_pow] at b
  norm_num only [Nat.cast_ofNat] at b
  change log (N:ℝ) ≤ 10 * gain q r + _
  unfold gain
  linarith

#print axioms cancel_fuel
#print axioms saving
end
end SigmaAxle

/- Use the two logarithmic differentials of the input coordinates as a basis. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {K : Type} [Field K] [CharZero K] {x y : K} {b : Basis (Fin 2) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {Q R : ℕ → ℕ}

def point (x y : K) : Fin 2 → K := ![x,y]

structure Frame (x y : K) (b : Basis (Fin 2) K Ω[K⁄ℚ]) : Prop where
  X : b 0=dlog ℚ x
  Y : b 1=dlog ℚ y
  nx : x≠0
  ny : y≠0

theorem frame (gen : IntermediateField.adjoin ℚ (Set.range (point x y))=⊤)
    (ai : AlgebraicIndependent ℚ (point x y)) (nx : x≠0) (ny : y≠0) :
    ∃ b, Frame x y b := by
  have full : ⊤ ≤ Submodule.span K (Set.range (dlog ℚ ∘ point x y)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  refine ⟨Basis.mk (li_dlog_iff.mpr ai) full,?_,?_,nx,ny⟩
  · exact Basis.mk_apply _ _ 0
  exact Basis.mk_apply _ _ 1

def deriv (b : Basis (Fin 2) K Ω[K⁄ℚ]) (i : Fin 2) (w : K) :=
  b.coord i (D ℚ K w)

lemma Frame.base (f : Frame x y b) :
    deriv b 0 x=x ∧ deriv b 1 x=0 ∧ deriv b 0 y=0 ∧ deriv b 1 y=y := by
  have ex : D ℚ K x=x • b 0 := by rw [f.X,dlog,smul_inv_smul₀ f.nx]
  have ey : D ℚ K y=y • b 1 := by rw [f.Y,dlog,smul_inv_smul₀ f.ny]
  simp [deriv,ex,ey,Basis.coord_apply]

lemma Frame.first (f : Frame x y b) :
    deriv b 0 (dif x y)=partialQ x y ∧ deriv b 1 (dif x y)=partialR x y := by
  obtain ⟨a,c,d,e⟩ := f.base
  unfold deriv at *
  simp only [Basis.coord_apply] at a c d e
  simp [dif,Derivation.leibniz,Derivation.leibniz_pow,a,c,d,e,smul_eq_mul,partialQ,partialR,shift]
  constructor <;> ring

lemma Frame.last (f : Frame x y b) :
    deriv b 0 (edge x y)=2*(x*y)^2 ∧ deriv b 1 (edge x y)=2*(x*y)^2 := by
  obtain ⟨a,c,d,e⟩ := f.base
  unfold deriv at *
  simp only [Basis.coord_apply] at a c d e
  simp [edge,Derivation.leibniz,Derivation.leibniz_pow,a,c,d,e,smul_eq_mul]
  constructor <;> ring

#print axioms frame
#print axioms Frame.base
#print axioms Frame.first
#print axioms Frame.last
end
end SigmaAxle

/- All five logarithmic determinants are the given volume ratios. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {K : Type} [Field K] [CharZero K] {x y : K} {b : Basis (Fin 2) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {Q R : ℕ → ℕ}

lemma divided (b : Basis (Fin 2) K Ω[K⁄ℚ]) (i : Fin 2) (z : K) :
    b.coord i (dlog ℚ z)=deriv b i z / z := by
  rw [dlog,map_smul,smul_eq_mul,div_eq_inv_mul]
  rfl

lemma rectangle (b : Basis (Fin 2) K Ω[K⁄ℚ]) (c : Fin 2 → K) :
    b.det (fun i => dlog ℚ (c i)) =
      deriv b 0 (c 0)/c 0*(deriv b 1 (c 1)/c 1) -
      deriv b 0 (c 1)/c 1*(deriv b 1 (c 0)/c 0) := by
  rw [Basis.det_apply,Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply,← Basis.coord_apply,divided]

lemma Frame.det (f : Frame x y b) (a : dif x y≠0) (d : edge x y≠0) (j : Chart) :
    factor x y j=b.det (fun i => dlog ℚ (row x y j i)) := by
  obtain ⟨a0,a1,b0,b1⟩ := f.base
  obtain ⟨c0,c1⟩ := f.first
  obtain ⟨d0,d1⟩ := f.last
  have hx := f.nx
  have hy := f.ny
  rw [rectangle]
  cases j <;>
    simp only [factor,row,volume,Matrix.cons_val_zero,Matrix.cons_val_one,a0,a1,b0,b1,c0,c1,d0,d1] <;>
    field_simp
  all_goals try unfold partialQ partialR
  all_goals ring

#print axioms divided
#print axioms rectangle
#print axioms Frame.det
end
end SigmaAxle

/- Transport the entries and volume ratios of every row into the rational ultrapower. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {K : Type} [Field K] {x y : K}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {Q R : ℕ → ℕ}

structure Sample (φ : K →+* U u) (x y : K) (Q R : ℕ → ℕ) : Prop where
  ex : φ x=N u Q
  ey : φ y=N u R
  fit : ∀ n, Fit (Q n) (R n)

variable (h : Sample φ x y Q R)
include h

lemma Sample.vol (j : Chart) : φ (volume x y j)=
    liftQ u (fun n => volume (Q n:ℚ) (R n) j) := by
  rw [map_volume,h.ex,h.ey,N,N,← map_volume]
  apply congrArg (liftQ u)
  funext n
  exact map_volume (Pi.evalRingHom (fun _ : ℕ => ℚ) n) _ _ _

lemma Sample.entry (j : Chart) (k : Fin 2) :
    φ (row x y j k)=liftQ u (fun n => row (Q n:ℚ) (R n) j k) := by
  rw [map_row,h.ex,h.ey,N,N,← map_row]
  apply congrArg (liftQ u)
  funext n
  exact map_row (Pi.evalRingHom (fun _ : ℕ => ℚ) n) _ _ _ _

lemma Sample.nv (j : Chart) : volume x y j ≠ 0 := by
  apply (map_ne_zero φ).mp
  rw [h.vol]
  exact mk_ne_zero.mpr (.of_forall fun n =>
    volume_ne (h.fit n).first (h.fit n).last (h.fit n).distinct _)

lemma Sample.nr (j : Chart) (k : Fin 2) : row x y j k ≠ 0 := by
  apply (map_ne_zero φ).mp
  rw [h.entry]
  exact mk_ne_zero.mpr (.of_forall fun n => row_ne (h.fit n).first (h.fit n).last _ _)

lemma Sample.ratio (j : Chart) :
    φ (factor x y j)=liftQ u (fun n => factor (Q n:ℚ) (R n) j) := by
  rw [factor,map_div₀,div_eq_iff ((map_ne_zero φ).mpr (h.nv _)),h.vol,h.vol,← map_mul]
  apply congrArg (liftQ u)
  funext n
  exact (div_mul_cancel₀ _ (volume_ne (h.fit n).first (h.fit n).last (h.fit n).distinct .base)).symm

#print axioms Sample.vol
#print axioms Sample.entry
#print axioms Sample.nv
#print axioms Sample.nr
#print axioms Sample.ratio
end
end SigmaAxle

/- Relative Jacobian comparison for independent inputs yields a contradiction. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {K : Type} [Field K] [CharZero K] {x y : K} {b : Basis (Fin 2) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {Q R : ℕ → ℕ}

theorem compare [Algebra.EssFiniteType ℚ K]
    (h : Sample φ x y Q R) (a : Frame x y b) (M : Model H φ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in u, gain (Q i) (R i) ≤ charge ℚ ℚ + ε*H i := by
  have ht := fun z => mem_bddHeight.mp (M.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have ne : Nonempty Chart := ⟨.base⟩
  have d : dif x y ≠ 0 := h.nr .left 0
  have e : edge x y ≠ 0 := h.nr .prod 1
  have hj (c) : factor x y c ≠ 0 := div_ne_zero (h.nv c) (h.nv _)
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd M.lim (cheap_Q M.lim) ht b (row x y) h.nr
    (factor x y) (a.det d e) hj he
  have ev : ∀ᶠ i in u, ∀ j, factor (Q i:ℚ) (R i) j=(φ (factor x y j)).rep i :=
    eventually_all.mpr fun j => mk_eq_iff.mp (h.ratio j).symm
  have ef : ∀ᶠ i in u, ∀ j k, row (Q i:ℚ) (R i) j k=(φ (row x y j k)).rep i :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => mk_eq_iff.mp (h.entry j k).symm
  filter_upwards [ev,ef,bound] with i aj ax w
  apply lower (h.fit i).first (h.fit i).last (h.fit i).distinct
  intro sel
  simpa only [← aj,← ax] using w sel

theorem dependent [Algebra.EssFiniteType ℚ K]
    (h : Sample φ x y Q R) (M : Model (fun n => log ((Q n+R n+2:ℕ):ℝ)) φ)
    (gen : IntermediateField.adjoin ℚ (Set.range (point x y))=⊤) :
    ¬ AlgebraicIndependent ℚ (point x y) := by
  intro ai
  obtain ⟨b,f⟩ := frame gen ai (h.nr .base 0) (h.nr .base 1)
  obtain ⟨C,c⟩ := saving
  have k := compare h f M (by norm_num : (0:ℝ) < 1/20)
  obtain ⟨i,a,s⟩ := (k.and (M.lim.eventually
    (eventually_gt_atTop (20*charge ℚ ℚ + 2*C)))).exists
  linarith only [c _ _ (h.fit i),a,s]

#print axioms compare
#print axioms dependent
end
end SigmaAxle

/- A polynomial relation in the field gives a rational polynomial on the integer samples. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {K : Type} [Field K] [CharZero K] {x y : K} {b : Basis (Fin 2) K Ω[K⁄ℚ]}
variable {u : Ultrafilter ℕ} {H : ℕ → ℝ} {φ : K →+* U u}
variable {Q R : ℕ → ℕ}
variable {I : Type}

def substitute (P : MvPolynomial I ℚ) (w : I → ℕ) :=
  MvPolynomial.eval (fun j => (w j:ℚ)) P

variable {v : I → K} {w : ℕ → I → ℕ}

lemma carry_poly (P : MvPolynomial I ℚ) (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    φ (MvPolynomial.aeval v P)=liftQ u (fun i => substitute P (w i)) := by
  let f : I → ℕ → ℚ := fun j i => (w i j:ℚ)
  have app (i : ℕ) : MvPolynomial.aeval f P i=substitute P (w i) := by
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

lemma pull_back (dep : ¬AlgebraicIndependent ℚ v)
    (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    ∃ P : MvPolynomial I ℚ, P≠0 ∧ ∀ᶠ i in u, substitute P (w i)=0 := by
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,h,n⟩ := dep
  refine ⟨P,n,mk_eq_zero.mp ?_⟩
  change liftQ u (fun i => substitute P (w i))=0
  rw [←carry_poly P ev,h,map_zero]


abbrev Poly := MvPolynomial (Fin 2) ℚ

def atPair (P : Poly) (q r : ℕ) := substitute P ![q,r]

theorem limit (g : ∀ i, Fit (Q i) (R i))
    (lh : Tendsto (fun i => Q i+R i+2) u atTop) :
    ∃ P : Poly, P ≠ 0 ∧ ∀ᶠ i in u, atPair P (Q i) (R i)=0 := by
  let H := fun i => log ((Q i+R i+2:ℕ):ℝ)
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp lh)
  have q (i) : 0 < Q i := Nat.zero_lt_of_lt (g i).first
  have r (i) : 0 < R i := Nat.zero_lt_of_lt (g i).last
  obtain ⟨K,k,cz,f,φ,x,y,ex,ey,M,G⟩ :=
    makeModel hl (N u Q) (fun _ : Unit => N u R)
      (bounded_input hl q (fun i => log_le_nat (q i) (by omega)))
      (fun _ => bounded_input hl r (fun i => log_le_nat (r i) (by omega)))
  have sample : Sample φ x (y ()) Q R := ⟨ex,ey (),g⟩
  have eq : Set.range (point x (y ()))=insert x (Set.range y) := by
    ext t
    simp only [Set.mem_range,Set.mem_insert_iff]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j
      · exact Or.inl rfl
      exact Or.inr ⟨(),rfl⟩
    rintro (rfl|⟨j,rfl⟩)
    · exact ⟨0,rfl⟩
    exact ⟨1,rfl⟩
  have dep := dependent sample M (by rw [eq]; exact G)
  apply pull_back (φ:=φ) (w:=fun i => ![Q i,R i]) dep
  intro j
  fin_cases j
  · exact ex
  exact ey ()

#print axioms carry_poly
#print axioms pull_back
#print axioms limit
end
end SigmaAxle

/- One nonzero rational polynomial vanishes on the full set of admissible pairs. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)

def sliceAt (n : ℕ) : Poly := MvPolynomial.X 0 - MvPolynomial.C (n:ℚ)

theorem closed :
    ∃ P : Poly, P ≠ 0 ∧ ∀ q r : ℕ, Fit q r → atPair P q r=0 := by
  obtain ⟨S,hs⟩ := exists_surjective_nat Poly
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => S j≠0)
  let prod (i : ℕ) := ∏ j ∈ good i, S j
  have np (i : ℕ) : prod i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose Q R g missed using fun i : ℕ => fail (prod i) (np i)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have avoid (P : Poly) (n : P≠0) : ∀ᶠ i in u, atPair P (Q i) (R i)≠0 := by
    obtain ⟨j,rfl⟩ := hs P
    filter_upwards [tl.eventually (eventually_ge_atTop j)] with i h
    intro w
    have jj : j ∈ good i :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h),n⟩
    apply missed i
    unfold atPair substitute prod
    rw [map_prod]
    exact Finset.prod_eq_zero jj w
  have grows : Tendsto (fun i => Q i+R i+2) u atTop := by
    apply tendsto_atTop.mpr
    intro m
    have e : ∀ᶠ i in u, ∀ j : Fin m, Q i ≠ j.val := by
      apply eventually_all.mpr
      intro j
      have ne : sliceAt j.val ≠ 0 := by
        intro f
        have z := congrArg (MvPolynomial.eval (fun _ => (j.val:ℚ)+1)) f
        simp [sliceAt] at z
      filter_upwards [avoid _ ne] with i f
      intro z
      apply f
      simp [atPair,substitute,sliceAt,z]
    filter_upwards [e] with i h
    by_contra! w
    exact h ⟨Q i,by omega⟩ rfl
  obtain ⟨P,n,j⟩ := limit g grows
  obtain ⟨_,e,f⟩ := (j.and (avoid P n)).exists
  exact f e

#print axioms closed
end
end SigmaAxle

/- Complete the square in one input while leaving the other one fixed. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {q r p d m g : ℕ}
open SigmaSpoke (tri Covers Law)

def root (q r : ℕ) := 2*(q+1)*r+tri q

def lead (q : ℕ) := 4*(q+1)

def budget (q : ℕ) := lead q * (q^8-1)

def ceiling (q : ℕ) := tri q ^ 2 + lead q * tri q

lemma budget_pos (u : 1 < q) : 0 < budget q :=
  Nat.mul_pos (by unfold lead;positivity) (Nat.sub_pos_of_lt (one_lt_pow₀ u (by decide : 8≠0)))

lemma root_pos (q r : ℕ) : 0 < root q r := by unfold root tri; positivity

lemma root_ge (q r : ℕ) : r ≤ root q r := by
  unfold root
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_right ..)

lemma quad (q r : ℕ) :
    root q r^2 + lead q * tri q = lead q * delta q r + tri q ^ 2 := by
  have h := SigmaSpoke.tri_eval q r
  unfold root lead tri
  unfold tri at h
  linear_combination 4*(q+1)*h.symm

lemma disc (a : 1 < q) : lead q ≠ tri q := by
  unfold lead tri
  by_cases h : 4 ≤ q
  · nlinarith
  interval_cases q <;> decide

lemma unequal (a : 1 < q) (r : ℕ) : root q r^2 ≠ lead q * delta q r := by
  intro e
  have h := quad q r
  rw [e,Nat.add_left_cancel_iff,pow_two] at h
  exact disc a (Nat.eq_of_mul_eq_mul_right (by unfold tri;positivity) h)

lemma support (h : Fit q r) : Covers (lead q * delta q r) (budget q) := by
  intro p pr d
  rcases pr.dvd_mul.mp d with l|l
  · exact dvd_mul_of_dvd_left l _
  have c := (SigmaSpoke.turn h.support pr l).2
  have k : 1 ≤ q^8 := one_le_pow₀ h.first.le
  exact dvd_mul_of_dvd_right ((Nat.modEq_iff_dvd' k).mp c.symm) _

#print axioms root_ge
#print axioms quad
#print axioms disc
#print axioms unequal
#print axioms support
end
end SigmaAxle

/- There are only finitely many possible partners of any fixed input. -/

namespace SigmaAxle
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaSpoke (delta)
variable {q r p d m g : ℕ}
open SigmaSpoke (tri Covers Law)

lemma gap_bound {X Y B C K : ℕ} (k : Law K) (a : 0 < X) (b : 0 < Y) (bp : 0 < B)
    (p : Covers Y B) (n : X^2≠Y) (l : X^2 ≤ Y+C) (u : Y ≤ X^2+C) :
    X ≤ K*(B*C)^22 := by
  have s : Covers (X^2) X := fun _ pr h => pr.dvd_of_dvd_pow h
  have g : (X^2)^21 ≤ K*(X*B*C)^22 := by
    rcases lt_or_gt_of_ne n with t|t
    · exact (Nat.pow_le_pow_left t.le _).trans
        ((k _ _ _ _ (pow_pos a _) t a bp s p).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _)))
    have e := k _ _ _ _ b t bp a p s
    rw [mul_comm B X] at e
    exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _))
  apply le_of_mul_le_mul_right _ (pow_pos a 22)
  calc
    X*X^22 = X^23 := (pow_succ' X 22).symm
    _ ≤ (X^2)^21 := by rw [← pow_mul];exact Nat.pow_le_pow_right a (by decide)
    _ ≤ K*(X*B*C)^22 := g
    _ = _ := by rw [mul_assoc X,mul_pow];ring

lemma fixed : ∀ q : ℕ, ∃ M : ℕ, ∀ r : ℕ, Fit q r → r ≤ M := by
  obtain ⟨K,w⟩ := SigmaSpoke.Lift.law
  intro q
  refine ⟨K*(budget q*ceiling q)^22,?_⟩
  intro r h
  have lp : 0 < lead q := by unfold lead;positivity
  have t := quad q r
  exact (root_ge q r).trans (gap_bound w (root_pos q r) (Nat.mul_pos lp (dif_pos q r))
    (budget_pos h.first) (support h) (unequal h.first r)
    (by unfold ceiling;omega) (by unfold ceiling;omega))

#print axioms gap_bound
#print axioms fixed
end
end SigmaAxle

/- Exceptional vertical lines are rare and the degree of every section is bounded. -/

namespace SigmaAxle
noncomputable section
open Polynomial

lemma vertical (P : Poly) (np : P ≠ 0) :
    {q : ℕ | ∀ r : ℕ, atPair P q r=0}.Finite := by
  let E := {q : ℕ | ∀ r : ℕ, atPair P q r=0}
  by_contra hi
  have inf : E.Infinite := hi
  let S : Fin 2 → Set ℚ := ![Nat.cast '' E, Set.range Nat.cast]
  have hs (j : Fin 2) : (S j).Infinite := by
    fin_cases j
    · exact inf.image Nat.cast_injective.injOn
    exact Set.infinite_range_of_injective Nat.cast_injective
  apply np
  apply MvPolynomial.funext_set S hs
  intro w hw
  obtain ⟨x,hx,h0⟩ := (show w 0 ∈ (Nat.cast '' E : Set ℚ) from hw 0 trivial)
  obtain ⟨y,h1⟩ := (show w 1 ∈ (Set.range Nat.cast : Set ℚ) from hw 1 trivial)
  have eq : (fun j => (![x,y] j:ℚ))=w := by
    funext j
    fin_cases j
    · exact h0
    exact h1
  rw [map_zero,←eq]
  exact hx y

lemma sections (P : Poly) :
    ∃ D : ℕ, ∀ q : ℕ, ∃ p : ℚ[X], p.natDegree ≤ D ∧
      ∀ r : ℕ, p.eval (r:ℚ)=atPair P q r := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0,fun q => ⟨C c,by simp,fun r => by simp [atPair,substitute]⟩⟩
  | add P Q a b =>
    obtain ⟨A,t⟩ := a
    obtain ⟨B,u⟩ := b
    refine ⟨max A B,?_⟩
    intro q
    obtain ⟨p,d,e⟩ := t q
    obtain ⟨w,f,g⟩ := u q
    refine ⟨p+w,(natDegree_add_le p w).trans (max_le_max d f),?_⟩
    intro r
    rw [eval_add,e,g]
    simp [atPair,substitute]
  | mul_X P j a =>
    obtain ⟨A,t⟩ := a
    refine ⟨A+1,?_⟩
    intro q
    obtain ⟨p,d,e⟩ := t q
    fin_cases j
    · refine ⟨p*C (q:ℚ),natDegree_mul_le.trans (Nat.add_le_add d (by simp)),?_⟩
      intro r
      rw [eval_mul,e]
      simp [atPair,substitute]
    refine ⟨p*X,natDegree_mul_le.trans (Nat.add_le_add d (by simp)),?_⟩
    intro r
    rw [eval_mul,e]
    simp [atPair,substitute]

#print axioms vertical
#print axioms sections
end
end SigmaAxle

/- Uniform boundedness for every fibre including the exceptional vertical lines. -/

namespace SigmaAxle
noncomputable section
open Polynomial
open SigmaSpoke (delta)
open scoped Classical
variable {q r : ℕ}

theorem cap :
    ∃ M : ℕ, ∀ q : ℕ, ∀ S : Finset ℕ, (∀ r ∈ S, Fit q r) → S.card ≤ M := by
  obtain ⟨P,nP,h⟩ := closed
  obtain ⟨D,a⟩ := sections P
  choose b step using fixed
  obtain ⟨B,upper⟩ := ((vertical P nP).image b).bddAbove
  refine ⟨max D (B+1),?_⟩
  intro q S f
  obtain ⟨p,d,e⟩ := a q
  by_cases zero : p=0
  · have l : ∀ r : ℕ, atPair P q r=0 := by
      intro r
      rw [← e,zero,eval_zero]
    have k : b q ≤ B := upper ⟨q,l,rfl⟩
    have incl : S ⊆ Finset.range (B+1) := by
      intro r z
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((step q r (f r z)).trans k))
    exact le_trans (Finset.card_le_card incl) (by rw [Finset.card_range];exact le_max_right ..)
  apply le_trans _ (le_max_left ..)
  by_contra! t
  apply zero
  have inj : Function.Injective (fun i : ↥S => ((i.val:ℕ):ℚ)) :=
    Nat.cast_injective.comp Subtype.val_injective
  apply p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj
  · intro i
    rw [e,h _ _ (f _ i.property)]
  rw [Fintype.card_coe]
  exact d.trans_lt t

lemma symmetry (h : Fit q r) : Fit r q := by
  refine ⟨h.last,h.first,h.distinct.symm,?_⟩
  intro p a b
  rw [mul_comm]
  apply h.support p a
  unfold delta at b ⊢
  rwa [mul_comm (SigmaSpoke.tri r),mul_comm (r^2)] at b

theorem lists :
    ∃ M : ℕ, ∃ L : ℕ → Finset ℕ, (∀ q, (L q).card ≤ M) ∧
      ∀ q r : ℕ, r ∈ L q ↔ Fit q r := by
  choose b step using fixed
  obtain ⟨M,k⟩ := cap
  let L (q : ℕ) := (Finset.range (b q+1)).filter (Fit q)
  have eq (q r : ℕ) : r ∈ L q ↔ Fit q r := by
    unfold L
    rw [Finset.mem_filter,Finset.mem_range]
    exact and_iff_right_of_imp fun u => Nat.lt_succ_of_le (step q r u)
  exact ⟨M,L,fun q => k q (L q) (fun r h => (eq q r).mp h),eq⟩

#print axioms cap
#print axioms symmetry
#print axioms lists
end
end SigmaAxle

/- A universal list of partners for the two square divisors in a long constant run. -/

namespace SigmaAxle
noncomputable section
open Finset ArithmeticFunction SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open SigmaPlover (body)

def Allowed (L : ℕ → Finset ℕ) (P : Poly) (X : ℕ → ℕ) : Prop :=
  ∀ i k q r : ℕ, q.Prime → r.Prime → q ≠ r →
    (∀ j < k, body (X (i+j))=q^2*r^2) → 2*(σ 1 (q^2*r^2)-q^2*r^2) ≤ k →
    r ∈ L q ∧ q ∈ L r ∧ atPair P q r=0

theorem direct :
    ∃ M : ℕ, ∃ L : ℕ → Finset ℕ, ∃ P : Poly, P ≠ 0 ∧ (∀ q, (L q).card ≤ M) ∧
    ∀ n : ℕ, 1 < n → (∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) →
    let X := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (X i)) ∨ Allowed L P X := by
  obtain ⟨M,L,h,e⟩ := lists
  obtain ⟨P,nP,g⟩ := closed
  refine ⟨M,L,P,nP,h,?_⟩
  intro n hn ok X
  by_cases done : ∃ i, Squarefree (X i)
  · exact Or.inl done
  have step (i : ℕ) : X (i+1)=σ 1 (X i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1 < X i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit X := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  right
  intro i k q r a b c l s
  rw [SigmaSpoke.sigma_eval a b c] at s
  have w : Fit q r := ⟨a.one_lt,b.one_lt,c,SigmaSpoke.regular_of_run o l a b c s⟩
  exact ⟨(e q r).mpr w,(e r q).mpr (symmetry w),g q r w⟩

#print axioms direct
end
end SigmaAxle
