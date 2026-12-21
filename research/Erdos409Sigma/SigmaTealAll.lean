import Mathlib

/-! A rigidity theorem for polynomial graphs over the cubic of two repeated squares. -/

/- The binary reduction of the square-pair condition. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
local notation "F" => ZMod 2
local notation "B₀" => Polynomial (ZMod 2)
variable {P L R : B₀} {m n : ℕ}

def T : B₀ := X+1
def A : B₀ := X^2+X+1

lemma two : (2:B₀)=0 := by
  have h : (2:F)=0 := by decide
  simpa only [map_ofNat,map_zero] using congrArg (C : F →+* B₀) h

lemma twice (P : B₀) : P+P=0 := by rw [← two_mul,two,zero_mul]

lemma zero_of_mul (P Q : B₀) : 2*P*Q=0 := by rw [two,zero_mul,zero_mul]

lemma tdeg : T.natDegree=1 := by unfold T; rw [← C_1, natDegree_X_add_C]
lemma adeg : A.natDegree=2 := by
  have h : (X:B₀).natDegree < (X^2:B₀).natDegree := by simp
  unfold A
  rw [← C_1,natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt h,natDegree_X_pow]

lemma tn : T≠0 := ne_zero_of_natDegree_gt (by rw [tdeg]; exact zero_lt_one)
lemma an : A≠0 := ne_zero_of_natDegree_gt (by rw [adeg]; exact one_lt_two)

lemma dt : derivative T=1 := by simp [T]

lemma da : derivative A=1 := by
  have h : (2:F)=0 := by decide
  simp [A,derivative_pow,h]

lemma ac : IsCoprime A T := by
  refine ⟨1,-X,?_⟩
  unfold A T
  ring

lemma sep : Squarefree A := by
  apply Separable.squarefree
  rw [separable_def,da]
  exact isCoprime_one_right

lemma shift : A=T^2+T+1 := by
  unfold A T
  linear_combination -(X+1)*two

#print axioms two
#print axioms twice
#print axioms zero_of_mul
#print axioms tdeg
#print axioms adeg
#print axioms tn
#print axioms an
#print axioms dt
#print axioms da
#print axioms ac
#print axioms sep
#print axioms shift
end
end SigmaTeal

/- A square factor and its degree over the binary field. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
local notation "F" => ZMod 2
local notation "B₀" => Polynomial (ZMod 2)
variable {P L R : B₀} {m n : ℕ}

lemma unit_eq {u : F} (h : u≠0) : u=1 := by
  have ht : ∀ i : F, i≠0 → i=1 := by decide
  exact ht u h

lemma power (h : P ∣ T^m) : P = T^P.natDegree := by
  have ht : Prime T := prime_of_degree_eq_one (by rw [degree_eq_natDegree tn,tdeg]; rfl)
  obtain ⟨i,_,⟨v,hv⟩⟩ := (dvd_prime_pow ht _).mp h
  have hu : (v:B₀)=1 := by
    obtain ⟨r,hr,he⟩ := Polynomial.isUnit_iff.mp v.isUnit
    rw [← he,unit_eq hr.ne_zero,C_1]
  rw [hu,mul_one] at hv
  rw [hv,natDegree_pow,tdeg,mul_one]

lemma binary_degree (hp : 2≤ P.natDegree) :
    (T*P^2+A*(P+1)).natDegree = 2*P.natDegree+1 := by
  have hn : P≠0 := ne_zero_of_natDegree_gt (show 1< P.natDegree from hp)
  have he : (T*P^2).natDegree=1+2*P.natDegree := by
    rw [natDegree_mul tn (pow_ne_zero _ hn),tdeg,natDegree_pow]
  have hv : (A*(P+1)).natDegree≤2+P.natDegree := by
    have hl : (P+1).natDegree=P.natDegree := by rw [← C_1, natDegree_add_C]
    exact natDegree_mul_le.trans (by rw [adeg,hl])
  rw [natDegree_add_eq_left_of_natDegree_lt (by omega : (A*(P+1)).natDegree<(T*P^2).natDegree),he]
  omega

lemma parts (h : T*P^2+A*(P+1)=T^(2*n+1)) :
    ∃ L : B₀, P+T^n=A*L ∧ P+1=T*A*L^2 := by
  have ht : T*(P+T^n)^2=A*(P+1) := by
    rw [add_sq,zero_of_mul,add_zero,←pow_mul, mul_comm n 2]
    rw [mul_add,←pow_succ',←h]
    linear_combination T*P^2*two
  have hl : A ∣ (P+T^n)^2 := ac.dvd_of_dvd_mul_left (by rw [ht]; exact dvd_mul_right _ _)
  obtain ⟨L,he⟩ := sep.isRadical 2 _ hl
  refine ⟨L,he,mul_left_cancel₀ an ?_⟩
  rw [←ht,he]
  ring

lemma part_degree (hp : 2≤ P.natDegree) (hl : P+1=T*A*L^2) :
    L≠0 ∧ P.natDegree=3+2*L.natDegree := by
  have he : (P+1).natDegree=P.natDegree := by rw [← C_1, natDegree_add_C]
  rw [hl] at he
  have hn : L≠0 := by
    intro hz
    rw [hz] at he
    simp at he
    omega
  rw [natDegree_mul (mul_ne_zero tn an) (pow_ne_zero _ hn),natDegree_mul tn an,
    natDegree_pow,tdeg,adeg] at he
  exact ⟨hn,by omega⟩

#print axioms unit_eq
#print axioms power
#print axioms binary_degree
#print axioms parts
#print axioms part_degree
end
end SigmaTeal

/- A derivative comparison forces the remaining factor to be constant. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
local notation "F" => ZMod 2
local notation "B₀" => Polynomial (ZMod 2)
variable {P L R : B₀} {m n : ℕ}

lemma odd_diff (h : n=3+2*m) : T * derivative (T^n) = T^n := by
  have hu : (n:F)=1 := by
    rw [h,Nat.cast_add,Nat.cast_mul]
    have he : ((2:ℕ):F)=0 := by decide
    rw [he,zero_mul,add_zero]
    decide
  rw [derivative_pow,hu,C_1,one_mul,dt,mul_one,←pow_succ']
  congr 1
  omega

lemma reduce (hn : n=3+2*L.natDegree) (h : T^n+1=A*(T*L^2+L)) :
    T^2*L^2 = A*L-T*L-T*A*derivative L-1 := by
  have hd : derivative (L^2)=0 := by
    have he : ((2:ℕ):F)=0 := by decide
    rw [derivative_pow,he,map_zero,zero_mul,zero_mul]
  have hh := congrArg (fun p => T*derivative p) h
  simp only [map_add,derivative_one,add_zero,odd_diff hn,derivative_mul,da,dt,hd,mul_zero,
    one_mul] at hh
  linear_combination h - hh

lemma constant (hl : L≠0)
    (h : T^2*L^2=A*L-T*L-T*A*derivative L-1) : L=1 := by
  have he : (T^2*L^2).natDegree=2+2*L.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ tn) (pow_ne_zero _ hl),natDegree_pow,natDegree_pow,
      tdeg,mul_one]
  have hz : L.natDegree=0 := by
    by_contra hn
    rw [h] at he
    have h1 := natDegree_sub_le (A*L-T*L-T*A*derivative L) 1
    have h2 := natDegree_sub_le (A*L-T*L) (T*A*derivative L)
    have h3 := natDegree_sub_le (A*L) (T*L)
    have h4 := natDegree_mul_le (p:=T*A) (q:=derivative L)
    have h5 := natDegree_mul_le (p:=T) (q:=A)
    have h6 := natDegree_mul_le (p:=A) (q:=L)
    have h7 := natDegree_mul_le (p:=T) (q:=L)
    have h8 := natDegree_derivative_lt hn
    have h9 := tdeg
    have h10 := adeg
    rw [natDegree_one] at h1
    omega
  obtain ⟨r,hr⟩ := natDegree_eq_zero.mp hz
  have he' : r≠0 := fun eh => hl (by rw [← hr,eh,map_zero])
  rw [← hr,unit_eq he',C_1]

theorem binary (hp : 2≤ P.natDegree) (h : T*P^2+A*(P+1) ∣ T^m) :
    P=X^3 := by
  have hu := power h
  rw [binary_degree hp] at hu
  obtain ⟨L,h1,h2⟩ := parts hu
  obtain ⟨hl,hn⟩ := part_degree hp h2
  have hv : T^P.natDegree + 1=A*(T*L^2+L) := by
    linear_combination h1+h2-P*two
  have hr := constant hl (reduce hn hv)
  rw [hr,one_pow,mul_one] at h2
  unfold A T at h2
  linear_combination h2 + (X^2+X)*two

#print axioms odd_diff
#print axioms reduce
#print axioms constant
#print axioms binary
end
end SigmaTeal

/- A specialization of the cubic in homogeneous coordinates. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {K J : Type*} [CommRing K] [CommRing J]
variable {P R : K[X]} {k : K} {m n : ℕ}

def plane (P : K[X]) (k : K) : K[X] :=
  (X+1)*P^2+(X^2+X+1)*C k*(P+C k)

lemma map_plane (f : K →+* J) :
    (plane P k).map f=plane (P.map f) (f k) := by
  simp [plane]

lemma eval_plane (q : K) :
    (plane P k).eval q = (q+1)*(P.eval q)^2+(q^2+q+1)*k*(P.eval q+k) := by
  simp [plane]

lemma origin : (plane P k).eval 0 = (P.eval 0)^2+k*(P.eval 0+k) := by
  simp [eval_plane]

lemma minus_one : (plane P k).eval (-1)=k*(P.eval (-1)+k) := by
  rw [eval_plane]; ring

lemma deg_one [Nontrivial K] : (X+1:K[X]).natDegree=1 := by
  rw [← C_1, natDegree_X_add_C]

lemma deg_two [Nontrivial K] : (X^2+X+1:K[X]).natDegree=2 := by
  have h : (X:K[X]).natDegree < (X^2:K[X]).natDegree := by simp
  rw [← C_1,natDegree_add_C,natDegree_add_eq_left_of_natDegree_lt h,natDegree_X_pow]

lemma lc_one [Nontrivial K] : (X+1:K[X]).leadingCoeff=1 := by
  simpa using (monic_X_add_C (1:K)).leadingCoeff

lemma lc_two [Nontrivial K] : (X^2+X+1:K[X]).leadingCoeff=1 := by
  have h : (X:K[X]).natDegree<(X^2:K[X]).natDegree := by simp
  have h' : (1:K[X]).natDegree<(X^2+X:K[X]).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt h]; simp
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree h'),
    leadingCoeff_add_of_degree_lt' (degree_lt_degree h), leadingCoeff_X_pow]

#print axioms map_plane
#print axioms eval_plane
#print axioms origin
#print axioms minus_one
#print axioms deg_one
#print axioms deg_two
#print axioms lc_one
#print axioms lc_two
end
end SigmaTeal

/- The plane polynomial vanishes identically only in characteristic three or on a zero pair. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {K : Type*} [Field K] {P : K[X]} {k : K}

lemma no_plane_zero (h : plane P k=0) (hk : k≠0) : (3:K)=0 := by
  have he : P.eval (-1)+k=0 := by
    have e := minus_one (P:=P) (k:=k)
    rw [h,eval_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hk
  have ht : X+1 ∣ P+C k := by
    rw [show (X+1:K[X])=X-C (-1) by simp,dvd_iff_isRoot,IsRoot.def,eval_add,eval_C]
    exact he
  obtain ⟨L,hL⟩ := ht
  have hl : P^2+(X^2+X+1)*C k*L=0 := by
    apply mul_left_cancel₀ (show (X+1:K[X])≠0 from
      ne_zero_of_natDegree_gt (by rw [deg_one]; exact zero_lt_one))
    unfold plane at h
    rw [hL,mul_left_comm ((X^2+X+1)*C k),←mul_add] at h
    rwa [mul_zero]
  have hu : L ∣ C (k^2) := by
    refine ⟨(X+1)*(C k-P)-(X^2+X+1)*C k,?_⟩
    rw [map_pow]
    linear_combination hl + (C k-P)*hL
  have hd := natDegree_le_of_dvd hu (by simp [hk])
  rw [natDegree_C] at hd
  obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
  have h1 := congrArg (eval (-1)) hl
  simp only [eval_add,eval_pow,eval_mul,eval_X,eval_one,eval_C,eval_zero] at h1
  have hv : c = -k := by
    apply mul_left_cancel₀ hk
    linear_combination h1 - (P.eval (-1)-k)*he
  have h2 := congrArg (eval 0) hL
  have h3 := origin (P:=P) (k:=k)
  rw [h,eval_zero] at h3
  rw [hv] at h2
  simp only [eval_add,eval_mul,eval_X,eval_one,eval_C] at h2
  apply mul_left_cancel₀ (pow_ne_zero 2 hk)
  linear_combination -h3 - (P.eval 0-k)*h2

lemma plane_zero (h : plane P k=0) (hk : k=0) : P=0 := by
  have hu : (X+1:K[X])≠0 := ne_zero_of_natDegree_gt (by rw [deg_one]; exact zero_lt_one)
  simp [plane,hk,hu] at h
  exact h

#print axioms no_plane_zero
#print axioms plane_zero
end
end SigmaTeal

/- Primitive integral parts of divisors supported at the eighth roots of unity. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

def fixed (n : ℕ) : ℤ[X] := (X^8-1)^n

def Only (P : ℤ[X]) : Prop :=
  ∃ m : ℕ, P.map (Int.castRingHom ℚ) ∣ (fixed m).map (Int.castRingHom ℚ)

def Reduced (P : ℤ[X]) (k : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℤ) ∣ k → ¬ C (p:ℤ) ∣ P

lemma fixed_monic (n : ℕ) : (fixed n).Monic := by
  unfold fixed
  apply Monic.pow
  simpa using (monic_X_pow_sub_C (1:ℤ) (show 8≠0 by decide))

lemma fixed_unit (n : ℕ) : IsUnit ((fixed n).eval 0) := by
  simp [fixed]
  exact (isUnit_one.neg).pow n

lemma Only.integral (h : Only Q) :
    ∃ n : ℕ, Q.primPart ∣ fixed n := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n,(IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ Q.isPrimitive_primPart).mpr ?_⟩
  apply dvd_trans _ hn
  apply Polynomial.map_dvd
  exact ⟨C Q.content,by rw [mul_comm]; exact Q.eq_C_content_mul_primPart⟩

lemma Only.leading (h : Only Q) : C Q.leadingCoeff ∣ Q := by
  obtain ⟨n,J,hJ⟩ := h.integral
  have hl := (fixed_monic n).leadingCoeff
  rw [hJ,leadingCoeff_mul] at hl
  have he : Q.leadingCoeff=Q.content*Q.primPart.leadingCoeff := by
    simpa only [leadingCoeff_mul,leadingCoeff_C] using
      congrArg leadingCoeff Q.eq_C_content_mul_primPart
  refine ⟨C J.leadingCoeff*Q.primPart,?_⟩
  rw [he,map_mul,←mul_assoc,mul_assoc (C Q.content),←map_mul,hl,map_one,mul_one]
  exact Q.eq_C_content_mul_primPart

lemma Only.origin_dvd (h : Only Q) : Q.eval 0 ∣ Q.leadingCoeff := by
  obtain ⟨n,J,hJ⟩ := h.integral
  have hl := fixed_unit n
  rw [hJ,eval_mul] at hl
  have hu : IsUnit (Q.primPart.eval 0) := isUnit_of_mul_isUnit_left hl
  have hd : Q.primPart.eval 0 ∣ Q.primPart.leadingCoeff := hu.dvd
  have h1 := congrArg (eval 0) Q.eq_C_content_mul_primPart
  rw [eval_mul,eval_C] at h1
  have h2 := congrArg leadingCoeff Q.eq_C_content_mul_primPart
  rw [leadingCoeff_mul,leadingCoeff_C] at h2
  rw [h1,h2]
  exact mul_dvd_mul_left _ hd

#print axioms fixed_monic
#print axioms fixed_unit
#print axioms Only.integral
#print axioms Only.leading
#print axioms Only.origin_dvd
end
end SigmaTeal

/- The common factor of the coefficients can only contain a single factor of three. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

lemma map_zero_iff (P : ℤ[X]) (p : ℕ) :
    P.map (Int.castRingHom (ZMod p))=0 ↔ C (p:ℤ) ∣ P := by
  rw [Polynomial.C_dvd_iff_dvd_coeff]
  constructor
  · intro h i
    have he := congrArg (fun Q => coeff Q i) h
    simp only [coeff_map,Int.coe_castRingHom,coeff_zero] at he
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
  · intro h
    ext i
    rw [coeff_map,coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i)

lemma content_prime (h : Reduced P k) (hp : p.Prime)
    (hd : C (p:ℤ) ∣ plane P k) : p=3 ∧ ¬(p:ℤ) ∣ k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := (map_zero_iff (plane P k) p).mpr hd
  rw [map_plane,Int.coe_castRingHom] at he
  have hn : (k:ZMod p)≠0 := by
    intro ht
    exact h p hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ht)
      ((map_zero_iff _ _).mp (plane_zero he ht))
  have hh := no_plane_zero he hn
  have hv : p ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hh)
  exact ⟨(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hv,
    fun e => hn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr e)⟩

lemma no_nine (hk : ¬3 ∣ k) : ¬9 ∣ c^2+k*(c+k) := by
  intro he
  have ht : ∀ t v : ZMod 9, t^2+v*(t+v)=0 → 3 ∣ v.val := by decide +kernel
  have hr : (c:ZMod 9)^2+k*(c+k)=0 := by
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd (c^2+k*(c+k)) 9).mpr (by simpa using he)
    simpa using hu
  have hn := ht c k hr
  have hu : (9:ℤ) ∣ ((k:ZMod 9).val:ℤ)-k := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (((k:ZMod 9).val:ℤ)-k) 9).mp
      (by simp)
  omega

lemma no_leading_square (h : Reduced P k) (hs : Only (plane P k)) (hp : p.Prime)
    (hd : (p:ℤ)^2 ∣ (plane P k).leadingCoeff) : False := by
  have hl := hs.leading
  have he := ((dvd_pow_self (p:ℤ) (by decide : 2≠0)).trans hd)
  have hc := content_prime h hp ((map_dvd C he).trans hl)
  have hi : (p:ℤ)^2 ∣ (plane P k).eval 0 := by
    have ht := (map_dvd C hd).trans hl
    obtain ⟨W,hw⟩ := ht
    rw [hw,eval_mul,eval_C]
    exact dvd_mul_right _ _
  rw [origin] at hi
  obtain ⟨rfl,hn⟩ := hc
  exact no_nine (c:=P.eval 0) (by simpa using hn) (by simpa using hi)

#print axioms map_zero_iff
#print axioms content_prime
#print axioms no_nine
#print axioms no_leading_square
end
end SigmaTeal

/- Two possible leading coefficients after removing content. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

lemma front_degree (hp : 0< P.natDegree) :
    ((X+1)*P^2).natDegree = 1+2*P.natDegree := by
  have hn := ne_zero_of_natDegree_gt hp
  have ht : (X+1:ℤ[X])≠0 := ne_zero_of_natDegree_gt (by rw [deg_one]; exact zero_lt_one)
  rw [natDegree_mul ht (pow_ne_zero _ hn),deg_one,natDegree_pow]

lemma back_degree (hp : 0< P.natDegree) (hk : 0< k) :
    ((X^2+X+1)*C k*(P+C k)).natDegree = 2+P.natDegree := by
  have ha : (X^2+X+1:ℤ[X])≠0 := ne_zero_of_natDegree_gt (by rw [deg_two]; exact one_lt_two)
  have hn : P+C k≠0 := ne_zero_of_natDegree_gt (by rw [natDegree_add_C]; exact hp)
  have ht : C k≠0 := by simpa using hk.ne'
  rw [natDegree_mul (mul_ne_zero ha ht) hn,natDegree_mul ha ht,
    deg_two,natDegree_C,natDegree_add_C,add_zero]

lemma lead_high (hp : 2≤ P.natDegree) (hk : 0< k) :
    (plane P k).leadingCoeff=P.leadingCoeff^2 := by
  have h0 : 0< P.natDegree := by omega
  unfold plane
  rw [leadingCoeff_add_of_degree_lt' (degree_lt_degree (by
    rw [front_degree h0,back_degree h0 hk];omega)),leadingCoeff_mul,lc_one,
    leadingCoeff_pow,one_mul]

lemma lead_low (hp : P.natDegree=1) (hk : 0< k) (hl : 0< P.leadingCoeff) :
    (plane P k).leadingCoeff=P.leadingCoeff*(P.leadingCoeff+k) := by
  have h0 : 0< P.natDegree := by omega
  have h1 := front_degree h0
  have h2 := back_degree h0 hk
  rw [hp] at h1 h2
  have hm := degree_eq_natDegree (ne_zero_of_natDegree_gt (show 0<((X+1)*P^2).natDegree by rw [h1]; decide))
  have hn := degree_eq_natDegree (ne_zero_of_natDegree_gt (show
      0<((X^2+X+1)*C k*(P+C k)).natDegree by rw [h2]; decide))
  have ht : (C k).degree< P.degree := degree_lt_degree (by rw [natDegree_C]; exact h0)
  unfold plane
  rw [leadingCoeff_add_of_degree_eq (by rw [hm,hn,h1,h2])]
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,lc_one,lc_two,
      leadingCoeff_C,leadingCoeff_pow,leadingCoeff_add_of_degree_lt' ht]
    ring
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,lc_one,lc_two,
      leadingCoeff_C,leadingCoeff_pow,leadingCoeff_add_of_degree_lt' ht]
    positivity

#print axioms front_degree
#print axioms back_degree
#print axioms lead_high
#print axioms lead_low
end
end SigmaTeal

/- Normalization in degree one and in higher degree. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

lemma three (h : Reduced P k) (hs : Only (plane P k))
    (hc : 1< c) (hd : c ∣ (plane P k).leadingCoeff) : 3 ∣ c := by
  obtain ⟨p,hp,he⟩ := Nat.exists_prime_and_dvd (show c.natAbs≠1 by omega)
  have hh : (p:ℤ) ∣ c := Int.natAbs_dvd_natAbs.mp (by simpa using he)
  have hu := content_prime h hp ((map_dvd C (hh.trans hd)).trans hs.leading)
  rw [hu.1] at hh
  simpa using hh

lemma leading_three (h : Reduced P k) (hs : Only (plane P k))
    (hl : 1<(plane P k).leadingCoeff) : (plane P k).leadingCoeff=3 := by
  obtain ⟨d,hd⟩ := three h hs hl dvd_rfl
  have hn : 0< d := by omega
  by_contra e
  have ht := three h hs (show 1< d by omega) (by rw [hd]; exact dvd_mul_left _ _)
  apply no_leading_square h hs (by decide : Nat.Prime 3)
  rw [hd]
  exact (by simpa [sq] using (mul_dvd_mul_left (3:ℤ) ht))

lemma plane_pos (P : ℤ[X]) (hk : 0< k) : 0<(plane P k).eval 0 := by
  rw [origin]
  nlinarith [sq_nonneg (2*P.eval 0+k)]

lemma high (h : Reduced P k) (hs : Only (plane P k))
    (hk : 0< k) (hp : 2≤ P.natDegree) :
    (plane P k).leadingCoeff=1 ∧ k=1 ∧ (P.eval 0=0 ∨ P.eval 0= -1) := by
  have he := lead_high (P:=P) hp hk
  have hl : P.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (show 1< P.natDegree from hp))
  have hm : (plane P k).leadingCoeff=1 := by
    have hu : 0<(plane P k).leadingCoeff := he ▸ sq_pos_of_ne_zero hl
    by_contra e
    have h3 := leading_three h hs (by omega)
    rw [he] at h3
    have : IsSquare (3:ℤ) := (isSquare_iff_exists_sq _).mpr ⟨P.leadingCoeff,h3.symm⟩
    norm_num at this
  have ht : (plane P k).eval 0=1 :=
    Int.eq_one_of_dvd_one (plane_pos _ hk).le (hm ▸ hs.origin_dvd)
  rw [origin] at ht
  have hv : k=1 := by
    by_contra e
    have hc : 2≤ k := by omega
    nlinarith [sq_nonneg (2*P.eval 0+k)]
  refine ⟨hm,hv,?_⟩
  have hu : P.eval 0*(P.eval 0+1)=0 := by rw [hv] at ht; linarith
  exact (mul_eq_zero.mp hu).imp_right (fun hw => by omega)

lemma low (h : Reduced P k) (hs : Only (plane P k))
    (hk : 0< k) (hp : P.natDegree=1) (hl : 0< P.leadingCoeff) :
    k=2 ∧ P=X-1 := by
  have he := lead_low hp hk hl
  have ht := leading_three h hs (by rw [he]; nlinarith)
  have hu : P.leadingCoeff=1 := by
    by_contra e
    have hv : 2≤ P.leadingCoeff := by omega
    nlinarith
  have hv : k=2 := by rw [hu] at he; omega
  have hw := Int.le_of_dvd (by omega : 0<(plane P k).leadingCoeff) hs.origin_dvd
  rw [ht,origin,hv] at hw
  have hg : P.eval 0= -1 := by nlinarith [sq_nonneg (P.eval 0+1)]
  have ht' := eq_X_add_C_of_degree_eq_one (p:=P)
    (by rw [degree_eq_natDegree (leadingCoeff_ne_zero.mp hl.ne'),hp];rfl)
  rw [ht',hu] at hg ⊢
  simp at hg
  simp [hg,sub_eq_add_neg,hv]

#print axioms three
#print axioms leading_three
#print axioms plane_pos
#print axioms high
#print axioms low
end
end SigmaTeal

/- Return from the binary calculation to the constant term over the integers. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

lemma eighth (n : ℕ) :
    (fixed n).map (Int.castRingHom (ZMod 2)) = T^(8*n) := by
  have step (p : (ZMod 2)[X]) : (p+1)^2=p^2+1 := by rw [add_sq,zero_of_mul,add_zero,one_pow]
  have hh : (1:(ZMod 2)[X])= -1 := eq_neg_of_add_eq_zero_left (twice _)
  unfold fixed
  simp only [Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_one]
  rw [pow_mul,show T^8=(((X+1)^2)^2)^2 by unfold T; ring,step,step,step]
  rw [← pow_mul,←pow_mul,sub_eq_add_neg,←hh]

lemma high_zero (h : Reduced P k) (hs : Only (plane P k))
    (hk : 0< k) (hp : 2≤ P.natDegree) : k=1 ∧ P.eval 0=0 := by
  obtain ⟨he,rfl,hc⟩ := high h hs hk hp
  have ht : (plane P 1).Monic := he
  have hu : (Int.castRingHom (ZMod 2)) P.leadingCoeff≠0 := by
    have hl := lead_high hp (by decide : (0:ℤ)<1)
    have hm : P.leadingCoeff^2=1 := hl.symm.trans he
    have hv := congrArg (Int.castRingHom (ZMod 2)) hm
    rw [map_pow,map_one] at hv
    intro hf
    rw [hf] at hv
    simp at hv
  obtain ⟨n,hn⟩ := hs
  have hd : plane P 1 ∣ fixed n :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ ht.isPrimitive).mpr hn
  have hv := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hd
  rw [map_plane,eighth,map_one] at hv
  simp only [plane,C_1,mul_one] at hv
  have hq := binary (P:=P.map (Int.castRingHom (ZMod 2)))
    (by rw [natDegree_map_of_leadingCoeff_ne_zero _ hu];exact hp) hv
  refine ⟨rfl,hc.resolve_right ?_⟩
  intro hc'
  have hm := congrArg (eval (0:ZMod 2)) hq
  rw [show (0:ZMod 2)=Int.castRingHom _ (0:ℤ) from (map_zero _).symm,
    eval_map_apply,hc',map_neg,map_one,map_zero] at hm
  simp at hm

#print axioms eighth
#print axioms high_zero
end
end SigmaTeal

/- Two polynomial divisibilities exclude a coprime point on any graph. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

def control (P : ℤ[X]) (k : ℤ) := X^2*P^2-C (k^2)

def Captured (P Q : ℤ[X]) : Prop :=
  ∃ m : ℕ, P.map (Int.castRingHom ℚ) ∣ (Q.map (Int.castRingHom ℚ))^m

lemma Capture_fixed (h : Captured Q (X^8-1)) : Only Q := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by unfold fixed; rw [Polynomial.map_pow]; exact hn⟩

lemma special : ¬Captured (plane (X-1) 2) (control (X-1) 2) := by
  rintro ⟨n,hn⟩
  have hd := _root_.map_dvd (aeval Complex.I) hn
  simp only [plane,control,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_C,
    map_add,map_mul,map_pow,map_sub,map_one,aeval_C,aeval_X,Int.coe_castRingHom,
    Complex.I_sq] at hd
  norm_num at hd
  have hi := Complex.I_sq
  have h1 : (Complex.I+1)*(Complex.I-1)^2+Complex.I*2*(Complex.I-1+2)=0 := by
    linear_combination (Complex.I+1)*hi
  have h2 : -(Complex.I-1)^2-4≠0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [sq,Complex.mul_re] at hh
  exact h2 (hd h1).1

lemma const_exclude {a b : ℕ} (hp : P.natDegree=0) (hk : 0< k)
    (hb : 1< b) (he : P.eval (a:ℤ)=k*b) (hs : Only (plane P k)) : False := by
  obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp hp
  rw [eval_C] at he
  have hp' : k< c := by
    rw [he]
    exact lt_mul_of_one_lt_right hk (by exact_mod_cast hb)
  have hc := hk.trans hp'
  have hl : (plane (C c) k).leadingCoeff=k*(c+k) := by
    unfold plane
    rw [←map_add]
    have h1 : ((X+1)*(C c)^2).natDegree ≤ 1 := by
      apply natDegree_mul_le.trans
      rw [deg_one,natDegree_pow,natDegree_C]
    have h2 : ((X^2+X+1)*C k*C (c+k)).natDegree=2 := by
      rw [mul_assoc,←map_mul,mul_comm,natDegree_C_mul (by positivity),deg_two]
    rw [leadingCoeff_add_of_degree_lt (degree_lt_degree (by omega)),leadingCoeff_mul,
      leadingCoeff_mul,lc_two,leadingCoeff_C,leadingCoeff_C,one_mul]
  have ht := Int.le_of_dvd (show 0<(plane (C c) k).leadingCoeff by rw [hl]; positivity)
    hs.origin_dvd
  rw [hl,origin,eval_C] at ht
  nlinarith

#print axioms Capture_fixed
#print axioms special
#print axioms const_exclude
end
end SigmaTeal

/- A purely algebraic obstruction to a coprime pair on a fixed polynomial graph. -/

namespace SigmaTeal
noncomputable section
open Polynomial
open scoped Classical
variable {P R Q : ℤ[X]} {k c : ℤ} {m n p : ℕ}

lemma positive_line {a b : ℕ} (hp : P.natDegree=1) (hk : 0< k) (hb : 1< b)
    (he : P.eval (a:ℤ)=k*b) (ha : P.eval 0<(a:ℤ)) : 0< P.leadingCoeff := by
  have hn := ne_zero_of_natDegree_gt (show 0< P.natDegree by omega)
  have hf := eq_X_add_C_of_degree_eq_one (p:=P) (by rw [degree_eq_natDegree hn,hp];rfl)
  have hv := leadingCoeff_ne_zero.mpr hn
  rw [hf] at he ha
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,zero_add,coeff_zero_eq_eval_zero] at he ha
  by_contra! h
  have ht : P.leadingCoeff ≤ -1 := by omega
  have hl : 0< k*b := by positivity
  nlinarith [mul_le_mul_of_nonneg_right ht (Int.natCast_nonneg a)]

theorem graph {a b : ℕ} (hk : 0< k) (h : Reduced P k)
    (hfixed : Captured (plane P k) (X^8-1))
    (hs : Captured (plane P k) (control P k))
    (ha : 1< a) (hb : 1< b) (hc : a.Coprime b)
    (he : P.eval (a:ℤ)=k*b) : (a:ℤ) ≤ P.eval 0 := by
  by_contra! hh
  have hn := Capture_fixed hfixed
  by_cases h0 : P.natDegree=0
  · exact const_exclude h0 hk hb he hn
  by_cases h1 : P.natDegree=1
  · obtain ⟨rfl,rfl⟩ := low h hn hk h1 (positive_line h1 hk hb he hh)
    exact special hs
  obtain ⟨rfl,hz⟩ := high_zero h hn hk (by omega)
  have hd : X ∣ P := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
  obtain ⟨L,hL⟩ := hd
  rw [hL,eval_mul,eval_X,one_mul] at he
  have hu : a ∣ b := Int.natCast_dvd_natCast.mp ⟨L.eval (a:ℤ),he.symm⟩
  have hv : a ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl a) hu
  exact ha.ne (Nat.eq_one_of_dvd_one hv).symm

#print axioms positive_line
#print axioms graph
end
end SigmaTeal
