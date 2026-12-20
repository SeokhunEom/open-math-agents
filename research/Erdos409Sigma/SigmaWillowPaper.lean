import SigmaMossPaper

/-! Seven changes modulo five for quartic and quintic rational paths with a common sampled input. -/

/-! Coefficientwise reduction is compatible with polynomial operations. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

def Mod (P : ℚ[X]) (p : K[X]) := ∀ i,Red (P.coeff i) (p.coeff i)

lemma Mod.eq (f : Mod P p) (h : Mod P q) : p=q :=
  Polynomial.ext fun i => (f i).eq (h i)

lemma Mod.zero : Mod 0 0 := by
  intro i
  simp only [coeff_zero]
  exact Red.zero

lemma Mod.const (h : Red x u) : Mod (C x) (C u) := by
  intro i
  rw [coeff_C,coeff_C]
  split <;> first | exact h | exact Red.zero

lemma Mod.one : Mod 1 1 := by simpa using const Red.one

lemma Mod.var : Mod X X := by
  intro i
  rw [coeff_X,coeff_X]
  split <;> first | exact Red.one | exact Red.zero

lemma Mod.add (f : Mod P p) (h : Mod Q q) : Mod (P+Q) (p+q) := by
  intro i
  rw [coeff_add,coeff_add]
  exact (f i).add (h i)

lemma Mod.sub (f : Mod P p) (h : Mod Q q) : Mod (P-Q) (p-q) := by
  intro i
  rw [coeff_sub,coeff_sub]
  exact (f i).sub (h i)

lemma sum_mod {α : Type} (s : Finset α) (f : α → ℚ) (h : α → K)
    (t : ∀ i,Red (f i) (h i)) : Red (∑ i∈s,f i) (∑ i∈s,h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Red.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (t i).add ih

lemma Mod.mul (f : Mod P p) (h : Mod Q q) : Mod (P*Q) (p*q) := by
  intro i
  rw [coeff_mul,coeff_mul]
  exact sum_mod _ _ _ fun a => (f a.1).mul (h a.2)

lemma Mod.pow (f : Mod P p) (m : ℕ) : Mod (P^m) (p^m) := by
  induction m with
  | zero => simpa using Mod.one
  | succ m ih => rw [pow_succ,pow_succ];exact ih.mul f

lemma Mod.degree (f : Mod P p) : p.natDegree≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := f i
  rw [coeff_eq_zero_of_natDegree_lt hi] at e
  exact e.eq Red.zero

#print axioms Mod.eq
#print axioms Mod.zero
#print axioms Mod.const
#print axioms Mod.one
#print axioms Mod.var
#print axioms Mod.add
#print axioms Mod.sub
#print axioms sum_mod
#print axioms Mod.mul
#print axioms Mod.pow
#print axioms Mod.degree
end
end SigmaWillow

/-! Rescale a finite set so every entry reduces and at least one entry is a unit. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

def Int5 (x : ℚ) := ∃ u,Red x u

lemma Int5.mul (f : Int5 x) (h : Int5 y) : Int5 (x*y) := by
  obtain ⟨a,ha⟩ := f
  obtain ⟨b,hb⟩ := h
  exact ⟨_,ha.mul hb⟩

lemma Int5.divisor (f : Int5 (x*y)) (h : Red x u) (g : u≠0) : Int5 y := by
  obtain ⟨v,hv⟩ := f
  have hx : x≠0 := fun he => g ((he ▸ h : Red 0 u).eq Red.zero)
  have k := (h.inv g).mul hv
  rw [inv_mul_cancel_left₀ hx] at k
  exact ⟨_,k⟩

lemma top_aux (S : Finset ℚ) (y : ℚ) (h : y≠0) :
    ∃ x∈insert y S,x≠0 ∧ ∀ z∈insert y S,Int5 (x⁻¹*z) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨y,by simp,h,?_⟩
    intro z hz
    simp at hz
    rw [hz,inv_mul_cancel₀ h]
    exact ⟨1,Red.one⟩
  | @insert a S _ ih =>
    obtain ⟨x,hx,k,f⟩ := ih
    rw [Finset.insert_comm]
    by_cases g : Int5 (x⁻¹*a)
    · refine ⟨x,Finset.mem_insert_of_mem hx,k,?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact g
      exact f z hz
    have l := (SigmaMoss.split (x⁻¹*a)).resolve_left g
    rw [mul_inv_rev,inv_inv] at l
    have p : a≠0 := by
      rintro rfl
      exact g (by rw [mul_zero];exact ⟨_,Red.zero⟩)
    refine ⟨a,Finset.mem_insert_self _ _,p,?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · rw [inv_mul_cancel₀ p];exact ⟨_,Red.one⟩
    have j := Int5.mul (x:=a⁻¹*x) ⟨_,l⟩ (f z hz)
    rwa [mul_assoc,mul_inv_cancel_left₀ k] at j

lemma normalize (S : Finset ℚ) (h : ∃ y∈S,y≠0) :
    ∃ t : ℚ,t≠0 ∧ (∀ z∈S,Int5 (t*z)) ∧ ∃ y∈S,t*y=1 := by
  obtain ⟨y,hy,g⟩ := h
  obtain ⟨x,hx,k,f⟩ := top_aux S y g
  rw [Finset.insert_eq_of_mem hy] at hx f
  exact ⟨_,inv_ne_zero k,f,x,hx,inv_mul_cancel₀ k⟩

#print axioms Int5.mul
#print axioms Int5.divisor
#print axioms top_aux
#print axioms normalize
end
end SigmaWillow

/-! Simultaneous coefficient normalization at five for a finite family of rational polynomials. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma has_mod (f : ∀ i,Int5 (P.coeff i)) : ∃ p,Mod P p := by
  choose b hb using f
  refine ⟨∑ i ∈ P.support, C (b i)*X^i,?_⟩
  intro i
  rw [finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq]
  split
  · exact hb i
  next h =>
    rw [notMem_support_iff.mp h]
    exact Red.zero

def coeffs (P : ℚ[X]) := P.support.image P.coeff

lemma normal {α : Type} (s : Finset α) (F : α → ℚ[X]) :
    ∃ t : ℚ,t≠0 ∧ (∀ j∈s,∃ p,Mod (C t*F j) p) ∧
      (t=1 ∨ Red t 0 ∧ ∃ j∈s,∀ p,Mod (C t*F j) p → p≠0) := by
  classical
  by_cases e : ∀ j∈s,∀ i,Int5 ((F j).coeff i)
  · refine ⟨1,one_ne_zero,?_,Or.inl rfl⟩
    intro j hj
    rw [map_one,one_mul]
    exact has_mod (e j hj)
  let S := insert 1 (s.biUnion fun j => coeffs (F j))
  have h : (1:ℚ)∈S := Finset.mem_insert_self _ _
  obtain ⟨t,nt,H,y,hy,ty⟩ := normalize S ⟨1,h,one_ne_zero⟩
  have J (j) (hj : j∈s) (i : ℕ) : Int5 (t*(F j).coeff i) := by
    by_cases n : (F j).coeff i=0
    · rw [n,mul_zero];exact ⟨_,Red.zero⟩
    exact H _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j,hj,Finset.mem_image.mpr ⟨i,mem_support_iff.mpr n,rfl⟩⟩))
  have T : Red t 0 := by
    obtain ⟨u,l⟩ := H 1 h
    rw [mul_one] at l
    by_cases z : u=0
    · rwa [z] at l
    exact (e (fun j hj i => (J j hj i).divisor l z)).elim
  refine ⟨t,nt,?_,Or.inr ⟨T,?_⟩⟩
  · intro j hj
    apply has_mod
    intro i
    rw [coeff_C_mul]
    exact J j hj i
  rcases Finset.mem_insert.mp hy with rfl|hy
  · rw [mul_one] at ty
    rw [ty] at T
    exact (zero_ne_one (T.eq Red.one)).elim
  obtain ⟨j,hj,r⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp r
  refine ⟨j,hj,?_⟩
  rintro _ hp rfl
  have f := hp i
  rw [coeff_zero,coeff_C_mul,ty] at f
  exact zero_ne_one (f.eq Red.one)

#print axioms has_mod
#print axioms normal
end
end SigmaWillow

/-! An order-four product cannot equal a cubic times a polynomial that is a unit at the origin. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma apart (h : g.coeff 0≠0) : IsCoprime X g := by
  have hd : X ∣ (1-C (g.coeff 0)⁻¹*g) := by
    rw [X_dvd_iff,coeff_sub,coeff_C_mul,inv_mul_cancel₀ h]
    simp
  obtain ⟨w,hw⟩ := hd
  exact ⟨w,C (g.coeff 0)⁻¹,by rw [mul_comm w,←hw,sub_add_cancel]⟩

lemma clash (h : g.coeff 0≠0) (ha : a.natDegree≤3) (e : p*X^4=a*g) :
    p=0 ∧ a=0 := by
  have hd : X^4 ∣ a*g := by rw [←e]; exact dvd_mul_left _ _
  have d : X^4 ∣ a := (apart h).pow_left.dvd_of_dvd_mul_right hd
  have f : a=0 := by
    by_contra n
    have k := natDegree_le_of_dvd d n
    rw [natDegree_X_pow] at k
    omega
  rw [f,zero_mul] at e
  exact ⟨(mul_eq_zero.mp e).resolve_right (pow_ne_zero _ X_ne_zero),f⟩

lemma no_pole (f : Mod P (X^4)) (h : Mod Q g) (m : g.coeff 0≠0)
    (dB : B.natDegree≤3) (v : Int5 x) (e : A*P=B*Q+C x) :
    Int5 (A.coeff 0) := by
  classical
  obtain ⟨t,_,H,s⟩ := normal {A,B} id
  obtain ⟨a,F⟩ : ∃ a,Mod (C t*A) a := H A (by simp)
  obtain ⟨b,G⟩ : ∃ b,Mod (C t*B) b := H B (by simp)
  rcases s with rfl|⟨r,j,hj,n⟩
  · rw [map_one,one_mul] at F
    exact ⟨_,F 0⟩
  obtain ⟨u,hx⟩ := v
  have u₀ := (G.mul h).add (Mod.const (r.mul hx))
  have l := F.mul f
  rw [mul_assoc,e,mul_add,←mul_assoc,←map_mul] at l
  have y := l.eq u₀
  rw [zero_mul,map_zero,add_zero] at y
  have k := clash m (G.degree.trans ((natDegree_C_mul_le t B).trans dB)) y
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact (n _ F k.1).elim
  exact (n _ G k.2).elim

#print axioms apart
#print axioms clash
#print axioms no_pole
end
end SigmaWillow

/-! The cofactor and base encode two state polynomials, with common normalization parameter. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

def Phi {T : Type} [CommRing T] (z : T) := z^2+z+1

def src {T : Type} [CommRing T] (A Q : T) := A*Q^2

def dst {T : Type} [CommRing T] (s A Q : T) := (A+s)*Phi Q-s

def Good (P : ℚ[X]) := ∃ u,u≠0 ∧ Red (P.coeff 0) u

lemma Good.nz (f : Good P) : P.coeff 0≠0 := by
  obtain ⟨u,h,g⟩ := f
  intro z
  rw [z] at g
  exact h (g.eq Red.zero)

lemma Good.unit (f : Good P) (h : Mod P p) : p.coeff 0≠0 := by
  obtain ⟨u,k,g⟩ := f
  exact (h 0).eq g ▸ k

lemma Mod.cyclo (h : Mod Q q) : Mod (Phi Q) (Phi q) :=
  ((h.pow 2).add h).add Mod.one

lemma Mod.source (f : Mod A a) (h : Mod Q q) : Mod (src A Q) (src a q) :=
  f.mul (h.pow 2)

lemma Mod.target (v : Red x u) (f : Mod A a) (h : Mod Q q) :
    Mod (dst (C x) A Q) (dst (C u) a q) :=
  ((f.add (.const v)).mul h.cyclo).sub (.const v)

lemma phi0 {T : Type} [CommRing T] (P : T[X]) : (Phi P).coeff 0 = Phi (P.coeff 0) := by
  simp [Phi, sq, mul_coeff_zero]

lemma src0 {T : Type} [CommRing T] (A Q : T[X]) :
    (src A Q).coeff 0 = src (A.coeff 0) (Q.coeff 0) := by
  simp only [src,sq,mul_coeff_zero]

lemma dst0 {T : Type} [CommRing T] (s : T) (A Q : T[X]) :
    (dst (C s) A Q).coeff 0 = dst s (A.coeff 0) (Q.coeff 0) := by
  simp [dst,mul_coeff_zero,phi0]

lemma scale_identity (e : dst 1 A P=src B Q) (t : ℚ) :
    dst (C t) (C t*A) P=src (C t*B) Q := by
  have h := congrArg (fun w => C t*w) e
  dsimp only [dst,src] at h ⊢
  linear_combination h

lemma transfer_mod (e : dst 1 A P=src B Q) (h : Mod P p) (k : Mod Q q)
    (v : Red x u) (f : Mod (C x*A) a) (l : Mod (C x*B) g) :
    dst (C u) a p=src g q := by
  have d := Mod.target v f h
  rw [scale_identity e] at d
  exact d.eq (l.source k)

#print axioms Good.nz
#print axioms Good.unit
#print axioms Mod.cyclo
#print axioms Mod.source
#print axioms Mod.target
#print axioms phi0
#print axioms src0
#print axioms dst0
#print axioms scale_identity
#print axioms transfer_mod
end
end SigmaWillow

/-! A pole of the quadratic coefficient produces a fourth-order zero after rescaling. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma invnorm (v : ¬Int5 x) : x≠0 ∧ Red x⁻¹ 0 := by
  exact ⟨fun h => v (h.symm ▸ (show Int5 0 from ⟨_,Red.zero⟩)),(SigmaMoss.split x).resolve_left v⟩

lemma no_clear (h : Red y v) (l : v≠0) (n : ¬Int5 x) : ¬Int5 (x^2*y) := by
  obtain ⟨k,f⟩ := invnorm n
  rintro ⟨w,t⟩
  have j := (f.pow 2).mul t
  rw [←mul_assoc,←mul_pow,inv_mul_cancel₀ k,one_pow,one_mul,zero_pow (by decide : 2≠0),zero_mul] at j
  exact l (h.eq j)

lemma scale_quad (g : Good Q) (e : Int5 (Q.coeff 1)) (dQ : Q.natDegree≤2)
    (b : ¬Int5 (Q.coeff 2)) : Mod (C (Q.coeff 2)⁻¹*Q) (X^2) := by
  obtain ⟨k,f⟩ := invnorm b
  intro i
  rw [coeff_C_mul,coeff_X_pow]
  obtain ⟨u,_,h⟩ := g
  obtain ⟨v,a⟩ := e
  by_cases l : i≤2
  · interval_cases i
    · simpa using f.mul h
    · simpa using f.mul a
    · simpa [inv_mul_cancel₀ k] using Red.one
  rw [coeff_eq_zero_of_natDegree_lt (show Q.natDegree< i by omega),mul_zero]
  split
  · omega
  exact Red.zero

lemma pole_phi (b : ¬Int5 x) (t : Mod (C x⁻¹*Q) (X^2)) :
    Mod (C (x⁻¹^2)*Phi Q) (X^4) := by
  have f := (invnorm b).2
  have l := ((t.pow 2).add ((Mod.const f).mul t)).add (Mod.const (f.pow 2))
  rw [show C (x⁻¹^2)*Phi Q=(C x⁻¹*Q)^2+C x⁻¹*(C x⁻¹*Q)+C (x⁻¹^2) by
    rw [map_pow];unfold Phi;ring]
  simpa [←pow_mul] using l

#print axioms invnorm
#print axioms no_clear
#print axioms scale_quad
#print axioms pole_phi
end
end SigmaWillow

/-! Every interior quadratic base reduces. A pole at the first row forces the next state to minus one. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma cancels (g : x≠0) (A B : ℚ[X]) :
    C (x^2)*A*(C (x⁻¹^2)*B)=A*B := by
  rw [mul_mul_mul_comm,←map_mul,←mul_pow,mul_inv_cancel₀ g,one_pow,map_one,one_mul]

lemma incoming (e : dst 1 A P=src B Q) (r : Mod P p) (g : Good Q)
    (f : Int5 (Q.coeff 1)) (dQ : Q.natDegree≤2) (da : A.natDegree≤3) (hb : Good B) :
    Int5 (Q.coeff 2) := by
  by_contra z
  have s := (scale_quad g f dQ z).pow 2
  rw [mul_pow,←map_pow,←pow_mul] at s
  have h : (Phi p).coeff 0≠0 := by rw [phi0];exact SigmaMoss.Dunit _
  have a : (A+1).natDegree≤3 := by
    rw [show (1:ℚ[X])=C 1 by simp,natDegree_add_C]
    exact da
  have y := no_pole (A:=C (Q.coeff 2^2)*B) (x:= -1) (B:=A+1)
    s r.cyclo h a ⟨_,Red.one.neg⟩ (by
      rw [cancels (invnorm z).1,map_neg,map_one,←sub_eq_add_neg]
      exact e.symm)
  rw [coeff_C_mul] at y
  obtain ⟨v,n,l⟩ := hb
  exact no_clear l n z y

lemma outgoing (e : dst 1 A P=src B Q) (r : Mod Q q) (h : Good Q)
    (g : Good P) (f : Int5 (P.coeff 1)) (dP : P.natDegree≤2) (db : B.natDegree≤3)
    (z : ¬Int5 (P.coeff 2)) (ha : Red (A.coeff 0) u) : u= -1 := by
  have s := pole_phi z (scale_quad g f dP z)
  have t : (q^2).coeff 0≠0 := by
    rw [sq,mul_coeff_zero]
    exact mul_ne_zero (h.unit r) (h.unit r)
  have y := no_pole (A:=C (P.coeff 2^2)*(A+1)) (x:=1) (B:=B)
    s (r.pow 2) t db ⟨_,Red.one⟩ (by
      rw [cancels (invnorm z).1,map_one]
      exact sub_eq_iff_eq_add.mp e)
  simp only [coeff_C_mul,coeff_add,coeff_one_zero] at y
  by_contra k
  exact no_clear (ha.add Red.one) (fun m => k (eq_neg_of_add_eq_zero_left m)) z y

#print axioms cancels
#print axioms incoming
#print axioms outgoing
end
end SigmaWillow

/-! The reciprocal cyclotomic factor and its logarithmic derivative reduce at every rational point. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma phi_ne (x : ℚ) : Phi x≠0 := SigmaTern.nz x

lemma integral_ratio (x : ℚ) : Int5 (Phi x)⁻¹ ∧ Int5 ((2*x+1)/Phi x) := by
  rcases SigmaMoss.split x with ⟨u,f⟩|f
  · have h : Red (Phi x) (Phi u) := ((f.pow 2).add f).add Red.one
    exact ⟨⟨_,h.inv (SigmaMoss.Dunit _)⟩,⟨_,((Red.two.mul f).add Red.one).div h (SigmaMoss.Dunit _)⟩⟩
  by_cases l : x=0
  · subst x
    simp only [Phi,zero_pow (by decide : 2≠0),add_zero,zero_add,inv_one,mul_zero,div_one]
    exact ⟨⟨_,Red.one⟩,⟨_,Red.one⟩⟩
  have t : Red (Phi x⁻¹) 1 := by
    simpa [Phi] using ((f.pow 2).add f).add Red.one
  have e : Phi x⁻¹=Phi x*x⁻¹^2 := by unfold Phi;field_simp;ring
  have h := (f.pow 2).div t one_ne_zero
  have k := (((Red.two.add f).mul f).div t one_ne_zero)
  rw [e] at h k
  rw [show x⁻¹^2/(Phi x*x⁻¹^2)=(Phi x)⁻¹ by field_simp [phi_ne x]] at h
  rw [show (2+x⁻¹)*x⁻¹/(Phi x*x⁻¹^2)=(2*x+1)/Phi x by field_simp [phi_ne x]] at k
  exact ⟨⟨_,h⟩,⟨_,k⟩⟩

lemma Int5.sub (f : Int5 x) (h : Int5 y) : Int5 (x-y) := by
  obtain ⟨_,l⟩ := f
  obtain ⟨_,k⟩ := h
  exact ⟨_,l.sub k⟩

lemma drop (f : Red x 0) (h : Int5 y) : Red (x*y) 0 := by
  obtain ⟨_,k⟩ := h
  simpa only [zero_mul] using f.mul k

#print axioms phi_ne
#print axioms integral_ratio
#print axioms Int5.sub
#print axioms drop
end
end SigmaWillow

/-! Both value and derivative of the cofactor at the next root have denominators prime to five. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma at_root (e : dst (C x) A P=src B Q) (n : Q.eval w=0) :
    A.eval w+x=x*(Phi (P.eval w))⁻¹ ∧
    (derivative A).eval w= -(A.eval w+x)*((2*P.eval w+1)/Phi (P.eval w))*(derivative P).eval w := by
  have h := congrArg (fun L : ℚ[X] => L.eval w) e
  have d := congrArg (fun L : ℚ[X] => (derivative L).eval w) e
  simp only [dst,src,Phi,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_one,n] at h
  simp only [dst,src,Phi,derivative_sub,derivative_mul,derivative_add,derivative_one,
    derivative_C,derivative_pow,eval_zero,eval_add,eval_sub,eval_mul,eval_one,eval_pow,eval_C,n,
    Nat.cast_ofNat,show 2-1=1 by decide,pow_one] at d
  constructor
  · field_simp [phi_ne (P.eval w)]
    unfold Phi
    linear_combination h
  field_simp [phi_ne (P.eval w)]
  unfold Phi
  linear_combination d

lemma root_int (e : dst (C x) A P=src B Q) (n : Q.eval w=0) (v : Red x u)
    (r : Int5 ((derivative P).eval w)) :
    Int5 (A.eval w) ∧ Int5 ((derivative A).eval w) := by
  obtain ⟨h,k⟩ := at_root e n
  obtain ⟨s,m⟩ := integral_ratio (P.eval w)
  have y : Int5 (A.eval w+x) := h.symm ▸ Int5.mul (x:=x) ⟨_,v⟩ s
  obtain ⟨b,l⟩ := y
  constructor
  · simpa using Int5.sub (x:=A.eval w+x) (y:=x) ⟨_,l⟩ ⟨_,v⟩
  rw [k]
  exact ((Int5.mul ⟨_,l.neg⟩ m).mul r)

#print axioms at_root
#print axioms root_int
end
end SigmaWillow

/-! Solve for the two highest coefficients from a contact at a nonzero point. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma line_eq {T : Type} [CommRing T] (F : T[X]) (d : F.natDegree≤1) :
    F=C (F.coeff 0)+C (F.coeff 1)*X := by
  simpa [Finset.sum_range_succ] using F.as_sum_range_C_mul_X_pow' (n:=2) (by omega)

lemma line_deriv (d : P.natDegree≤1) : derivative P=C (P.coeff 1) := by
  conv_lhs => rw [line_eq P d]
  simp

lemma cubic_eq {T : Type} [CommRing T] (F : T[X]) (d : F.natDegree≤3) :
    F=C (F.coeff 0)+C (F.coeff 1)*X+C (F.coeff 2)*X^2+C (F.coeff 3)*X^3 := by
  simpa [Finset.sum_range_succ] using F.as_sum_range_C_mul_X_pow' (n:=4) (by omega)

lemma cubic_solve (d : P.natDegree≤3) (h : w≠0) :
    P.coeff 2=w⁻¹*(3*w⁻¹*(P.eval w-P.coeff 0)-2*P.coeff 1-(derivative P).eval w) ∧
    P.coeff 3=w⁻¹^2*((derivative P).eval w+P.coeff 1-2*w⁻¹*(P.eval w-P.coeff 0)) := by
  have f := congrArg (fun L : ℚ[X] => L.eval w) (cubic_eq P d)
  have g := congrArg (fun L : ℚ[X] => (derivative L).eval w) (cubic_eq P d)
  simp [derivative_mul,derivative_pow] at f g
  rw [f,g]
  constructor <;> field_simp <;> ring

#print axioms line_eq
#print axioms line_deriv
#print axioms cubic_eq
#print axioms cubic_solve
end
end SigmaWillow

/-! If the next linear base reduces to a constant, the incoming cofactor reduces to at most a line. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}

lemma cubic_shrink (d : A.natDegree≤3) (h : w≠0) (k : Red w⁻¹ 0) (f : Mod A a)
    (t : Int5 (A.eval w)) (r : Int5 ((derivative A).eval w)) :
    a.natDegree≤1 := by
  obtain ⟨l,l'⟩ := cubic_solve d h
  obtain ⟨v,s⟩ := t
  obtain ⟨u,j⟩ := r
  have m := s.sub (f 0)
  have v₃ : Red 3 3 := by simpa using Red.ofInt 3
  have g : a.coeff 2=0 := by
    apply (f 2).eq
    rw [l]
    exact drop k ⟨_,((((v₃.mul k).mul m).sub (Red.two.mul (f 1))).sub j)⟩
  have e : a.coeff 3=0 := by
    apply (f 3).eq
    rw [l']
    have l₀ : Red (w⁻¹^2) 0 := by simpa using k.pow 2
    exact drop l₀ ⟨_,(j.add (f 1)).sub ((Red.two.mul k).mul m)⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases c : 3< i
  · exact coeff_eq_zero_of_natDegree_lt ((f.degree.trans d).trans_lt c)
  rcases (show i=2 ∨ i=3 by omega) with rfl|rfl
  · exact g
  exact e

lemma root_linear (d : Q.natDegree=1) (h : Good Q) (l : Red (Q.coeff 1) 0) :
    ∃ w : ℚ,Q.eval w=0 ∧ w≠0 ∧ Red w⁻¹ 0 := by
  have n : Q.coeff 1≠0 := by
    rw [←d,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (by rintro rfl;simp at d)
  have u := h.nz
  obtain ⟨v,e,f⟩ := h
  refine ⟨-Q.coeff 0/Q.coeff 1,?_,div_ne_zero (neg_ne_zero.mpr u) n,?_⟩
  · conv_lhs => arg 2; rw [line_eq Q d.le]
    rw [eval_add,eval_C,eval_mul,eval_C,eval_X]
    field_simp
    ring
  rw [inv_div]
  simpa only [zero_div] using l.div f.neg (neg_ne_zero.mpr e)

lemma shrink (e : dst (C x) A P=src B Q) (dA : A.natDegree≤3) (dP : P.natDegree≤1)
    (dQ : Q.natDegree=1) (h : Good Q) (l : Red (Q.coeff 1) 0)
    (v : Red x u) (f : Mod A a) (t : Mod P p) : a.natDegree≤1 := by
  obtain ⟨w,r,n,k⟩ := root_linear dQ h l
  have m : Int5 ((derivative P).eval w) := by
    rw [line_deriv dP,eval_C]
    exact ⟨_,t 1⟩
  obtain ⟨j,g⟩ := root_int e r v m
  exact cubic_shrink dA n k f j g

#print axioms cubic_shrink
#print axioms root_linear
#print axioms shrink
end
end SigmaWillow

/-! Rational polynomial paths with total degree at most five and nonzero sampled factors modulo five. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

structure Row (P A : ℚ[X]) : Prop where
  base : Good P
  factor : Good A
  shape : (P.natDegree=1 ∧ A.natDegree≤3) ∨ (P.natDegree=2 ∧ A.natDegree≤1)

lemma Row.dP (v : Row P A) : P.natDegree≤2 := by rcases v.shape with h|h <;> omega
lemma Row.dA (v : Row P A) : A.natDegree≤3 := by rcases v.shape with h|h <;> omega
lemma Row.cubic (v : Row P A) (h : 2≤ A.natDegree) : P.natDegree=1 := by
  rcases v.shape with k|k <;> omega

structure Trail (k : ℕ) (F H : ℕ → ℚ[X]) (U : ℕ → K) : Prop where
  row : ∀ i≤ k,Row (F i) (H i)
  read : ∀ i≤ k,Red ((src (H i) (F i)).coeff 0) (U i)
  step : ∀ i< k,dst 1 (H i) (F i)=src (H (i+1)) (F (i+1))
  line : ∀ i< k,(F i).natDegree=1 ∨ (F (i+1)).natDegree=1

def skip {T : Type} (F : ℕ → T) (j : ℕ) := fun i => F (j+i)

lemma Trail.skipBy (w : Trail k F H U) (l : i+j≤ k) :
    Trail j (skip F i) (skip H i) (skip U i) where
  row m n := w.row _ (show i+m≤ k by omega)
  read m n := w.read _ (show i+m≤ k by omega)
  step m n := w.step _ (show i+m< k by omega)
  line m n := w.line _ (show i+m< k by omega)

def zoom (t : ℚ) (P : ℚ[X]) := P.comp (C t*X)

lemma zoom_deg (v : x≠0) (P : ℚ[X]) : (zoom x P).natDegree=P.natDegree := by
  rw [zoom,natDegree_comp,natDegree_C_mul v,natDegree_X,mul_one]

lemma zoom_sample (x : ℚ) (P : ℚ[X]) : (zoom x P).coeff 0=P.coeff 0 := by
  simp [zoom,coeff_zero_eq_eval_zero,eval_comp]

lemma zoom_slope (d : P.natDegree≤2) (x : ℚ) : (zoom x P).coeff 1=x*P.coeff 1 := by
  have e : P=C (P.coeff 0)+C (P.coeff 1)*X+C (P.coeff 2)*X^2 := by
    simpa [Finset.sum_range_succ] using P.as_sum_range_C_mul_X_pow' (n:=3) (by omega)
  unfold zoom
  conv_lhs => arg 1; arg 1; rw [e]
  rw [add_comp,add_comp,mul_comp,mul_comp,C_comp,C_comp,C_comp,X_comp,pow_comp,X_comp,mul_pow]
  rw [←map_pow]
  simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X_pow,coeff_X]
  simp [mul_comm]

#print axioms Row.dP
#print axioms Row.dA
#print axioms Row.cubic
#print axioms Trail.skipBy
#print axioms zoom_deg
#print axioms zoom_sample
#print axioms zoom_slope
end
end SigmaWillow

/-! State codes record the five values and derivative at the origin. The finite ranks are checked on each chart. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

/-- Two four-bit ranks for each of the 15625 state codes in increasing order from the low end.
The upper nibble is used when the previous base was constant. -/
def ranks : ℕ := 0x6601000000000000000000000003000000000000000000000000330011000000000000000000000000000000000100000000001100000000000177000000000000000000000000000000000000000011000000002211000000000011000001000022000000001166000000000000000000000000000300000000000000004400000000000000110000000000000000000000000000110000000023000000001100010000000000000000000000000000001100000000000000000000000000000000000000000100110000000001001100000000003300110000112211000000000022002200000000010000000000000000000000000000000000002200000000000000000000000003000000000000000011330000000000000000110000000000000000000000000000110000011100000000000000000000010000000000000000000000110000003300000000111100000000001100000001001100000000003300000000000000000000000000000066000077010000003300000500000000000000000000000000000000000000110000000000000000000000000000000007000000000000001122002200000000000000000000000000000000000000000600110000000000220000000500112200000000002200000022001100000000001100011100000000221100110000440000110000001100440000000000000022000022000011000300000000442200000000002300001100002200000000000000110022110000000000220000110011000000000011000011000000000000331111110000000000113300002200110000000000333322110100000000000100000000000000000000000000000000000011000000000000000000000000010000000000000000001100000000000000000000000000000000000000000000000000000111000000000006000000000000000000000000000000003300000000220000000000110000000000221100000000114400000000000000000000000000000000000006000000002200001111000001000000000000000000000000000000000000001100000000000000000000000000223300010000000000330000000000000000000000000000000000000000000000000001001100220000000000220001000000440000000000220000440000110000000000000100000000000000000000000000110000000000000000000000000000000000000000000001000000002200030000000000000000000000000000000000000000220000000000000000000000000000000100000000000000000000001100000033000000000011110000000000110000000000330001000000000000000000000000000000000000000000110600000000000000000000000100000000000000000000000000001100000000000000000000000000000000010000000000110000000000010000000000000000000000000000000011000000000022000000000022000001000022000022330011110000110000000000110000110000110000030000000033000011110000000011000022000000000000001100001100000023000000112200000000000003770000220000001100003322000011220000000011000011000000000000002200003300013311000000005500001111000000110011110000220011000000000022110000000000000005000000000000000000000000001100000000000000000000000000000000000000000000010000000011000200000000000000000000000000000000000000001100000000000000000000000000000003000000000000110000000011001100000011000000000011000000110011000100002211000000000000000000000000000000000000000000002200000000000000010033000000000000000000000000110000000000000000000000000000000000000000000100000000001100000000000100000000000000000000000000000011110000000000001100000000001111030000000022000000000011001100000000000000000000000000000100000000000000001100000000000000000000000000000000000000000000220000000000000000002200010000000000000000000000000000002200000000000000000000000000000002000000000000111100002201000000001100000000001100000000002233000000000100000000000000000000000000000000000000000000002200000000000000000000000001000000000000000000110000000000000000000000000000000000000000000011000000010000000000000500000000000000000000000000000000110000000000112200000000001100000000002201000011001100220000000000000011000011000000000500001111003300000000004400001100000000000000110000113300110000110011220000000000000011010033000011000000000011003300000000001100001100002200000000000000110000880300110000330000220000770100000011111111000000004422001100000000000000000000010000000000000000000000000011000000000000000000000000000000000000000000003300000000000000000000000100000000000000000000330011000000000000000000000000000000000066010000000000004400000000770000000000111100000000002200000000221100000008000000000000000000000000000000000000220000000000000000000000000000000000070000000000110000003300000000001100000000000000000000000000001102110000000000000000000003000000000000000000000000000000002200110000000000112200000000110000000000231100330000000000000000000000000000000000000006000000110000000000000000000000000000000000000000000000000000003300000000000000000000000100000000000000110000110000000000000000000000000000000000000000000011000001000000000033220000000000110000000000440000000000660000000000000000000100000000000000000000000000110000000000000000000000000000000000010000000022000000000000080000000000000000000000000000000000000000110000000000000000000000000000000100000000000011000000000011000000000011000000000011220000000000240000110011000000000000001100001100003300000000000000770100000000330001880000110000000000000033000022000000000022000033000000000000002200002200010000000000336600000000002200220000110000000000000022000055000011000033000033000000000033001100001122001100000011000022000022000000000000002200002200070000004400110100002200114400000000000000110000110000220000000000000000220000111100110001000000000011000022001100110000000000000033000011000000000000001100223300010022000000000211001100004411002200000011220000331122000000000000002201002200000000111100220000112200004400000000000000220000440000220100000000220022000000220300110000000000000022000011000000000000003300110011000022000000060000001100001100002200220000000000003311001100002211000000000011110011110122000000002200001100000000000000110000110000660000001100000000330000330000110000000000000044000011220000110000000000000011000011000000000000002322001100000055000000000000001100001100001100110000000000330000003300001100001100000000331111110000000022000011002200000000000000220005110000220000000055000033000000110000220000000000000011000022000000000000441100000011000088000000110000111100003300001122000000000000001100001100001100000000000001770000110000116600000001001100220000221100000000006611000022001100003400111100330000220000110000440022000033000011110000000000000033000022000001000000003300002200110011001100001100001100001100111100110000110111110000111100003300000711000022110022110000003300003311000000331100224400113300000011012211110011224433000000000000000000000000000000000000017700000000002200000000010000000000000000000000000000000000220000000000000000000000000002000000000000000011001100000000000000000000000000000000000000000000000000770000002200000100002200000000002211000000000022000000000000000000000003000000000000000000000011000000000000000000000000000000000000000600000000000000110000000500000000000000000000000000000000000011000000000000000000000000000000000001000000000000000000112200000000114400000000001111000000003300000211001100000000000000000000000000000000000000000011000001000000000000010000000000000000000000000000000000220000000000000000000000000000000000000300000011000001000000000000000000000000000000000000001100000000000000220000000000111100010000001100000000004411000000000000000000000001000000000000000000000022000000000000000000000000000000000000000000001100000000000000000000000000010000000000000000000000110011000000000000000000000000000000006601000000002200000000220007000000110000000000110000000000112200000011660100000000330011000011000000000000001100001166000000001100001100000000000001110000330000114400000000110000000000000011000011000011000000000100002211000000001100003300003300110000000000440000221100000000440011220000000000220011000022330001220000331100000000000000000011000000001100000000000100110000000000000000000100000000000000000000000022000000000000000000000000000000000000000000000001000000110000080000000000000000000000001100000000000011000000220000000000440000000000220300001100110000000000330000000000000000000000010000000000000000000000330000000000000000000000000000000000000000000022000100000000000001003300000000000000000000000000000000110000000000000000000000000000000000030000000011220000000022010000000022110000000000220000001100110000000003000000000000000000000000000000000011000011220000000000000000000000223300010000000000000044000000000000000000000000000000000000000000001103000000000000000000000007000000000000000000000000000011000022000000000044000000000022000600000011221100000000000000000000000011000000000000000001001100000000060000000000000000000000000000000000000000000022000000000000000000000000000100000000000000002200000000000000000000000011000000001100000000000000000023001111002222010000000011000000000011000000001111000044000000000000002300001100001100000000002200220022000011110000110000330000000000010011000044000011000022000011000000000000001100111100000000001100112200000000000000330002110000000000000022110033000000001122000022002200000000003322002200001111012200000000010000000000000000000011000000000033000000000000000000000000000003000000000000000000000000330000000000000000000000000000000000000000000022010000000000000000000000000000000000000000000000000000330000002200000000003311000000000055000000000033000000000000000000000000000000000000000000011111000000000100000000000000000000000000000000000000000000110000000000000000000000220001000000000000000011000000000000000000000000000000000000000000002200000000001100000000003300000000001100000000001111000011000000000000030000000000000000000000000000000011000000000000000000000000000000000000000100001100000000000000000100000000000000000000000000000000000011000000000000000000000000010000000000000000001100000000000000111100000000001100000000001100000000003311000000000000000000110000000011000000000000010011000000000000000000010000000000000000000000001100000000000000000000000000000000000002000000000000000022000006000000000000000000000011000000000000004400000000110000000000440000000000231100110000111100000000002200003300000000000001110000110000000000000033110000000000000022000022000000000000001100003300010000001100002200000000000000220000111100330000000000110000000000000033000011000011000001000000006600660000001100112200002200110000000000330000220000110000000000000500000000000000000000000000000000220000000000000000000000000000000000000001000022000000010000000000000000000000000000000000000000000000110000000000000000000000000800000000000000000011000000220000000000110000000000110000000000116600000001000000000000000000000000000000000000000000000500110000000000000000000100000000000000000000000022000000000000000000000000000000000000050000002200000000000000010000000000000000000000000000000000000011000000000022220000000000880000000000110000001100220000000000000000000000000000070000000000002200000000000000000000000000000000000000000000000001000022000000000000000001000000000000000000000000001100000000000000000000000000000000000000000000010000000011000511000000000011001100001111110000000000221100006600007701000000000000000000000000000000002200000000000000000000000000000100000000000000000022330011000000000000000000000000000000000000000000002201000000000000010000000000000000000000000000220000000022000000000022000000000033000000000177000000006611000000330000110000000011220022060011000022001100000011060000000000001100001100001100000000110000110000000000220000110000110000000100000011000011001100000011000022000000000000001100001100000000240000115500003300000000441111220000000011000011000022001100000011000044000000000000002300002200001111000000000000001100001100002200000000000000110000550000112200000000000000440011220000000000000011000033000000110000000000000033000022000066000000001100003300000034001111000000000011001100001111000000000033110111000000000000002200001100001100110000000011330000001100002200000000000003770000110000001100000011000000110000110000000000000011000011000022000077010000000011000188000033000000000022002200003300000011003300000000003300001100001133000007110022440011002211001100002200002200000000000000110000220011001100000300000000110000220000000000000022001111000000110000000000000011010033000022000000000000001111000011000011000000000000002200001100000000003300112200001100002200000100001100110000221100330000001100004400001100030000000000110000110000000000000033000000330000110000001100003322000033000122001100000005000011000011330011000000000000001100111100000033000000000000003300002200010000000000220000112200004400220000000000331100110000221100000001221111001100000011000044220022110000000000003311332211010000111100002300000011000011220033110000000000002211110033000011000011000011003300008803001100442200110000007701002200000000000000330000550000110000001100330000110000220011110111110033000033111122443300000000000000000000000000000100000000000000000011000000000000000000000000000000000000000000011100000000000000000000030000000000000000000000000022110011000000000000000000000000000000660000770100004400006601000000004400000000002200000000003300110000001100000000010000000000000000000000000000000000000011000000000000000000000001000000000000000000001100000000000000000000000000000000000000000000110000030000000000000600000000000000000000000000000000003300000000110022000011111100000000001106000000111100000000000000000000000000000000000100000000220000000000000500000000000000000000000000000000000000001100000000000000000000000000000001000000000000110000000000000000000000000000000000000000000000000500001100110000000000220000000000110000000000221100330000000000000000080000000000000000000000000000110000000000000000000000000000000000000000000100000000001101000000000000000000000000000000000000000000110000000000000000000000000000060000000000000033000000000000000011220000000000110000000000110000000000770100002200002200000000000000220000220000000000340011220000000000000022010011000000000000002211003300000000002200002200000000000000110005110000220000110000220007000011110022000011000022000000000044002200000044001100001122006600000011550000330000330000110000000000000000001100000000000005000000004400000000000003000000000000000000000000000000000000000022000000000000000000000300000000000000000000002200000000000000000000001100000000110000000000110003000000330011000000000023330000000000110000000000442200000000000000000100000000000000000000000000001100000000000000000000000000000000000000000001220000000000010000000000000000000000000000000000000000001100000000000000000000000000000100000000000000110000000011000000000011000000000022000000000011230000001100000000000000000000000000000000000000000000004400000000000001003300000000000000000000000000110000000000000000000000000000000000000000010000000000001100000000010000000000000000000000000000000000113300000000001111000000000022000000000011000011000011000000000000000000000000000000000000000000000000003300000000000000000000000000000000000000000001880000000000000000000007000000000000000000000011000000000000000000000000001100000000000100000000000000330000003300000000003300000000003322000000000022000000010000220000440000000000000033000011000011000000001144000000000000002200003300002200000000000000330000000000110000440000110000000000000011000022000001000011000022010000000000004400002200000000000000332200000000002200220000112200000000004411000022001100000000000000000011000000001100000000000000000023000000000000010000000000000000000000000000001100000000000000000000000000000000000000000700220000000001000000000000000000000000001100000000000000001100001100000000001100000000011100001122002222110000000000000000000000000003000000000000000000220000000000000000000000000000000000000000000000000000037700000000000000223300010000000000000000000000220000000000000000000000000000000000000001000000110000332200000001113300000000002200000000001100000000112200000200000000000000000000000000000000000011220000000000000000000000000000220001000000000000000000001100000000000000000000000000000000000000000100330000000000000000000100000000000000000000000011000000000000110000000000110000000000221100000001001100330000000000000000000011000000000000000800000000220000000000000100000000000000000000000000000033000000000000000000000000000000010000000000000000000000220000000000000000000011000000001100000000000022000100330011000002110000000000110000000000110000000000330000000022000022030011000000000000001100001100110000001111001100000000000000110000880000000011000011110001000000000022000011000000110000111100001100110000001100001100000000000000230000330000110011000000220011000000000033220011000011220000001101111100000001770000000000000000000000000000000000002200000000000000000000000000000000010000000000110011000000000000000000000000000000000000000000000000001100000000000000000001000000000000000000000000110000000000000011110000000000110000000600110000000000331100000000000000000000000000000000000001000000001100060000000000000000000000000000000000000000110000000000000000000000000000000100000000000000000000002200000000000000000000000000000000000000000000330001000033000000010011000000000011110000000033110000000000000000000000000100000000000000000000000000001100000000000000000000000000000000050000000000110000000000030000000000000000000000000000000022000000000000000000000000000002000000000000000000000000110011000000001111000000000011110000000011000088030011000000000000000000000000000000000000000066000000000000000000000003000000000000000000000000002200220000000000000000000000000000000000000000010011000000660100000000000000000000000000000000000000000000220000004400000000002211000001000011000000000055000011000000000011001100005500000000000000110011110000000000330000220000000000000011000011000033000007110011000000060000001100001100001100000000000022110000000000110000110000110011000000000177002211000000002233000122002200000000003300001100001133000033110000000022010011000033000000000000002200111100000011000000000000003300111100000000000500110000113300001100000111000011220000110000220000000000220011000000220000110000000000010011000022000000000000003300001166000022002200000000003322001100003322110100000022000022000000000000003300002200000000550000110000001100002200010000000000110000220000110000001100000000220000440000110000000001000022000011110000110000000000000022000011000000002233001122001100001144000000004400001100003300011100001100000000221111001100000000001100002201000000000000110000330000001100000000000000110000110000220000000022000077010000110000110300000000000011000011000000000000111100110011000022000000000000002200002201001111000000010000221100001100113300000000001100110000442200110000007700001100000000000000330000110000110000330000000000110000112200220000000000000011000033000000110000000000000011000011000000000000001100003300110022000000000000002300004400002200000000000011220000221100001100330000000000660000240000111100000011002200000000000000330000330000660000000100000033110002110011110011000011000011000011002200002244001100004411002211000000000000331100221100003300000011220000001100001111001111000000000000661101221111002200003311111101220000220000110000220011112244330000000000000000000001000000000000000000000000220000000000000000000000000000000000000800000022000000000000000100000000000000000000000000000000000000220000000000000000000000010000000000000000000022000000000000110000000000112200000000001100000000003400110000000000000000000000000000000000000000010000220000000000110000010000000000000000000000000044000000000000000000000000000000000000000000000000000000330005000000000000000000000000000000000000000011000000440000000000110000000000440000000000331100000000000000000000000000000002000000000000000000000000220000000011000000000000000000000000000011000022030000000000110300000000000000000000000000001100000000000000000000000000000000000000000008000000000011000000000023220000000011220000000000220000001100110000000177000000000000000000000000000000001100000000000000000000000000000000000001000000000000110011000000000000000000000000000000000000000000005500000000000000000000000100000000000000000000000000000011000022000000000011000000000011660000000000111100000000000022000022000011001100000000007700002200000001001100002200000000000000110000110000000000000033330000000000000033000022010000000000003300003300000000002200002200000000000000110000110000660000000111110000000055000011000033000011000033000000003311000000000000000000000000050000000000000022000000000000000000000000000000000000000000000000000000220100000000000001000000000000000000000000000011000000000000000000000000000000000000000000010000000000220111000000000011000000000011000000000011110033000000000003000000000000000000000000000000001144000000000000000000000000000100330000000000000000000000220000000000000000000000000000000000000000000033000000000000000000000001000000000000000000002200000000000000002222000000000011000000000188000000000033000000000000000000000000000000000000000001000011110000010000000000000000000000000000000000001100000000000000000000000000000022000100000000000000000011000000000000000000000000000000000000000000008800000000001100000000037700000000001133000000000011000011000000000006000000000000000000000000000000000033000000000000000000000000000000000000030000002200000000000000010000000000000000000000000000000000000011000000000000000000000005000000000000000000001100001100110000001100000000001100000022002200330000071111000000000000001100001100000000000000110002110011000000330000220001000000000011000011220011001100001111000000000000001100001100002200000000110000110000000500110000220000220000000000000011000011002200000011330011000000112200007701003300000000224400110000000000000000000000000000000100000000000000220000000300000000000000000000000000000000000022000000000000000000000000000000000001000000000000000000110000000000000000000000000000000000000000000511000000221100111100000300001100000000001100002200001100000000000000010000000000000000000000000000000000110000000000000000000000000000000000000700000044000003000000000000000000000000000000000000001100000000000000000000000000000000010000000000000000000011000000220000000000110000000000111100000000002200000100000000000000000000000000000000000000001100010000000000000000223300010000000000000000000000000022000000000000000000000000000000000001000000001100000000000007000000000000000000000000000000001100001111220000000000220000000100330000000000220000001100110000000000000000000000000003000000000000001100000000000000000000000000000000000000000000000600000011000000000000000100000000000000000000000000001100000000000000000000000000000000000000000001110000000000000011000000000022220000000000110000000000221100001100000100000000220000110000110000000000004411001100001122000044000011030000000000001100221100000000001100001100000000000000110000110000000000003311220000000001000022000011000000000000001100221100000022001100001111000000000011110000330011330000001100000000000000000000000000000000000000000022000700000000000006000000000000000000000000000000111100220000000000000000000000000000000000060000000011000066000077010000000000000000000000000000002200000000000044000000000033000005000011330000000000440022000000000000000000000000000000010000000000000011000000000000110000000000000000000000000000112201000000000000001100000001000000000000000000000000000044000000000000000000000000000000000100000000002200000011000300000011000000000011330000000033000000000033010000000000000000000000000000000000000000000011000000000000000000000000000100000000000011001100000000000000110000000000000000000000000000110000000023000000000000010000000000000000000000000000003300000000001100110000332211000000000022000100110011000000000000000000000000000000000066010000000000000011000000010000000000000000000000000000000000001100000000000000000000000002000000000000000000110011000000000000000000000000000000000000000000000000017700001100000000003300010000001100000000002222110000000000220000110000000000110011000022000000220000001111000000000000002200002200000000000000230000111100000100110000110000000000000022000044000011110000000022000000002233001100002201002200000000000000661100000000332200110000111100000000001122000122111100660100000000000011000011000000000000001100004400110044000000220000111100002200002200000000000011220000002200001100000000000000110000110000006600000011000000330000110600000000000022000011000055000033001100000011001111000011003300000000007701003300001100330011000011000000000000001100003300002200000000000000002300001100001100000000000000330000220022003300000000000000220000220000000000000033001122000000110000000000000011000011000022000000000000004411000044220023000000111100001100002200000000002200110011000000000000011100001100003300110000002200110000001100003300000000000000110002110000000000000033000001110000220000000000000022000011000022001100000011220022000011000011000000010000001100112200000022110000000000112200001100330000000000331101111100000000001100003300001100000000000000440000223300011100000000000100110011110000000000000022220022000000110000000000000011000011110011000001000000003300060011000011000000000000001100001100000000110000110000003311331100000000880300110000550000330000331100001166001144000000010000221100221100002200003311002200220000440000110000110011110033000011110122000000000033000033000133000000000000006600002200001122001100001100001100001100110000240000110000220011332211010000000022110044220011110000001111224433000000000000000000000000000000000000000000002200000000000000000000000000000008000000000000000044220011000000000000000000000000000000000000000000001100010000000000000200000000000000000000000000110000000000220000000000110000000000110000000003111100001100000000000000000000000000000000000200000000001100000000000100000000000000000000000000000000220000000000000000000000000000010000000000000000000000002200000000000000000000000000000000000000000000110100000000000011110000000100110000000000550000000000221100000000000000080000000000000000000000000000001100000000000000000000000000000000000000000100110000000001000000000000000000000000000000000000000000001100000000000000000000000000010000000000000000110000000011000000000011001100001111550000000022220000000000000000000000000000000000000000000000000000031100000000000300000000000000000000000000000000330000000000000000000000000000000000000003000022000000006600007701000000000000000000000000000000000000220011000000000011000000000111000000000033000022000011002200000000442200110000110001110000000011000011000000000011000011000011000000000000003300002200440000001100001100000100000000110000110000000011000011110000000000000011000022000000020000001100001100110000017700003300001111000000110022220000330044000000000000000000000100000000000000000000000000000011000000000000000000000000000000030000000000001100000000080000000000000000000000000000000000110000000000000000000000000000000000000100000000000000003300004422001122000000000011000000000033000000220044000000000000000000000000000000000000000000110000000100000000000000000000000000000000000000000000001100000000000000000000000000000000000000030000110000000300000000000000000000000000000000000000110000111100001100000000001100000006001111000000000033110000000000000000000000000100000000000000000000110000000000000000000000000000000000000000000000000006001100000000000022330001000000000000000000000000110000000000000000000000000000000000000800000022000000001100000100001100000000001100000000001100000000221100020000000000000000000000000000000000000000550000000000000000000000000000000300000000000011000000000000000000000000000000000000000000000000010000110000000000000000010000000000000000000000000044000000000000110000000000111100000000001100000100004400110000110000220000000000000022000011010000000000221111000000010000001100001100000011000011110033110000000000110000110000000001000011000011000011000000110011000000000000001100002200003300000000000088770000330000110100330000110000220000000011113311000000000000000000000000000001000000000000000000001100000000000000000000000000000000000000000000110000010000000000000100000000000000000000000000000000001100000000000000000000000000000000000003000000110000000000110001000000220000000000112200000000001100001100000800000000000000000000000000000000000000001100000000000000000000000022330001000000000000110000000000000000000000000000000000000000000000000100001100000000000000000300000000000000000000000000110000110000000000110000000000110000010000110011000000110000000000000000000000000000000000000100110000111101000000000000000000000000000000000000000000110000000000000000000000000000000000000000000011000000000000000000000000000000000000000000000000000000110100000011000001000011110000000000110000000011110000000000000000000000010000000000000000000055000000000000000000000000000000000000000008000000000000110000000001000000000000000000000000000000000011000000000000000000000000000100000000000000000000000000110022000000000022000000000033000022110011110066000000000011000011000000000000001100001100002222000000001100000000000600110000110000220000000000000022111100001111000011000011000000000000001101001111000000011100001100000000000000330000110000001100000011110000001111000022000022000100000011001100002211000000000000000000000000000000006600007701110000000000020000000000000000000000000000000000000000001100000000000000000000000000000100000000000000220000000000000000000000000000000000000000000000020000001111000000000011010000000011000000000022000000110011000000000003000000000000000000000000000000110000000000000000000000000000000000000000010000000000001100000000010000000000000000000000000000000000220000000000000000000000000008000000000000000033000000000000003300110000111122000000000044000000000088770000000000000000000000000000000000000000000001110000000000000000000003000000000000000000000011000000000000000000000000000000000000000100000000000000330000000300000000000000000000000000000000000011000000001100000000001100000000001101000000001111000000110000000000000000000000000300000000000000000000330000000000000000000000000000000000000000000011000001000000000000080000000000000000000000000000221100110000000000000000000000000000000000000000000011000002000000113300000000001100000000001100001100001100000000031100003300002200000000000000220000220000110000550000110000000001000011000044000000000044001155000000000000001100001100000000000000111100660000000000330000110000010022110011000011000011000011000022220000000000111100001100116601000000002200220000220000000000000011000011000011000000000000017700000011000011000000010000001100001100000000330000110000001100001100000011000011110001110000110000001100000003110000550000550000000000000033000022220000110000110000000022112222000000002200001133004400000044220011000011000011000001000000001100003300001122000000000000001100001100000000000000110100330000001100000000000600110000110000110000000011000022000000330000110000000000000011000011000001000000111100220044000033110000000000221100004400113311000000000011000111000000000000001100002200000011000000110000002200001100000000010000110000220000110000220000000000110000110000110000000000000033000022000100220000000001000011000011000000002211001100001100110011000011110000001100111100001100660000000022110011000000000000003300001100000002000000110022220000001101000011000011110000110000330000000000000011110000110000220000000000000011010011000000000011001100000022000044000000000000001100001100006601000000000011001100008877001100000011110000110000220022001100001100002200440000110000110000110011330044000000000022110033110000110000001100008877003311000000222200000000000022110011110000110000001100002211000022000011000044001111006600001100001100002200220033004400003311000000000022110000220022000000000000

def rank (i : ℕ) (locked : Bool) : ℕ :=
  if i=3124 then 6 else (ranks >>> (8*i + if locked then 4 else 0)) % 16

def number (f : K → K) (d : K) : ℕ :=
  (f 0).val+5*((f 1).val+5*((f 2).val+5*((f 3).val+5*((f 4).val+5*d.val))))

def tag (p : K[X]) := number (fun x => p.eval x) (p.coeff 1)

def bound (u : K) := if u=0 then 3 else if u= -1 then 6 else 8

def fee (s x y : K) := if s=0 then 1 else changeCost x y

def payment (s x y : K) (i j : ℕ) (c : Bool) :=
  rank i false ≤ bound x ∧ rank i true ≤ rank i false ∧
  1 ≤ rank i (!c) ∧ fee s x y + rank j c ≤ rank i (!c)

lemma tag_reset : tag (C (-1) : K[X])=3124 := by
  simp only [tag,eval_C,coeff_C]
  decide +kernel

lemma bound_le (u : K) : bound u≤8 := by revert u;decide

lemma bound_low (u : K) : 3≤ bound u := by revert u;decide

#print axioms tag_reset
#print axioms bound_le
#print axioms bound_low
end
end SigmaWillow

/-! The kernel verifies the rank inequality for every quadratic base with a linear cofactor. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

def cub (a b c d t : K) := a+t*(b+t*(c+t*d))

def law (s a b c d u v w : K) :=
  let A := cub a b c d
  let Q := cub u v w 0
  let X := fun t => A t*(Q t)^2
  let Y := fun t => (A t+s)*Phi (Q t)-s
  let i := number X (b*u^2+a*(2*u*v))
  let j := number Y (b*Phi u+(a+s)*(2*u*v+v))
  payment s (a*u^2) ((a+s)*Phi u-s) i j (decide (v=0 ∧ w=0))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
lemma back_law : ∀ a b u v w : K, u≠0 → w≠0 → (a≠0 ∨ b≠0) →
    law (if a=0 then 0 else 1) a b 0 0 u v w := by
  unfold law payment
  decide +kernel

#print axioms back_law
end
end SigmaWillow

/-! The rank inequality for a linear or constant base and a cofactor of degree at most three. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8000 in
lemma front_law : ∀ a b c d u v : K, u≠0 → (a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) →
    (v≠0 ∨ c≠0 ∨ d≠0) → law (if a=0 then 0 else 1) a b c d u v 0 := by
  unfold law payment
  decide +kernel

#print axioms front_law
end
end SigmaWillow

/-! Translate the six coordinates of both state polynomials to the finite rank calculation. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma cub_eval (e : p.natDegree≤3) (x : K) :
    p.eval x=cub (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) x := by
  conv_lhs => arg 2;rw [cubic_eq p e]
  simp only [eval_add,eval_C,eval_mul,eval_X,eval_pow,cub]
  ring

lemma quad_eval (e : q.natDegree≤2) (x : K) :
    q.eval x=cub (q.coeff 0) (q.coeff 1) (q.coeff 2) 0 x := by
  rw [cub_eval (by omega),coeff_eq_zero_of_natDegree_lt (show q.natDegree<3 by omega)]

def flat (p : K[X]) : Bool := decide (p.coeff 1=0 ∧ p.coeff 2=0)

lemma encode (dA : a.natDegree≤3) (dQ : q.natDegree≤2)
    (e : law u (a.coeff 0) (a.coeff 1) (a.coeff 2) (a.coeff 3)
      (q.coeff 0) (q.coeff 1) (q.coeff 2)) :
    payment u ((src a q).coeff 0) ((dst (C u) a q).coeff 0)
      (tag (src a q)) (tag (dst (C u) a q)) (flat q) := by
  have l : (src a q).coeff 1=a.coeff 1*q.coeff 0^2+a.coeff 0*(2*q.coeff 0*q.coeff 1) := by
    simp only [src,sq,mul_coeff_zero,mul_coeff_one]
    ring
  have r : (dst (C u) a q).coeff 1=a.coeff 1*Phi (q.coeff 0)+
      (a.coeff 0+u)*(2*q.coeff 0*q.coeff 1+q.coeff 1) := by
    simp [dst,Phi,sq,mul_coeff_zero,mul_coeff_one,coeff_one]
    ring
  rw [src0,dst0,tag,tag,l,r]
  simp only [src,dst,Phi,eval_mul,eval_sub,eval_add,eval_pow,eval_one,eval_C,cub_eval dA,quad_eval dQ]
  exact e

#print axioms cub_eval
#print axioms quad_eval
#print axioms encode
end
end SigmaWillow

/-! Coefficient tests for zero and for the absence of both linear and quadratic terms. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma flat_iff (dQ : q.natDegree≤2) :
    flat q=true ↔ q.natDegree=0 := by
  rw [flat,decide_eq_true_eq]
  constructor
  · rintro ⟨l,r⟩
    apply Nat.eq_zero_of_le_zero
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_cases t : 2< i
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    rcases (show i=1 ∨ i=2 by omega) with rfl|rfl
    · exact l
    exact r
  intro g
  exact ⟨coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)⟩

lemma flat_low (dQ : q.natDegree≤2) (g : flat q=true)
    (r : 2≤(src a q).natDegree) : 2≤ a.natDegree := by
  apply le_trans r
  have h := (flat_iff dQ).mp g
  unfold src
  exact (natDegree_mul_le).trans (by rw [natDegree_pow,h];simp)

lemma full (d : p.natDegree≤3) (n : p≠0) :
    p.coeff 0≠0 ∨ p.coeff 1≠0 ∨ p.coeff 2≠0 ∨ p.coeff 3≠0 := by
  by_contra! h
  apply n
  exact (cubic_eq p d).trans (by simp [h.1,h.2.1,h.2.2.1,h.2.2.2])

lemma deep (d : p.natDegree≤3) (n : 2≤ p.natDegree) :
    p.coeff 2≠0 ∨ p.coeff 3≠0 := by
  by_contra! h
  have k := leadingCoeff_ne_zero.mpr (show p≠0 by intro e;simp [e] at n)
  rw [←coeff_natDegree] at k
  rcases (show p.natDegree=2 ∨ p.natDegree=3 by omega) with l|l
  · rw [l] at k;exact k h.1
  rw [l] at k;exact k h.2

#print axioms flat_iff
#print axioms flat_low
#print axioms full
#print axioms deep
end
end SigmaWillow

/-! A normalized row of degree at least two satisfies the rank inequality. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

def Shape (q a : K[X]) :=
  (q.natDegree≤1 ∧ a.natDegree≤3) ∨ (q.natDegree≤2 ∧ a.natDegree≤1)

lemma Shape.dQ (s : Shape q a) : q.natDegree≤2 := by rcases s with l|l <;> omega
lemma Shape.dA (s : Shape q a) : a.natDegree≤3 := by rcases s with l|l <;> omega

lemma law_of_shape (s : Shape q a) (e : q.coeff 0≠0) (n : a≠0)
    (r : 2≤(src a q).natDegree) (k : u=if a.coeff 0=0 then 0 else 1) :
    payment u ((src a q).coeff 0) ((dst (C u) a q).coeff 0)
      (tag (src a q)) (tag (dst (C u) a q)) (flat q) := by
  apply encode s.dA s.dQ
  rw [k]
  by_cases m : q.coeff 2=0
  · rw [m]
    apply front_law _ _ _ _ _ _ e (full s.dA n)
    by_cases t : q.coeff 1=0
    · have j : flat q=true := decide_eq_true (And.intro t m)
      exact Or.inr (deep s.dA (flat_low s.dQ j r))
    exact Or.inl t
  have l : a.natDegree≤1 := by
    rcases s with c|c
    · exact (m (coeff_eq_zero_of_natDegree_lt (by omega))).elim
    exact c.2
  have v₂ : a.coeff 2=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have v₃ : a.coeff 3=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have k' := full s.dA n
  simp only [v₂,v₃,ne_eq,not_true_eq_false,or_false] at k'
  rw [v₂,v₃]
  exact back_law _ _ _ _ _ e m k'

#print axioms Shape.dQ
#print axioms Shape.dA
#print axioms law_of_shape
end
end SigmaWillow

/-! Choose a common scale that preserves all samples and normalizes all linear coefficients of the bases. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma Row.scale (h : Row P A) (t : x≠0) : Row (zoom x P) (zoom x A) := by
  constructor
  · unfold Good;rw [zoom_sample];exact h.base
  · unfold Good;rw [zoom_sample];exact h.factor
  rw [zoom_deg t,zoom_deg t]
  exact h.shape

lemma Trail.scale (w : Trail k F H U) (t : x≠0) :
    Trail k (zoom x ∘ F) (zoom x ∘ H) U := by
  refine ⟨fun i hi => (w.row i hi).scale t,?_,?_,?_⟩
  · intro i hi
    simpa only [Function.comp_apply,src0,zoom_sample] using w.read i hi
  · intro i hi
    have l := congrArg (zoom x) (w.step i hi)
    simpa only [zoom,dst,src,Phi,add_comp,sub_comp,mul_comp,pow_comp,one_comp,
      Function.comp_apply] using l
  intro i hi
  simp only [Function.comp_apply,zoom_deg t]
  exact w.line i hi

lemma nz_slope (d : P.natDegree=1) : P.coeff 1≠0 := by
  rw [←d,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by rintro rfl;simp at d)

def Scaled (k : ℕ) (F : ℕ → ℚ[X]) :=
  (∀ i≤ k,Int5 ((F i).coeff 1)) ∧ ∃ i≤ k,(F i).coeff 1=1

lemma Trail.scaled (w : Trail k F H U) (h : 0< k) :
    ∃ G J,Trail k G J U ∧ Scaled k G := by
  let V := Finset.range (k+1)
  let g (i : ℕ) := (F i).coeff 1
  have a : ∃ y∈V.image g,y≠0 := by
    rcases w.line 0 h with j|j
    · exact ⟨g 0,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),nz_slope j⟩
    exact ⟨g 1,Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),nz_slope j⟩
  obtain ⟨t,l,e,y,m,v⟩ := normalize _ a
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp m
  refine ⟨_,_,w.scale l,?_,j,Nat.le_of_lt_succ (Finset.mem_range.mp hj),?_⟩
  · intro i hi
    rw [Function.comp_apply,zoom_slope (w.row i hi).dP]
    exact e _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  rw [Function.comp_apply,zoom_slope (w.row j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).dP]
  exact v

#print axioms Row.scale
#print axioms Trail.scale
#print axioms nz_slope
#print axioms Trail.scaled
end
end SigmaWillow

/-! Obtain all reduced bases in one variable unless the initial edge already ends at minus one. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma base_mod (b : Row P A) (s : Int5 (P.coeff 1)) (j : Int5 (P.coeff 2)) :
    ∃ p,Mod P p := by
  apply has_mod
  intro i
  by_cases v : i≤2
  · obtain ⟨u,_,h⟩ := b.base
    interval_cases i
    · exact ⟨_,h⟩
    · exact s
    exact j
  rw [coeff_eq_zero_of_natDegree_lt (b.dP.trans_lt (by omega))]
  exact ⟨_,Red.zero⟩

lemma line_int (e : P.natDegree=1) : Int5 (P.coeff 2) := by
  rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  exact ⟨_,Red.zero⟩

lemma Trail.regular (w : Trail k F H U) (s : Scaled k F) (r : 0< k) :
    U 1= -1 ∨ ∃ f : ℕ → K[X],∀ i≤ k,Mod (F i) (f i) := by
  have L (i) (hi : i≤ k) := base_mod (w.row i hi) (s.1 i hi)
  by_cases b : Int5 ((F 0).coeff 2)
  · right
    have g (i) (hi : i≤ k) : ∃ p,Mod (F i) p := by
      apply L i hi
      cases i with
      | zero => exact b
      | succ i =>
        rcases w.line i hi with e|e
        · obtain ⟨p,hp⟩ := L i (by omega) (line_int e)
          exact incoming (w.step i hi) hp (w.row _ hi).base (s.1 _ hi)
            (w.row _ hi).dP (w.row i (by omega)).dA (w.row _ hi).factor
        exact line_int e
    choose! f hf using g
    exact ⟨f,hf⟩
  left
  have v : (F 1).natDegree=1 := (w.line 0 r).resolve_left fun e => b (line_int e)
  obtain ⟨q,hq⟩ := L 1 r (line_int v)
  have t := w.row 0 (Nat.zero_le k)
  obtain ⟨u,_,ha⟩ := t.factor
  obtain ⟨a,_,h⟩ := t.base
  have y := outgoing (w.step 0 r) hq (w.row 1 r).base t.base (s.1 _ (Nat.zero_le _))
    t.dP (w.row _ r).dA b ha
  have l := w.read 1 r
  rw [←show dst 1 (H 0) (F 0)=src (H 1) (F 1) from w.step 0 r] at l
  have e := (((ha.add Red.one).mul (((h.pow 2).add h).add Red.one)).sub Red.one)
  rw [y,neg_add_cancel,zero_mul,zero_sub] at e
  rw [show (1:ℚ[X])=C 1 by simp,dst0] at l
  exact l.eq e

#print axioms base_mod
#print axioms line_int
#print axioms Trail.regular
end
end SigmaWillow

/-! A common scaling of the cofactors yields genuine reductions or a homogeneous identity with a nonzero term. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

def Lift (k : ℕ) (H : ℕ → ℚ[X]) (x : ℚ) (h : ℕ → K[X]) :=
  ∀ i≤ k,Mod (C x*H i) (h i)

lemma reduce_factors (H : ℕ → ℚ[X]) (k : ℕ) :
    ∃ x h u,Lift k H x h ∧ Red x u ∧ (u=1 ∨ u=0 ∧ ∃ j≤ k,h j≠0) := by
  obtain ⟨t,_,s,m⟩ := normal (Finset.range (k+1)) H
  have l (j) (hj : j≤ k) : ∃ p,Mod (C t*H j) p :=
    s _ (Finset.mem_range.mpr (by omega))
  choose! h e using l
  rcases m with rfl|⟨r,j,hj,g⟩
  · exact ⟨_,_,1,e,Red.one,.inl rfl⟩
  have n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  exact ⟨_,_,0,e,r,.inr ⟨rfl,j,n,g _ (e j n)⟩⟩

lemma poly_nz (r : q.coeff 0≠0) : q≠0 := by
  rintro rfl
  exact r (coeff_zero _)

lemma cyclo_nz (q : K[X]) : Phi q≠0 := by
  apply poly_nz
  rw [phi0]
  exact SigmaMoss.Dunit _

lemma propagate (n : ∀ i≤ k,(f i).coeff 0≠0)
    (s : ∀ i< k,dst (C 0) (h i) (f i)=src (h (i+1)) (f (i+1)))
    (r : ∃ j≤ k,h j≠0) : ∀ j≤ k,h j≠0 := by
  have fz (i) (hi : i≤ k) : h i=0 ↔ h 0=0 := by
    induction i with
    | zero => exact Iff.rfl
    | succ i ih =>
      have d := s i hi
      rw [dst,map_zero,add_zero,sub_zero,src] at d
      have z := congrArg (fun p => p=0) d
      simp only [mul_eq_zero,cyclo_nz,or_false,pow_ne_zero 2 (poly_nz (n _ hi))] at z
      exact (Iff.of_eq z.symm).trans (ih (by omega))
  obtain ⟨j,l,v⟩ := r
  intro i g e
  exact v ((fz j l).mpr ((fz i g).mp e))

#print axioms reduce_factors
#print axioms poly_nz
#print axioms cyclo_nz
#print axioms propagate
end
end SigmaWillow

/-! Track the observed state and the normalization parameter through every reduced chart. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma zero_class (o : u=1 ∨ u=0) (v : Red x u) (t : Good P)
    (e : Mod (C x*P) p) : u=if p.coeff 0=0 then 0 else 1 := by
  obtain ⟨a,n,h⟩ := t
  have r := e 0
  rw [coeff_C_mul] at r
  rw [r.eq (v.mul h)]
  rcases o with rfl|rfl
  · simp [n]
  simp

lemma scaled_value (v : Red x u) (t : Red ((src A P).coeff 0) b)
    (e : Mod (C x*A) a) (k : Mod P p) :
    (src a p).coeff 0=u*b := by
  have h := e.source k 0
  rw [src,mul_assoc,coeff_C_mul] at h
  exact h.eq (v.mul t)

lemma effective (o : u=1 ∨ u=0 ∧ ∃ i≤ k,h i≠0)
    (g : ∀ i≤ k,u=if (h i).coeff 0=0 then 0 else 1)
    (n : ∀ i≤ k,(f i).coeff 0≠0)
    (s : ∀ i< k,dst (C u) (h i) (f i)=src (h (i+1)) (f (i+1))) :
    ∀ i≤ k,h i≠0 := by
  rcases o with rfl|⟨rfl,l⟩
  · intro i hi
    apply poly_nz
    intro e
    have r := g i hi
    simp [e] at r
  exact propagate n s l

lemma phi_deg (p : K[X]) : (Phi p).natDegree=2*p.natDegree := by
  rw [Phi,show (1:K[X])=C 1 by simp,natDegree_add_C]
  by_cases g : p.natDegree=0
  · have l := natDegree_add_le (p^2) p
    rw [natDegree_pow,g] at l
    omega
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),natDegree_pow]

lemma src_deg (m : a≠0) (l : q.coeff 0≠0) :
    (src a q).natDegree=a.natDegree+2*q.natDegree := by
  rw [src,natDegree_mul m (pow_ne_zero _ (poly_nz l)),natDegree_pow]

lemma dst_deg (z : a+C u≠0) :
    (dst (C u) a q).natDegree=a.natDegree+2*q.natDegree := by
  rw [dst,natDegree_sub_C,natDegree_mul z (cyclo_nz _),natDegree_add_C,phi_deg]

#print axioms zero_class
#print axioms scaled_value
#print axioms effective
#print axioms phi_deg
#print axioms src_deg
#print axioms dst_deg
end
end SigmaWillow

/-! An observable path modulo five with no two consecutive flat bases before a reset. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma reduced_shape (s : Row P A) (q : Mod P p) (m : Mod (C x*A) a) : Shape p a := by
  have g := m.degree.trans (natDegree_C_mul_le x A)
  rcases s.shape with h|h
  · exact .inl ⟨q.degree.trans h.1.le,g.trans h.2⟩
  exact .inr ⟨q.degree.trans h.1.le,g.trans h.2⟩

lemma no_flats (s : Row P A) (t : Row Q B) (e : dst 1 A P=src B Q) (v : Red x u)
    (q₁ : Mod P p) (q₂ : Mod Q q) (m : Mod (C x*A) a) (l : Mod (C x*B) g)
    (d : 2≤(src a p).natDegree) (d' : 2≤(src g q).natDegree)
    (b : flat p=true) (c : flat q=true) : False := by
  have ka := flat_low (q₁.degree.trans s.dP) b d
  have kb := flat_low (q₂.degree.trans t.dP) c d'
  have i := s.cubic (ka.trans (m.degree.trans (natDegree_C_mul_le _ _)))
  have j := t.cubic (kb.trans (l.degree.trans (natDegree_C_mul_le _ _)))
  have f := q₂ 1
  rw [(of_decide_eq_true c).1] at f
  have r := shrink (scale_identity e x) ((natDegree_C_mul_le _ _).trans s.dA) i.le j
    t.base f v m q₁
  omega

structure View (k : ℕ) (u : K) (f h : ℕ → K[X]) (U : ℕ → K) : Prop where
  kind : u=1 ∨ u=0
  shape : ∀ i≤ k,Shape (f i) (h i)
  base : ∀ i≤ k,(f i).coeff 0≠0
  factor : ∀ i≤ k,h i≠0
  scalar : ∀ i≤ k,u=if (h i).coeff 0=0 then 0 else 1
  read : ∀ i≤ k,(src (h i) (f i)).coeff 0=u*U i
  step : ∀ i< k,dst (C u) (h i) (f i)=src (h (i+1)) (f (i+1))
  variation : ∃ i≤ k,(f i).coeff 1=1
  sparse : ∀ i< k,2≤(src (h i) (f i)).natDegree →
    2≤(src (h (i+1)) (f (i+1))).natDegree →
    flat (f i)=true → flat (f (i+1))=true → False

#print axioms reduced_shape
#print axioms no_flats
end
end SigmaWillow

/-! Every nonempty rational trail has a reduced view or a direct transition to minus one. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}

lemma Trail.view_of_scaled (w : Trail k F H U) (s : Scaled k F) (r : 0< k) :
    U 1= -1 ∨ ∃ u f h,View k u f h U := by
  rcases w.regular s r with z|⟨f,e⟩
  · exact .inl z
  obtain ⟨t,h,u,T,v,o⟩ := reduce_factors H k
  have c : u=1 ∨ u=0 := o.imp_right And.left
  have b (i) (hi : i≤ k) := (w.row _ hi).base.unit (e i hi)
  have l (i) (hi : i≤ k) := zero_class c v (w.row _ hi).factor (T i hi)
  have y (i) (hi : i< k) := transfer_mod (w.step _ hi) (e _ hi.le) (e _ hi) v (T _ hi.le) (T _ hi)
  right
  refine ⟨u,f,h,c,fun i hi => reduced_shape (w.row _ hi) (e _ hi) (T _ hi),b,
    effective o l b y,l,fun _ hi => scaled_value v (w.read _ hi) (T _ hi) (e _ hi),y,?_,?_⟩
  · obtain ⟨i,hi,m⟩ := s.2
    have j := e i hi 1
    rw [m] at j
    exact ⟨i,hi,j.eq Red.one⟩
  intro i hi
  exact no_flats (w.row _ hi.le) (w.row _ hi) (w.step _ hi) v
    (e _ hi.le) (e _ hi) (T _ hi.le) (T _ hi)

lemma Trail.view (w : Trail k F H U) (r : 0< k) :
    U 1= -1 ∨ ∃ u f h,View k u f h U := by
  obtain ⟨_,_,m,s⟩ := w.scaled r
  exact m.view_of_scaled s r

#print axioms Trail.view_of_scaled
#print axioms Trail.view
end
end SigmaWillow

/-! The normalized state degree stays unchanged until the next state is the constant minus one. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}
variable {locked : Bool}
open Finset

def point (f h : ℕ → K[X]) (i : ℕ) := src (h i) (f i)

lemma View.move (w : View k u f h U) (l : i< k) :
    (point f h (i+1)).natDegree=(point f h i).natDegree ∨
    (u=1 ∧ point f h (i+1)=C (-1) ∧ U (i+1)= -1) := by
  by_cases e : h i+C u=0
  · have z : u=1 := w.kind.resolve_right (by
      intro j
      rw [j,map_zero,add_zero] at e
      exact w.factor i l.le e)
    have a : point f h (i+1)=C (-1) := by
      rw [point,←w.step i l,dst,e,zero_mul,z,zero_sub,map_neg]
    have t : (point f h (i+1)).coeff 0=u*U (i+1) := w.read _ l
    rw [z,one_mul,a,coeff_C] at t
    exact .inr ⟨z,a,by simpa using t.symm⟩
  left
  rw [point,←w.step i l,dst_deg e,point,src_deg (w.factor i l.le) (w.base i l.le)]

lemma View.start (w : View k u f h U) : 2≤(point f h 0).natDegree := by
  by_contra! r
  have m (i) (hi : i≤ k) : (point f h i).natDegree<2 := by
    induction i with
    | zero => exact r
    | succ i ih =>
      rcases w.move hi with j|⟨_,e,_⟩
      · rw [j];exact ih (by omega)
      rw [e,natDegree_C];decide
  obtain ⟨i,hi,b⟩ := w.variation
  have d := m i hi
  rw [point,src_deg (w.factor _ hi) (w.base _ hi)] at d
  rw [coeff_eq_zero_of_natDegree_lt (show (f i).natDegree<1 by omega)] at b
  exact zero_ne_one b

#print axioms View.move
#print axioms View.start
end
end SigmaWillow

/-! A legal current state pays for the next residue change and leaves the next rank intact. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}
variable {locked : Bool}
open Finset

def budget (f h : ℕ → K[X]) (i : ℕ) (b : Bool) := rank (tag (point f h i)) b

lemma payment.usable {x y : K} {c : Bool} (p : payment u x y i j c)
    (l : locked=true → c=true → False) :
    1≤ rank i locked ∧ rank i locked≤ bound x ∧
    fee u x y+rank j c≤ rank i locked := by
  obtain ⟨g,h,m,r⟩ := p
  have k : rank i (!c)≤ rank i locked := by
    cases c <;> cases locked
    · exact h
    · exact le_rfl
    · exact le_rfl
    exact (l rfl rfl).elim
  exact ⟨m.trans k,by cases locked;exact g;exact h.trans g,r.trans k⟩

lemma View.pay (w : View k u f h U) (v : i≤ k) (d : 2≤(point f h i).natDegree)
    (l : locked=true → flat (f i)=true → False) :
    1≤ budget f h i locked ∧ budget f h i locked≤ bound (U i) ∧
    (i< k → changeCost (U i) (U (i+1))+budget f h (i+1) (flat (f i))≤ budget f h i locked) := by
  have r := law_of_shape (w.shape i v) (w.base i v) (w.factor i v) d (w.scalar i v)
  obtain ⟨l₀,z,p⟩ := r.usable l
  rw [w.read i v] at z
  refine ⟨l₀,z.trans ?_,?_⟩
  · rcases w.kind with rfl|rfl
    · simp
    rw [zero_mul,show bound 0=3 by decide]
    exact bound_low _
  intro j
  rw [w.step i j,w.read i v,w.read _ j] at p
  apply le_trans _ p
  apply Nat.add_le_add_right
  rcases w.kind with rfl|rfl
  · simp [fee]
  simpa only [fee,ite_true] using SigmaMoss.cost_le (U i) (U (i+1))

#print axioms payment.usable
#print axioms View.pay
end
end SigmaWillow

/-! Sum rank losses until a reset. At that edge a bound for the shorter suffix suffices. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}
variable {locked : Bool}
open Finset

def changes (U : ℕ → K) (i k : ℕ) := ∑ j ∈ range k,changeCost (U (i+j)) (U (i+j+1))

lemma changes_succ (U : ℕ → K) (i k : ℕ) :
    changes U i (k+1)=changes U (i+1) k+changeCost (U i) (U (i+1)) := by
  unfold changes
  rw [sum_range_succ',Nat.add_zero]
  simp only [Nat.add_right_comm i 1,←Nat.add_assoc]

lemma changes_skip (U : ℕ → K) (i k : ℕ) : changes (skip U i) 0 k=changes U i k := by
  simp only [changes,skip,Nat.zero_add,←Nat.add_assoc]

lemma View.block (w : View k u f h U)
    (tail : ∀ i j,0< i → i+j≤ k → changes U i j+1≤ bound (U i))
    (j : ℕ) (e : i+j≤ k) (d : 2≤(point f h i).natDegree)
    (l : locked=true → flat (f i)=true → False) :
    changes U i j+1≤ budget f h i locked := by
  induction j generalizing i locked with
  | zero =>
    simpa [changes] using (w.pay (by omega : i≤ k) d l).1
  | succ j ih =>
    have m : i< k := by omega
    have p := (w.pay m.le d l).2.2 m
    rw [changes_succ]
    have t : changes U (i+1) j+1≤ budget f h (i+1) (flat (f i)) := by
      rcases w.move m with h₁|⟨_,a,b⟩
      · have n : 2≤(point f h (i+1)).natDegree := h₁.symm ▸ d
        exact ih (by omega) n (w.sparse i m d n)
      have g := tail (i+1) j (by omega) (by omega)
      rw [b,show bound (-1)=6 by decide] at g
      rw [budget,a,tag_reset,rank]
      exact g
    omega

lemma View.total (w : View k u f h U)
    (tail : ∀ i j,0< i → i+j≤ k → changes U i j+1≤ bound (U i)) :
    changes U 0 k+1≤ bound (U 0) := by
  have l : false=true → flat (f 0)=true → False := by simp
  exact (w.block tail k (by omega : 0+k≤ k) w.start l).trans
    (w.pay (Nat.zero_le k) w.start l).2.1

#print axioms changes_succ
#print axioms changes_skip
#print axioms View.block
#print axioms View.total
end
end SigmaWillow

/-! The residue of the sampled state changes at most seven times along the entire rational path. -/

namespace SigmaWillow
noncomputable section
open Polynomial
open SigmaMoss (Red changeCost)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {x y z w m n : ℚ} {u v b c d : K}
variable {P Q R A B : ℚ[X]} {p q r a g : K[X]} {i j k l : ℕ}
variable {F H : ℕ → ℚ[X]} {f h : ℕ → K[X]} {U : ℕ → K}
variable {locked : Bool}
open Finset

lemma Trail.nz (w : Trail k F H U) (l : i≤ k) : U i≠0 := by
  obtain ⟨q,v,hq⟩ := (w.row i l).base
  obtain ⟨a,e,ha⟩ := (w.row i l).factor
  have t := w.read i l
  rw [src0] at t
  rw [t.eq (ha.mul (hq.pow 2))]
  exact mul_ne_zero e (pow_ne_zero _ v)

lemma reset_cost : ∀ x : K,x≠0 → changeCost x (-1)+6≤ bound x := by decide

theorem Trail.changes_le (w : Trail k F H U) : changes U 0 k+1≤ bound (U 0) := by
  induction k using Nat.strong_induction_on generalizing F H U with
  | h k ih =>
    have rest (i j : ℕ) (l : 0< i) (e : i+j≤ k) : changes U i j+1≤ bound (U i) := by
      have r := ih j (by omega) (w.skipBy e)
      rw [changes_skip] at r
      simpa only [skip,Nat.add_zero] using r
    cases k with
    | zero =>
      simp only [changes,range_zero,sum_empty,zero_add]
      exact le_trans (by decide : 1≤3) (bound_low _)
    | succ k =>
      rcases w.view (by omega) with b|⟨_,_,_,m⟩
      · have t := rest 1 k (by omega) (by omega)
        have l := reset_cost _ (w.nz (Nat.zero_le _))
        rw [changes_succ,zero_add,b]
        rw [b,show bound (-1)=6 by decide] at t
        omega
      exact m.total rest

theorem Trail.seven (w : Trail k F H U) : changes U 0 k≤7 := by
  have z := w.changes_le.trans (bound_le _)
  omega

#print axioms Trail.nz
#print axioms reset_cost
#print axioms Trail.changes_le
#print axioms Trail.seven
end
end SigmaWillow

/-! Translate the common parameter of a prime path to the origin. -/

namespace SigmaWillow
noncomputable section
open Polynomial Filter Finset
open SigmaMoss (Red changeCost switches prime)
open SigmaTurning (Frame start finish Run Record total)
local notation "K" => ZMod 5
attribute [local instance] SigmaMoss.five
variable {P Q : ℚ[X]} {k i j N t m d n : ℕ} {Z : ℕ → Frame}
variable {B A : ℕ → ℕ}

def centered (t : ℕ) (P : ℚ[X]) := P.comp (X+C (t:ℚ))

lemma center_deg (t : ℕ) (P : ℚ[X]) : (centered t P).natDegree=P.natDegree := by
  rw [centered,natDegree_comp,natDegree_add_C,natDegree_X,mul_one]

lemma center_at (e : P.eval (t:ℚ)=(n:ℚ)) : Red ((centered t P).coeff 0) n := by
  rw [centered,coeff_zero_eq_eval_zero,eval_comp,eval_add,eval_X,eval_C,zero_add,e]
  simpa using Red.ofInt (n:ℤ)

lemma center_good (e : P.eval (t:ℚ)=(n:ℚ)) (p : n.Prime) (l : 5< n) :
    Good (centered t P) :=
  ⟨n,by simpa using prime _ p l,center_at e⟩

def observed (B A : ℕ → ℕ) (i : ℕ) : K := (A i:K)*(B i:K)^2

lemma observed_eq (B A : ℕ → ℕ) (k : ℕ) :
    changes (observed B A) 0 k=switches B A k := by
  rw [←SigmaMoss.exact_cost]
  simp only [changes,observed,SigmaMoss.bill,SigmaMoss.toll,SigmaMoss.cost,Int.cast_natCast]

def Format (z : Frame) :=
  (z.1.natDegree=1 ∧ z.2.natDegree≤3) ∨ (z.1.natDegree=2 ∧ z.2.natDegree≤1)

theorem along (l : 5≤ N) (r : Run N k B A)
    (v : ∀ i≤ k,Record (Z i) t (B i) (A i)) (e : ∀ i≤ k,Format (Z i))
    (g : ∀ i< k,start (Z (i+1))=finish (Z i))
    (m : ∀ i< k,(Z i).1.natDegree=1 ∨ (Z (i+1)).1.natDegree=1) :
    switches B A k≤7 := by
  rw [←observed_eq]
  apply Trail.seven (F:=fun i => centered t (Z i).1) (H:=fun i => centered t (Z i).2)
  constructor
  · intro i hi
    have b := r.row i hi
    refine ⟨center_good (v _ hi).1 b.primeQ (l.trans_lt b.lowQ),
      center_good (v _ hi).2 b.primeA (l.trans_lt b.lowA),?_⟩
    simp only [center_deg]
    exact e _ hi
  · intro i hi
    rw [src0]
    exact (center_at (v _ hi).2).mul ((center_at (v _ hi).1).pow 2)
  · intro i hi
    have a := congrArg (centered t) (g i hi).symm
    simpa only [centered,start,finish,add_comp,sub_comp,mul_comp,pow_comp,one_comp,
      src,dst,Phi] using a
  intro i hi
  simp only [center_deg]
  exact m _ hi

#print axioms center_deg
#print axioms center_at
#print axioms center_good
#print axioms observed_eq
#print axioms along
end
end SigmaWillow
