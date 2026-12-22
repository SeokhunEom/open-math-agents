import SigmaDoveFinite

/-! Descent at eleven, exclusion of cubic coordinates, and uniform separation on rational arguments. -/

/- At infinity the leading form is a square times a fixed squarefree quartic. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {D E F G : 𝔽[X]} {i : 𝔽}

lemma edge_five {K : Type} [CommRing K] (a b x : K) :
    test5 a b 0 x=((x+1)*b^2)^2*(factorU x*(factorU x-4*(x+1))) := by
  unfold test5 quartic
  ring

lemma edge_nine {K : Type} [CommRing K] (v x : K) :
    test9 v 0 x=((x+1)*v)^2*(factorU x*(factorU x-4*(x+1))) := by
  unfold test9 square9 beta psi
  ring

lemma zline : (X+1:𝔽[X])≠0 := by
  intro e
  simpa using congrArg (eval (0:𝔽)) e

lemma possible_five (a : 𝔽) (s : a=0 ∨ a=1 ∨ a=2)
    (h : Thin (test5 (C a) E (C i) X)) (l : E.natDegree=0) : E=0 ∧ i=0 := by
  by_cases p : i=0
  · refine ⟨?_,p⟩
    by_contra t
    rw [p,map_zero,edge_five] at h
    exact edge_test (h.cancel (mul_ne_zero zline (pow_ne_zero 2 t)))
  have a' : C (E.coeff 0/i)*C i=E := by
    rw [←map_mul,div_mul_cancel₀ _ p,←eq_C_of_natDegree_eq_zero l]
  rw [five_scale _ _ _ _ _ a',show (C i)^4=((C i)^2)^2 by ring] at h
  have v := h.cancel (pow_ne_zero 2 (C_ne_zero.mpr p))
  exfalso
  rcases s with rfl|rfl|rfl
  · rw [map_zero] at v
    exact left5_all _ v
  · rw [map_one] at v
    exact mid5_all _ v
  · rw [show C (2:𝔽)=(2:𝔽[X]) by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]] at v
    exact right5_all _ v

lemma possible_nine (h : Thin (test9 E (C i) X)) (l : E.natDegree≤1) : E=0 := by
  by_cases p : i=0
  · by_contra t
    rw [p,map_zero,edge_nine] at h
    exact edge_test (h.cancel (mul_ne_zero zline t))
  have v : E*C i⁻¹*C i=E := by rw [mul_assoc,←map_mul,inv_mul_cancel₀ p,map_one,mul_one]
  rw [nine_scale _ _ _ _ v] at h
  have d : (E*C i⁻¹).natDegree≤1 := (natDegree_mul_C_le ..).trans l
  have z := finite_nine d (h.cancel (C_ne_zero.mpr p))
  exact v.symm.trans (by rw [z,zero_mul])

#print axioms edge_five
#print axioms edge_nine
#print axioms zline
#print axioms possible_five
#print axioms possible_nine
end
end SigmaDove

/- Reduction of homogeneous parameters without assuming integrality of the rational point at eleven. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => Int.castRingHom ℚ
local notation "κ" => Int.castRingHom (ZMod 11)
variable {A B F G H P Q U V W : ℤ[X]} {S T E : ℚ[X]} {d n k : ℕ} {c : ℤ}

lemma map5 {K : Type} [CommRing K] (j : ℤ →+* K) (a d : ℤ) (E : ℤ[X]) :
    (test5 (C a) E (C d) X).map j=test5 (C (j a)) (E.map j) (C (j d)) X := by
  simp only [test5,quartic,coefficient,constant,shift,factorU,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,Polynomial.map_sub,Polynomial.map_neg,map_X,map_C,Polynomial.map_one,
    Polynomial.map_ofNat]

lemma map9 {K : Type} [CommRing K] (j : ℤ →+* K) (d : ℤ) (E : ℤ[X]) :
    (test9 E (C d) X).map j=test9 (E.map j) (C (j d)) X := by
  simp only [test9,linear9,square9,beta,psi,factorU,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_add,Polynomial.map_sub,Polynomial.map_neg,map_X,map_C,Polynomial.map_one,
    Polynomial.map_ofNat]

lemma project (h : SigmaSora.Clears E d G) (v : 0< d) (w : SigmaTeal.Reduced G d) :
    G.natDegree=E.natDegree ∧ (G.map κ=0 → ((d:ℤ):ZMod 11)≠0) := by
  constructor
  · unfold SigmaSora.Clears at h
    rw [←natDegree_map_eq_of_injective SigmaSora.injected G,h,natDegree_C_mul
      (by exact_mod_cast v.ne' : (d:ℚ)≠0)]
  · intro u r
    exact w 11 (by decide) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp r)
      ((SigmaTeal.map_zero_iff G 11).mp u)

lemma scale_clear (h : SigmaSora.Clears E d G) :
    E*C (ι (d:ℤ))=G.map ι := by
  change E*C ((d:ℤ):ℚ)=G.map ι
  rw [Int.cast_natCast,mul_comm]
  exact h.symm

lemma integral_five (a : ℤ) (e : a=0 ∨ a=1 ∨ a=2) (b : ℚ) :
    ¬Thin (test5 (C (ι a)) (C b) 1 X) := by
  intro h
  obtain ⟨d,G,v,u,w⟩ := SigmaSora.choose_num (C b)
  obtain ⟨l,g⟩ := project u v w
  rw [natDegree_C] at l
  have r : Thin ((test5 (C a) G (C (d:ℤ)) X).map ι) := by
    rw [map5,five_scale _ _ _ _ _ (scale_clear u),←map_pow]
    exact h.scalar _
  have m := reduce r
  rw [map5] at m
  have t : κ a=0 ∨ κ a=1 ∨ κ a=2 := by
    rcases e with rfl|rfl|rfl <;> norm_num
  obtain ⟨f,j⟩ := possible_five (κ a) t m (Nat.eq_zero_of_le_zero (natDegree_map_le.trans l.le))
  exact g f j

#print axioms map5
#print axioms map9
#print axioms project
#print axioms scale_clear
#print axioms integral_five
end
end SigmaDove

/- Saturate a primitive divisor before reduction modulo eleven. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => Int.castRingHom ℚ
local notation "κ" => Int.castRingHom (ZMod 11)
variable {A B F G H P Q U V W : ℤ[X]} {S T E : ℚ[X]} {d n k : ℕ} {c : ℤ}

lemma prim_nonzero (w : W.IsPrimitive) : W.map κ≠0 := by
  intro e
  have d := (SigmaTeal.map_zero_iff W 11).mp e
  have t := isPrimitive_iff_isUnit_of_C_dvd.mp w _ d
  norm_num [Int.isUnit_iff] at t

lemma prim_cancel (w : W.IsPrimitive) (a : c≠0) (e : W ∣ C c*H) : W ∣ H := by
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ w).mpr
  have d := Polynomial.map_dvd ι e
  rw [Polynomial.map_mul,map_C] at d
  have t : IsUnit (C (ι c)) := isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr ((map_ne_zero_iff ι SigmaSora.injected).mpr a))
  exact d.trans (by simpa only [one_mul] using mul_dvd_mul (t.dvd : C (ι c)∣1) (dvd_refl (H.map ι)))

lemma prim_zero (p : G≠0) (e : G.map κ=0) :
    ∃ c : ℤ,∃ U : ℤ[X],c≠0 ∧ κ c=0 ∧ U.map κ≠0 ∧ U.natDegree=G.natDegree ∧ G=C c*U := by
  have u := prim_nonzero G.isPrimitive_primPart
  have t := G.eq_C_content_mul_primPart
  refine ⟨G.content,G.primPart,mt content_eq_zero_iff.mp p,?_,u,natDegree_primPart _,t⟩
  rw [t,Polynomial.map_mul,map_C] at e
  exact C_injective ((mul_eq_zero.mp e).resolve_right u |>.trans (map_zero _).symm)

lemma tangent_divides {T₀ : ℤ[X]} {l : ℤ} (w : W.IsPrimitive) (e : H=Q*W^2) (v : c≠0)
    (g : H=C l*P^2+C c*T₀) :
    W ∣ 2*derivative P*T₀-P*derivative T₀ := by
  have j : W ∣ H := by rw [e]; exact dvd_mul_of_dvd_right (dvd_pow_self W (by decide)) _
  have k : W ∣ derivative H := by rw [e];exact square_factor Q W
  apply prim_cancel w v
  have t : C c*(2*derivative P*T₀-P*derivative T₀) = 2*derivative P*H-P*derivative H := by
    rw [g,derivative_add,derivative_mul,derivative_mul,derivative_C,derivative_C,
      derivative_sq,show C (2:ℤ)=(2:ℤ[X]) by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
    ring
  rw [t]
  exact dvd_sub (dvd_mul_of_dvd_right j _) (dvd_mul_of_dvd_right k _)

#print axioms prim_nonzero
#print axioms prim_cancel
#print axioms prim_zero
#print axioms tangent_divides
end
end SigmaDove

/- The extra derivative constraint at the zero residue forces the large square divisor to divide a linear polynomial. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {D E F G : 𝔽[X]} {i : 𝔽}

lemma drop_unit {a : 𝔽} (h : a≠0) (e : F ∣ C a*G) : F ∣ G := by
  have u : IsUnit (C a) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr h)
  exact e.trans (by simpa only [one_mul] using mul_dvd_mul (u.dvd : C a∣1) (dvd_refl G))

lemma unit_divide (a : i≠0) (q : C i*(psi X)^2=G*F^2) : F ∣ psi X := by
  have h : F ∣ (psi X)^2 := drop_unit a (by
    rw [q]; exact dvd_mul_of_dvd_right (dvd_pow_self F (by decide)) _)
  have t : F ∣ 2*derivative (psi X)*psi X := by
    apply drop_unit a
    have dy : 2*derivative (psi (X:𝔽[X]))*psi X=derivative (psi X^2) := by
      rw [derivative_sq,show C (2:𝔽)=(2:𝔽[X]) by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
      ring
    rw [dy,←derivative_C_mul,q]
    exact square_factor G F
  obtain ⟨A,B,v⟩ := unit_test
  have c : psi X=A*psi X^2+B*linear9 X*(2*derivative (psi X)*psi X) := by
    linear_combination -psi X*v
  rw [c]
  exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right t _)

lemma tangent_small {s : 𝔽} (a : i≠0) (p : s≠0) (q : C i*(psi X)^2=G*F^2)
    (r : F ∣ 2*derivative (psi X)*(C s*E*linear9 X)-psi X*D) :
    F ∣ E := by
  have u := unit_divide a q
  have z : F ∣ 2*derivative (psi X)*(C s*E*linear9 X) :=
    (dvd_sub_left (dvd_mul_of_dvd_left u D)).mp r
  have f := unit_test.of_isCoprime_of_dvd_left u
  apply drop_unit p
  apply f.dvd_of_dvd_mul_left
  convert z using 1
  ring

#print axioms drop_unit
#print axioms unit_divide
#print axioms tangent_small
end
end SigmaDove

/- The specialised square divisor would have degree at least six and at most one. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "𝔽" => ZMod 11
variable {D E F G : 𝔽[X]} {i : 𝔽}

lemma psi_large : (psi (X:𝔽[X]))≠0 ∧ 7≤(psi (X:𝔽[X])).natDegree := by
  rw [←units_ok]
  have z : below 7 units≠true := by decide +kernel
  exact (not_or.mp (mt (below_spec 7 units).mpr z)).imp_right le_of_not_gt

theorem collapse {s : 𝔽} (a : i≠0) (p : s≠0) (q : C i*(psi X)^2=G*F^2)
    (r : F ∣ 2*derivative (psi X)*(C s*E*linear9 X)-psi X*D)
    (e : E≠0) (b : E.natDegree≤1) (c : G.natDegree≤2) : False := by
  have h := (natDegree_le_of_dvd (tangent_small a p q r) e).trans b
  obtain ⟨u,v⟩ := psi_large
  have l := divisor_bound q (mul_ne_zero (C_ne_zero.mpr a) (pow_ne_zero _ u)) c
  rw [natDegree_C_mul a,natDegree_pow] at l
  omega

#print axioms psi_large
#print axioms collapse
end
end SigmaDove

/- Resolve the common zero residue without assuming a bound on the order of the numerator. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => Int.castRingHom ℚ
local notation "κ" => Int.castRingHom (ZMod 11)
variable {A B F G H P Q U V W : ℤ[X]} {S T E : ℚ[X]} {d n k : ℕ} {c : ℤ}
local notation "𝔽" => ZMod 11
variable {l r : ℤ}

lemma map_psi : (psi (X:ℤ[X])).map κ=psi X := by
  simp [psi,factorU]

lemma map_linear : (linear9 (X:ℤ[X])).map κ=linear9 X := by
  simp only [linear9,beta,psi,factorU,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_ofNat,Polynomial.map_one,map_X]

lemma at_zero (b : κ r≠0) (a : c≠0) (v : κ c=0) (u : U.map κ≠0)
    (l : U.natDegree≤1) (e : Thin ((test9 (C c*U) (C r) X).map ι)) : False := by
  let H := test9 (C c*U) (C r) X
  let L := (-27:ℤ)*r^2
  let T := C r*U*linear9 X+C c*U^2*square9 X
  have i : κ L≠0 := by
    rw [show L=(-27:ℤ)*r^2 by rfl,map_mul,map_pow]
    exact mul_ne_zero (by decide) (pow_ne_zero _ b)
  have t : H=C L*psi X^2+C c*T := by
    dsimp only [H,L,T,test9]
    rw [map_mul,map_pow,map_neg,map_ofNat]
    ring
  have q : H.map κ=C (κ L)*psi X^2 := by
    rw [t,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,map_C,map_C,v,map_zero,zero_mul,
      add_zero,Polynomial.map_pow,map_psi]
  have h : H≠0 := by
    intro y
    rw [y,Polynomial.map_zero] at q
    exact (mul_ne_zero (C_ne_zero.mpr i) (pow_ne_zero _ psi_large.1)) q.symm
  obtain ⟨W,Q,w,d,g⟩ := integral e h
  have j := congrArg (Polynomial.map κ) g
  rw [q,Polynomial.map_mul,Polynomial.map_pow] at j
  have s : T.map κ=C (κ r)*U.map κ*linear9 X := by
    simp only [T,Polynomial.map_add,Polynomial.map_mul,map_C,v,map_zero,zero_mul,add_zero,map_linear]
  have y := Polynomial.map_dvd κ (tangent_divides w g a t)
  rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_mul,s,
    Polynomial.map_ofNat,←derivative_map,map_psi] at y
  exact collapse i b j y u (natDegree_map_le.trans l) (natDegree_map_le.trans d)

#print axioms map_psi
#print axioms map_linear
#print axioms at_zero
end
end SigmaDove

/- All four rational discriminant tests fail, including parameters with denominators divisible by eleven. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => Int.castRingHom ℚ
local notation "κ" => Int.castRingHom (ZMod 11)
variable {A B F G H P Q U V W : ℤ[X]} {S T E : ℚ[X]} {d n k : ℕ} {c : ℤ}
local notation "𝔽" => ZMod 11
variable {l r : ℤ}

theorem integral_nine (l : E.natDegree≤1) (v : E≠0) : ¬Thin (test9 E 1 X) := by
  intro h
  obtain ⟨d,G,d',u,w⟩ := SigmaSora.choose_num E
  obtain ⟨i,g⟩ := project u d' w
  have o : G≠0 := by
    intro e
    unfold SigmaSora.Clears at u
    rw [e,Polynomial.map_zero] at u
    exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast d'.ne' : (d:ℚ)≠0)) v u.symm
  have t : Thin ((test9 G (C (d:ℤ)) X).map ι) := by
    rw [map9,nine_scale _ _ _ _ (scale_clear u),←map_pow]
    exact h.scalar _
  have m := reduce t
  rw [map9] at m
  have a := possible_nine m (natDegree_map_le.trans (i.le.trans l))
  obtain ⟨c,U,p,j,k,dg,f⟩ := prim_zero o a
  rw [f] at t
  exact at_zero (r:=d) (g a) p j k (dg.le.trans (i.le.trans l)) t

theorem impossible : ¬Exceptional := by
  rintro (⟨a,b,s,h⟩|⟨E,l,v,h⟩)
  · rcases s with rfl|rfl|rfl
    · exact integral_five 0 (by simp) b (by simpa using h)
    · exact integral_five 1 (by simp) b (by simpa using h)
    · exact integral_five 2 (by simp) b (by simpa using h)
  · exact integral_nine l v h

#print axioms integral_nine
#print axioms impossible
end
end SigmaDove

/- Exclude both cubic possibilities for pairs parametrised over the rationals. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg Top Tame)
variable {P R F G A B : ℚ[X]} {a b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ
variable {p d e α : ℚ} {Q S U V W T : ℚ[X]} {x y z : ℂ}
variable {B₀ F₀ G₀ : ℚ[X]}

theorem lower (he : Escape) (w : Large P R) : 4≤ P.natDegree := by
  obtain ⟨⟨_,_,⟨c,_⟩,_⟩,m,n,h,_⟩ := test he w
  have g := h.use.1
  by_contra! z
  obtain ⟨b,u,f⟩ := samples (by omega) w
  have d := dilate_deg (P:=P) u
  have r := dilate_deg (P:=R) u
  have p := SigmaAvocet.rise f (by omega)
  have v := SigmaAvocet.rise (SigmaAvocet.switch f) (by omega)
  rw [show (dilate b P).natDegree=3 by omega] at p
  exact impossible (cubic_tests (SigmaAvocet.typed he f) (torsion he f) p v
    (by omega) (by omega) (unequal f))

def Criteria (P R : ℚ[X]) :=
  Test P R ∧ 4≤ P.natDegree ∧ 4≤ R.natDegree ∧ 4 ∣ P.natDegree+R.natDegree

theorem criteria (he : Escape) (w : Large P R) : Criteria P R :=
  ⟨test he w,lower he w,lower he (SigmaAvocet.other w),sum he w⟩

theorem small_side (h : Criteria P R) (l : P.natDegree≤ R.natDegree) :
    4≤ P.natDegree ∧ 7≤ R.natDegree ∧
      (P.natDegree=4 → R.natDegree=12 ∧ 7≤(R-P^3).natDegree) := by
  obtain ⟨⟨⟨_,_,⟨c,_⟩,_⟩,_,_,a,_⟩,m,_,z⟩ := h
  obtain ⟨q,t,v⟩ := a.use
  refine ⟨m,by omega,fun g => ⟨by omega,(v (by omega)).2⟩⟩

#print axioms lower
#print axioms Criteria
#print axioms criteria
#print axioms small_side
end
end SigmaDove

/- Rational functions whose polynomial quotients violate the strengthened degree criteria stay uniformly separated. -/

namespace SigmaDove
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma bound (he : Escape) (h : ¬Criteria P R) :
    ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r → ∀ x : ℚ,P.eval x=q → R.eval x≠r := by
  by_contra! t
  exact h (criteria he t)

lemma apart (he : Escape) (h : ¬Criteria P R) (b : ℚ) :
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

lemma on_ray (he : Escape) (j : A≠0) (h : ¬Criteria P (B/A)) (c : b≠0) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ t : ℕ,P.eval (b*t)=q → ε ≤ |B.eval (b*t)/A.eval (b*t)-r| := by
  obtain ⟨e,g,M,v⟩ := apart he h b
  obtain ⟨m,u⟩ := SigmaAvocet.error j B c (half_pos g)
  obtain ⟨K,f⟩ := SigmaAvocet.onward P b m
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

theorem separated (he : Escape) (j : A≠0) (h : ¬Criteria P (B/A)) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ x : ℚ,P.eval x=q → ε ≤ |B.eval x/A.eval x-r| := by
  by_cases z : P.natDegree=0
  · obtain ⟨N,w⟩ := exists_nat_gt (P.coeff 0)
    refine ⟨1,by decide,N,?_⟩
    intro q r l _ _ x v
    rw [eq_C_of_natDegree_eq_zero z,eval_C] at v
    exact ((w.trans_le (by exact_mod_cast l : (N:ℚ)≤ q)).ne v).elim
  obtain ⟨b,c,t⟩ := SigmaAvocet.divisor (Nat.pos_of_ne_zero z)
  obtain ⟨e,g,K,u⟩ := on_ray he j h c
  obtain ⟨d,y,M,v⟩ := on_ray he j h (neg_ne_zero.mpr c)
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

#print axioms bound
#print axioms apart
#print axioms on_ray
#print axioms separated
end
end SigmaDove
