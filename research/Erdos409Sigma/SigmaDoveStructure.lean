import SigmaGodwitAll

/-! A global fourth-divisibility condition and four discriminant obstructions for a cubic coordinate. -/

/- A polynomial with a simple zero cannot become a square after multiplying by a nonzero square. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma obstruction (r : R≠0) (p : P.IsRoot x) (q : ¬(derivative P).IsRoot x) :
    F^2≠R^2*P := by
  have s : P≠0 := by
    intro e
    exact q (by simp [e])
  have t : rootMultiplicity x (derivative P)=0 := by
    by_cases u : derivative P=0
    · simp [u]
    exact Nat.eq_zero_of_not_pos (mt (rootMultiplicity_pos u).mp q)
  have a := rootMultiplicity_sub_one_le_derivative_rootMultiplicity P x
  have b := (rootMultiplicity_pos s).mpr p
  intro e
  rw [sq,sq] at e
  have u := mul_ne_zero r r
  have v := mul_ne_zero u s
  have w : F*F≠0 := e.symm ▸ v
  have h := congrArg (rootMultiplicity x) e
  rw [rootMultiplicity_mul w,rootMultiplicity_mul v,rootMultiplicity_mul u] at h
  omega

lemma diamond (a b : ℂ) (d : a^2-4*b≠0) (r : R≠0) :
    F^2≠R^2*(X^2+C a*X+C b) := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-4*b) (by decide : 0<2)
  refine obstruction (x:=(u-a)/2) r ?_ ?_
  · simp [IsRoot]
    linear_combination h/4
  · simp [IsRoot,derivative_sq]
    intro e
    apply d
    rw [←h,show u=0 by linear_combination e]
    norm_num

#print axioms obstruction
#print axioms diamond
end
end SigmaDove

/- Two quadratic discriminants obstruct square roots of the first model in the fraction field. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma trace_sq (h : Quad) : tr h^2=tr (h^2)+2*nm h := by
  simp [tr,nm,QuadraticAlgebra.norm_def,sq]
  ring

lemma hold_norm (P : ℂ[X]) : nm (hold P)=P^2 := by
  simp [nm,hold,QuadraticAlgebra.norm_def,sq]

lemma trace_scale (P : ℂ[X]) (h : Quad) : tr (hold P*h)=P*tr h := by
  simp [tr,hold]
  ring

lemma slope_ne : (2*X+1:ℂ[X])≠0 := by
  intro e
  simpa using congrArg (eval (0:ℂ)) e

lemma no_low (p : P≠0) : h^2≠hold (P^2)*low := by
  intro t
  have v : nm h^2=(P^2*(lin^2*(X^2+1)))^2 := by
    rw [←nm_pow,t,nm_mul,hold_norm,low_nm]
    ring
  have w := trace_sq h
  rw [t,trace_scale] at w
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp v with f|f
  · apply diamond (F:=tr h) 1 1 (by norm_num) (mul_ne_zero p slope_ne)
    rw [w,f]
    simp [lin,tr,low,cyc]
    ring
  · apply diamond (F:=tr h) (-3) (-3) (by norm_num) p
    rw [w,f]
    have e : C (3:ℂ)=(3:ℂ[X]) := by
      rw [show (3:ℂ)=1+1+1 by norm_num,map_add,map_add,map_one]
      norm_num
    simp [lin,tr,low,cyc,e]
    ring

#print axioms trace_sq
#print axioms hold_norm
#print axioms trace_scale
#print axioms slope_ne
#print axioms no_low
end
end SigmaDove

/- Exact equality up to scalar from the vanishing determinant of the two coordinates. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma scale_cancel (p : P≠0) (e : h*hold P=g*hold P) : h=g := by
  apply QuadraticAlgebra.ext
  · apply mul_right_cancel₀ p
    simpa [hold] using congrArg QuadraticAlgebra.re e
  · apply mul_right_cancel₀ p
    simpa [hold] using congrArg QuadraticAlgebra.im e

lemma scalar_eq (q : (h*star g).im=0) (u : nm g≠0)
    (r : nm h=C x^2*nm g) (v : x≠0) :
    ∃ y : ℂ,y≠0 ∧ h=hold (C y)*g := by
  let T := (h*star g).re
  have e : h*star g=hold T := by
    apply QuadraticAlgebra.ext
    · exact rfl
    · exact q
  have t : T^2=(C x*nm g)^2 := by
    rw [←hold_norm,←e,nm_mul,r,show nm (star g)=nm g from QuadraticAlgebra.norm_star _]
    ring
  have f : ∃ y : ℂ,y≠0 ∧ T=C y*nm g := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp t with a|a
    · exact ⟨x,v,a⟩
    · exact ⟨-x,neg_ne_zero.mpr v,by rw [map_neg,neg_mul,a]⟩
  obtain ⟨y,b,d⟩ := f
  refine ⟨y,b,scale_cancel u ?_⟩
  rw [d,map_mul] at e
  rw [←mul_conj]
  calc
    h*(g*star g) = h*star g*g := by ring
    _ = hold (C y)*g*(g*star g) := by rw [e,←mul_conj];ring

lemma zero_cross (p : Peak h 2 d a b) (q : Peak g 3 d 1 e)
    (l : nm g ∣ h.im*g.re-h.re*g.im) : (h*star g).im=0 := by
  obtain ⟨i,j⟩ := (q.norm (by decide)).nz (by norm_num)
  rw [cross]
  have s : Cut 1 (h.im*g.re-h.re*g.im) ((↑(d+d):ℤ)-1) :=
    ((p.2.unscale.mul q.1.cut).up (by omega)).sub
    ((p.1.cut.mul q.2.unscale).up (by omega))
  by_contra k
  have a' := s.degree k
  have w := natDegree_le_of_dvd l k
  omega

#print axioms scale_cancel
#print axioms scalar_eq
#print axioms zero_cross
end
end SigmaDove

/- The two exponents must have the same parity. Otherwise multiplication by low produces a square. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma extra_low (a : ¬2∣j+k) : ∃ v : Quad,comp j k*low=v^2 := by
  rcases Nat.even_or_odd j with ⟨r,b⟩|⟨r,b⟩ <;>
    rcases Nat.even_or_odd k with ⟨s,d⟩|⟨s,d⟩
  · omega
  · refine ⟨low^r*high^s*cube,?_⟩
    rw [SigmaGodwit.comp,b,d,show r+r=2*r by omega,pow_add high _ 1,pow_one,
      mul_pow,mul_pow,←low_high,pow_mul,pow_mul]
    ring
  · refine ⟨low^r*high^s*low,?_⟩
    rw [SigmaGodwit.comp,b,d,show s+s=2*s by omega,pow_add low _ 1,pow_one,
      mul_pow,mul_pow,pow_mul,pow_mul]
    ring
  · omega

lemma low_nz : nm low≠0 := (low_peak.norm (by decide)).nz (by norm_num) |>.1

theorem parity (r : x≠0) (e : h^2=hold (C x)*comp j k) : 2∣j+k := by
  by_contra v
  obtain ⟨g,d⟩ := extra_low v
  have u : nm (comp j k)≠0 :=
    ((at_three j k).norm (by decide)).nz (by norm_num) |>.1
  have z : nm g≠0 := by
    have m := mul_ne_zero u low_nz
    rw [←nm_mul,d,nm_pow] at m
    exact fun a => m (by rw [a];norm_num)
  obtain ⟨y,t⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0<2)
  have s : y≠0 := fun a => r (by rw [←t,a];norm_num)
  apply no_low (h:=h*star g*low) (mul_ne_zero (C_ne_zero.mpr s) z)
  calc
    (h*star g*low)^2 = h^2*low*star g^2*low := by ring
    _ = hold (C x)*(g*star g)^2*low := by rw [e,mul_assoc (hold _) (comp _ _),d,mul_pow];ring
    _ = hold ((C y*nm g)^2)*low := by rw [mul_conj,←map_pow,←map_mul,mul_pow (C y),←map_pow,t]

#print axioms extra_low
#print axioms low_nz
#print axioms parity
end
end SigmaDove

/- The determinant on the curve has the specified square as a global identity. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

theorem model (p : 0< P.natDegree) (l : P.natDegree< R.natDegree)
    (t : Touch P R) (z : P.natDegree+R.natDegree=2*(j+k)) (u : x≠0)
    (f : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k) :
    4∣P.natDegree+R.natDegree ∧
      ∃ y : ℂ,y≠0 ∧ (implicit P R)^2=hold (C y)*comp j k := by
  obtain ⟨a,w⟩ := silence p l.le
    (by omega : 2*P.natDegree< P.natDegree+R.natDegree) z
  have q := at_three j k
  have b := zero_cross w q (comparison p t f)
  have r := ((q.norm (by decide)).nz (by norm_num)).1
  obtain ⟨y,k',m⟩ := scalar_eq b r (norm_square f) u
  have n := parity k' m
  exact ⟨by omega,y,k',m⟩

#print axioms model
end
end SigmaDove

/- On one of the two half lattices there are arbitrarily late good samples. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg Top Tame)
variable {P R F G A B : ℚ[X]} {a b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma samples (l : 0< P.natDegree) (w : Large P R) :
    ∃ b : ℚ,b≠0 ∧ Many (dilate b P) (dilate b R) := by
  by_contra! f
  obtain ⟨b,c,e⟩ := SigmaAvocet.divisor (P:=P) l
  have h := f b c
  have g := f (-b) (neg_ne_zero.mpr c)
  unfold Many at h g
  push Not at h g
  obtain ⟨M,h⟩ := h
  obtain ⟨N,g⟩ := g
  obtain ⟨K,u⟩ := SigmaAvocet.onward P b M
  obtain ⟨L,v⟩ := SigmaAvocet.onward P (-b) N
  obtain ⟨q,r,t,_,s,x,y,z⟩ := w (K+L)
  obtain ⟨n,rfl⟩ := e x q y
  rcases le_total 0 n with hn|hn
  · rw [← Int.toNat_of_nonneg hn,Int.cast_natCast] at y z
    exact h _ (u q (by omega) _ y) q r s (by rwa [dilate_eval]) (by rwa [dilate_eval])
  have a : b*(n:ℚ)= -b*(-n).toNat := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul_neg]
  rw [a] at y z
  exact g _ (v q (by omega) _ y) q r s (by rwa [dilate_eval]) (by rwa [dilate_eval])

lemma sum_four (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P m a) (r : Top R n b) (l : m< n) : 4∣m+n := by
  obtain ⟨j,k,h,h0,v,g,f⟩ := norm_data w y p r l
  have dp := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans p.deg
  have dr := (natDegree_map_eq_of_injective (RingHom.injective ι) R).trans r.deg
  have mp := p.hi
  have c := model (by omega) (by omega) (lift_touch y) (by omega) h0 f
  rw [dp,dr] at c
  exact c.1

#print axioms samples
#print axioms sum_four
end
end SigmaDove

/- All admissible degrees lie in complementary residue classes modulo four. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg Top Tame)
variable {P R F G A B : ℚ[X]} {a b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma side (he : Escape) (w : Large P R) (l : P.natDegree< R.natDegree) :
    4∣P.natDegree+R.natDegree := by
  have a := SigmaAvocet.nonlinear he w
  obtain ⟨b,c,e⟩ := samples (by omega) w
  have u := dilate_deg (P:=P) c
  have v := dilate_deg (P:=R) c
  have p := SigmaAvocet.rise e (by omega)
  have r := SigmaAvocet.rise (SigmaAvocet.switch e) (by omega)
  have d := sum_four (SigmaAvocet.typed he e) (torsion he e) p r (by omega)
  rwa [u,v] at d

theorem sum (he : Escape) (w : Large P R) : 4∣P.natDegree+R.natDegree := by
  have a := SigmaAvocet.restricted he w
  rcases lt_or_gt_of_ne a.2.2.1.1 with l|l
  · exact side he w l
  rw [add_comm]
  exact side he (SigmaAvocet.other w) l

#print axioms side
#print axioms sum
end
end SigmaDove

/- There are no zero divisors in the quadratic algebra of the projection. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma branch (p : P≠0) : F^2≠P^2*(cyc*(cyc-4*lin)) := by
  obtain ⟨u,t⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (by decide : 0<2)
  let r := (u-1)/2
  have a : cyc.eval r=0 := by
    simp [cyc,r]
    linear_combination t/4
  have b : lin.eval r≠0 := by
    simp [lin,r]
    intro e
    have h : u= -1 := by linear_combination 2*e
    rw [h] at t
    norm_num at t
  have c : (derivative cyc).eval r≠0 := by
    simp [cyc,r,derivative_sq]
    intro e
    have h : u=0 := by linear_combination e
    rw [h] at t
    norm_num at t
  apply obstruction (x:=r) p
  · simp [IsRoot,a]
  simp [IsRoot,derivative_mul,a,b,c]

lemma norm_zero (q : nm h=0) : h=0 := by
  have f : tr h^2=h.im^2*(cyc*(cyc-4*lin)) := by
    rw [nm,QuadraticAlgebra.norm_def] at q
    unfold tr
    linear_combination 4*q
  have t : h.im=0 := by
    by_contra p
    exact branch p f
  have u : h.re=0 := by
    simpa [nm,QuadraticAlgebra.norm_def,t] using q
  exact QuadraticAlgebra.ext u t

lemma quad_zero (p : h*g=0) : h=0 ∨ g=0 := by
  have q : nm h*nm g=0 := by rw [←nm_mul,p];simp [nm,QuadraticAlgebra.norm_def]
  exact (mul_eq_zero.mp q).imp norm_zero norm_zero

lemma quad_sign (p : h^2=g^2) : h=g ∨ h= -g := by
  have q : (h-g)*(h+g)=0 := by rw [mul_comm,←sq_sub_sq,p,sub_self]
  exact (quad_zero q).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

#print axioms branch
#print axioms norm_zero
#print axioms quad_zero
#print axioms quad_sign
end
end SigmaDove

/- The conjugate point at abscissa minus one fixes the scalar and the sign. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma eval_all (e : ∀ x y : ℂ,∀ b : Sheet x y,atPt b h=atPt b g) : h=g := by
  apply sub_eq_zero.mp
  apply norm_zero
  apply Polynomial.funext
  intro x
  obtain ⟨y,v⟩ := any_sheet x
  rw [eval_zero,at_nm v,map_sub,e _ _ v,sub_self,zero_mul]

lemma corner : Sheet (-1) (-1) := by norm_num [Sheet,lin,cyc]

lemma corner_value (p : 0< P.natDegree) (R : ℂ[X]) :
    atPt corner (implicit P R)=P.leadingCoeff^R.natDegree := by
  rw [view corner p]
  simp [lin]

lemma exact_model (p : 0< P.natDegree) (l : P.natDegree< R.natDegree)
    (t : Touch P R) (z : P.natDegree+R.natDegree=2*(j+k)) (u : x≠0)
    (f : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k)
    (d : h^2=comp j k) (c : atPt corner h=1) :
    implicit P R=base (P.leadingCoeff^R.natDegree)*h := by
  obtain ⟨_,y,_,a⟩ := model p l t z u f
  have b := congrArg (atPt corner) a
  rw [map_pow,corner_value p,map_mul,at_hold,eval_C,←d,map_pow,c,one_pow,mul_one] at b
  have e : implicit P R^2=(base (P.leadingCoeff^R.natDegree)*h)^2 := by
    rw [a,mul_pow,d,←b,base,RingHom.comp_apply,map_pow,map_pow]
  rcases quad_sign e with e|e
  · exact e
  have v := congrArg (atPt corner) e
  rw [corner_value p,map_neg,map_mul,c,mul_one,base,RingHom.comp_apply,at_hold,eval_C] at v
  have w := pow_ne_zero R.natDegree (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt p))
  exact (w (by linear_combination v/2)).elim

#print axioms eval_all
#print axioms corner
#print axioms corner_value
#print axioms exact_model
end
end SigmaDove

/- Coefficients of the characteristic polynomial of a quadratic expression in a depressed cubic. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {K : Type} [CommRing K]

def second (p u w : K) := 2*p*u-3*w
def first (p q u v w : K) :=
  p^2*u^2-3*q*u*v+p*v^2-4*p*u*w+3*w^2
def last (p q u v w : K) :=
  -(q*(v^3+p*u^2*v+q*u^3)+w*(p^2*u^2-3*q*u*v+p*v^2)-2*p*u*w^2+w^3)
def disc (b c d : K) := b^2*c^2-4*c^3-4*b^3*d-27*d^2+18*b*c*d
def expr (u v w t : K) := u*t^2+v*t+w

theorem delta (p q u v w : K) :
    disc (second p u w) (first p q u v w) (last p q u v w) =
      (-4*p^3-27*q^2)*(v^3+p*u^2*v-q*u^3)^2 := by
  unfold disc second first last
  ring

theorem annihilate (p q u v w t : K) (e : t^3+p*t=q) :
    let r := expr u v w t
    r^3+second p u w*r^2+first p q u v w*r+last p q u v w=0 := by
  unfold expr second first last
  rw [←e]
  ring

lemma triple {p q r s t : K} (u v w : K) (b : r+s+t=0) (c : r*s+s*t+t*r=p)
    (d : r*s*t=q) :
    -(expr u v w r+expr u v w s+expr u v w t)=second p u w ∧
    expr u v w r*expr u v w s+expr u v w s*expr u v w t+expr u v w t*expr u v w r=
      first p q u v w ∧
    -(expr u v w r*expr u v w s*expr u v w t)=last p q u v w := by
  rw [←c,←d,eq_neg_of_add_eq_zero_right b]
  unfold expr second first last
  exact ⟨by ring,by ring,by ring⟩

lemma multiply_three {p q r s t : K} (u v w a y : K) (b : r+s+t=0)
    (c : r*s+s*t+t*r=p) (d : r*s*t=q) :
    (a*expr u v w r-y)*(a*expr u v w s-y)*(a*expr u v w t-y)=
      -(y^3+a*second p u w*y^2+a^2*first p q u v w*y+a^3*last p q u v w) := by
  obtain ⟨f,g,h⟩ := triple u v w b c d
  rw [←f,←g,←h]
  ring

#print axioms second
#print axioms first
#print axioms last
#print axioms disc
#print axioms expr
#print axioms delta
#print axioms annihilate
#print axioms triple
#print axioms multiply_three
end
end SigmaDove

/- Write a cubic with rational coefficients in depressed form. -/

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

def centre (P : ℚ[X]) (α d p e : ℚ) :=
  α≠0 ∧ P=C α*((X-C d)^3+C p*(X-C d))+C e

lemma centre_of (m : P.natDegree=3) : ∃ α d p e : ℚ,centre P α d p e := by
  let a := P.coeff 3
  let b := P.coeff 2
  let c := P.coeff 1
  let f := P.coeff 0
  have ha : a≠0 := by
    change P.coeff 3≠0
    rw [←m]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0<P.natDegree))
  let r := -b/(3*a)
  let u := c/a-3*r^2
  let v := f+a*(r^3+u*r)
  have h : P=C f+C c*X+C b*X^2+C a*X^3 := by
    have t := P.as_sum_range_C_mul_X_pow
    rw [m] at t
    simpa [a,b,c,f,Finset.sum_range_succ] using t
  have s : b= -(a*r+a*r+a*r) := by dsimp [r];field_simp;ring
  have l : c=a*(u+(r^2+r^2+r^2)) := by dsimp [u];field_simp;ring
  have q : f=v-a*(r^3+u*r) := by dsimp [v];ring
  refine ⟨a,r,u,v,ha,?_⟩
  rw [h,q,l,s]
  simp only [map_sub,map_add,map_mul,map_pow,map_neg]
  ring

def fibre (α e : ℚ) := C α⁻¹*(X-C e)

lemma centre.id (h : centre P α d p e) :
    (X-C d)^3+C p*(X-C d)=(fibre α e).comp P := by
  rw [fibre,mul_comp,sub_comp,X_comp,C_comp,C_comp,h.2,add_sub_cancel_right,←mul_assoc,
    ←map_mul,inv_mul_cancel₀ h.1,map_one,one_mul]

#print axioms centre
#print axioms centre_of
#print axioms fibre
#print axioms centre.id
end
end SigmaDove

/- Every polynomial of degree at most three k plus two has a bounded representation in a cubic basis. -/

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

lemma rem_two (S : ℚ[X]) (l : S.natDegree<3) (d : ℚ) :
    ∃ u v w : ℚ,S=expr (C u) (C v) (C w) (X-C d) := by
  let u := S.coeff 2
  let v := S.coeff 1
  let w := S.coeff 0
  have h : S=C w+C v*X+C u*X^2 := by
    simpa [w,u,v,Finset.sum_range_succ] using S.as_sum_range_C_mul_X_pow' l
  refine ⟨u,v+(u*d+u*d),w+v*d+u*d^2,?_⟩
  rw [h,expr]
  simp only [map_add,map_mul,map_pow]
  ring

def represents (P S : ℚ[X]) (d : ℚ) (U V W : ℚ[X]) :=
  S=expr (U.comp P) (V.comp P) (W.comp P) (X-C d)

lemma represent (m : P.natDegree=3) (d : ℚ) (s : S.natDegree≤3*k+2) :
    ∃ U V W : ℚ[X],U.natDegree≤ k ∧ V.natDegree≤ k ∧ W.natDegree≤ k ∧
      represents P S d U V W := by
  induction k generalizing S with
  | zero =>
    obtain ⟨u,v,w,h⟩ := rem_two S (by omega) d
    exact ⟨C u,C v,C w,by simp,by simp,by simp,by simpa [represents] using h⟩
  | succ k ih =>
    have l : (S%P).natDegree<3 :=
      (natDegree_mod_lt S (by omega : P.natDegree≠0)).trans_eq m
    have b : (S/P).natDegree≤3*k+2 := by
      by_cases z : S/P=0
      · simp [z]
      have f := natDegree_sub_le S (S%P)
      rw [EuclideanDomain.mod_eq_sub_mul_div,sub_sub_cancel,
        natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0< P.natDegree)) z] at f
      rw [←EuclideanDomain.mod_eq_sub_mul_div] at f
      omega
    obtain ⟨U,V,W,r,t,y,i⟩ := ih b
    obtain ⟨u,v,w,h⟩ := rem_two _ l d
    have a (F : ℚ[X]) (c : ℚ) (v : F.natDegree≤ k) : (X*F+C c).natDegree≤ k+1 := by
      rw [natDegree_add_C]
      exact (natDegree_mul_le ..).trans (by rw [natDegree_X];omega)
    refine ⟨X*U+C u,X*V+C v,X*W+C w,a U u r,a V v t,a W w y,?_⟩
    unfold represents at *
    rw [←EuclideanDomain.div_add_mod S P,h,i]
    simp only [expr,add_comp,mul_comp,X_comp,C_comp]
    ring

#print axioms rem_two
#print axioms represents
#print axioms represent
end
end SigmaDove

/- The depressed cubic identities in each complex fibre, retaining multiplicities. -/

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

lemma viete {r s t a b : ℂ} (h : ∀ u : ℂ,u^3+a*u-b=(u-r)*(u-s)*(u-t)) :
    r+s+t=0 ∧ r*s+s*t+t*r=a ∧ r*s*t=b := by
  refine ⟨?_,?_,?_⟩
  · linear_combination h 1/2 + h (-1)/2 - h 0
  · linear_combination h (-1)/2 - h 1/2
  · linear_combination h 0

lemma centre.lc (s : centre P α d p e) (m : P.natDegree=3) : P.leadingCoeff=α := by
  rw [leadingCoeff,m,s.2]
  rw [show C α*((X-C d)^3+C p*(X-C d))+C e=
      C α*X^3-C (α*(d+d+d))*X^2+C (α*(d^2+d^2+d^2+p))*X+
      C (e-α*(d^3+p*d)) by simp only [map_add,map_sub,map_mul,map_pow];ring]
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C]
  norm_num

lemma fibre_three (s : centre P α d p e) (m : P.natDegree=3) (x : ℂ) :
    ∃ l r t : ℂ,((P.map ι)-C x).roots={l,r,t} ∧
      let l' := l-ι d
      let r' := r-ι d
      let t' := t-ι d
      l'+r'+t'=0 ∧ l'*r'+r'*t'+t'*l'=ι p ∧ l'*r'*t'=adjust x (fibre α e) := by
  have g := IsAlgClosed.splits ((P.map ι)-C x)
  have j := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans m
  obtain ⟨l,r,t,q⟩ := Multiset.card_eq_three.mp
    (g.natDegree_eq_card_roots.symm.trans (by rw [natDegree_sub_C,j]))
  have h := g.eq_prod_roots
  rw [lc_left (by omega),leadingCoeff_map_of_injective (RingHom.injective ι),s.lc m,q] at h
  refine ⟨l,r,t,q,viete ?_⟩
  intro u
  have a := congrArg (eval (u+ι d)) h
  rw [s.2] at a
  simp [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub] at a
  have z : (α:ℂ)≠0 := by exact_mod_cast s.1
  simp [adjusted,fibre]
  field_simp
  linear_combination a

#print axioms viete
#print axioms centre.lc
#print axioms fibre_three
end
end SigmaDove

/- Keep the rational polynomial coordinates and the formal ordinate separate. -/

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

def inc : ℚ[X] →+* Quad := hold.comp (mapRingHom ι)

def offset (T : ℚ[X]) := root-hold lin*inc T

def package (T B F G : ℚ[X]) :=
  offset T^3+hold lin*inc B*offset T^2+hold lin^2*inc F*offset T+hold lin^3*inc G

lemma at_inc (b : Sheet x y) (F : ℚ[X]) : atPt b (inc F)=adjust x F := by
  rw [inc,RingHom.comp_apply,at_hold];rfl

lemma at_adjust (x : ℂ) (r : ℚ) : adjust x (C r)=ι r := by
  rw [adjusted,map_C,eval_C]

lemma at_pack (b : Sheet x y) (T B F G : ℚ[X]) :
    atPt b (package T B F G)=
    let a := lin.eval x
    let r := y-a*adjust x T
    r^3+a*adjust x B*r^2+a^2*adjust x F*r+a^3*adjust x G := by
  simp only [package,offset,map_add,map_sub,map_mul,map_pow,at_root,at_hold,at_inc]

lemma at_event (j : represents P (R-T.comp P) d U V W)
    (v : z∈(P.map ι-C x).roots) (y : ℂ) :
    lin.eval x*(R.map ι).eval z-y=
    lin.eval x*expr (adjust x U) (adjust x V) (adjust x W) (z-ι d)-
      (y-lin.eval x*adjust x T) := by
  have h := isRoot_of_mem_roots v
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at h
  unfold represents at j
  have a := congrArg (adjust z) j
  simp only [expr,map_sub,map_mul,map_pow,map_add,adjusted,map_comp,map_X,map_C,eval_X,
    eval_C,eval_comp,h] at a
  simp only [expr,adjusted]
  linear_combination lin.eval x*a

#print axioms inc
#print axioms offset
#print axioms package
#print axioms at_inc
#print axioms at_adjust
#print axioms at_pack
#print axioms at_event
end
end SigmaDove

/- Compute the restriction of the normalised cubic resultant on the quadratic curve. -/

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

lemma compute (m : P.natDegree=3) (s : centre P α d p e)
    (j : represents P (R-T.comp P) d U V W) :
    implicit (P.map ι) (R.map ι)=base ((P.map ι).leadingCoeff^(R.map ι).natDegree)*
      (-package T (second (C p) U W) (first (C p) (fibre α e) U V W)
        (last (C p) (fibre α e) U V W)) := by
  have h := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans m
  apply eval_all
  intro x y b
  obtain ⟨l,r,t,q,f,g,i⟩ := fibre_three s m x
  rw [view b (by omega),map_mul,map_neg,at_pack,base,RingHom.comp_apply,at_hold,eval_C]
  apply congrArg ((P.map ι).leadingCoeff^(R.map ι).natDegree * ·)
  rw [q]
  simp only [Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.map_singleton,Multiset.prod_singleton]
  rw [at_event j (x:=x) (z:=l) (by rw [q];simp),at_event j (x:=x) (z:=r) (by rw [q];simp),
    at_event j (x:=x) (z:=t) (by rw [q];simp),←mul_assoc]
  simp only [second,first,last,map_sub,map_mul,map_add,map_pow,map_neg,map_ofNat,at_adjust]
  exact multiply_three _ _ _ _ _ f g i

lemma matched (m : P.natDegree=3) (s : centre P α d p e)
    (j : represents P (R-T.comp P) d U V W) {h : Quad}
    (f : implicit (P.map ι) (R.map ι)=base ((P.map ι).leadingCoeff^(R.map ι).natDegree)*h) :
    package T (second (C p) U W) (first (C p) (fibre α e) U V W)
      (last (C p) (fibre α e) U V W)= -h := by
  have a := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans m
  have b := pow_ne_zero (R.map ι).natDegree (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt (by omega : 0<(P.map ι).natDegree)))
  rw [compute m s j,base,RingHom.comp_apply,mul_comm,mul_comm _ h] at f
  exact (neg_eq_iff_eq_neg.mp (scale_cancel (C_ne_zero.mpr b) f))

#print axioms compute
#print axioms matched
end
end SigmaDove

/- Translation of the ordinate and its quadratic equation over the rationals. -/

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

def line : ℚ[X] := X+1
def phi : ℚ[X] := X^2+X+1
def along (T : ℚ[X]) := 2*line*T+phi
def across (T : ℚ[X]) := line*T^2+phi*(T+1)

lemma inc_line : inc line=hold lin := by
  change hold (line.map ι)=hold lin
  simp [line,lin]

lemma inc_phi : inc phi=hold cyc := by
  change hold (phi.map ι)=hold cyc
  simp [phi,cyc]

lemma inc_inj : Function.Injective inc := by
  intro F G t
  have u := congrArg QuadraticAlgebra.re t
  change F.map ι=G.map ι at u
  exact Polynomial.map_injective ι (RingHom.injective ι) u

lemma root_id : root^2= -(hold cyc*root) -hold lin*hold cyc := by
  apply QuadraticAlgebra.ext <;> simp [root,hold,sq]

lemma offset_id (T : ℚ[X]) :
    offset T^2= -(inc (along T)*offset T)-inc line*inc (across T) := by
  simp only [offset,along,across,map_pow,map_mul,map_add,map_one,map_ofNat,inc_line,inc_phi]
  linear_combination root_id

lemma unique_coeff (e : inc F*offset T+inc G=0) : F=0 ∧ G=0 := by
  have h := congrArg QuadraticAlgebra.im e
  have g : F.map ι=0 := by
    simpa [offset,inc,hold,root] using h
  have d := (Polynomial.map_eq_zero ι).mp g
  rw [d,map_zero,zero_mul,zero_add] at e
  exact ⟨d,inc_inj (e.trans (map_zero _).symm)⟩

#print axioms line
#print axioms phi
#print axioms along
#print axioms across
#print axioms inc_line
#print axioms inc_phi
#print axioms inc_inj
#print axioms root_id
#print axioms offset_id
#print axioms unique_coeff
end
end SigmaDove

/- Two monic cubics with the same restriction differ by a polynomial multiple of the quadratic equation. -/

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

lemma line_deg : line.natDegree=1 := by
  simpa only [line,map_one] using natDegree_X_add_C (1:ℚ)
lemma line_ne : line≠0 := ne_zero_of_natDegree_gt (by rw [line_deg];decide : 0<line.natDegree)

theorem freedom (u : package T B F G=package T B₀ F₀ G₀) :
    ∃ E : ℚ[X],B=B₀+line*E ∧ F=F₀+along T*E ∧ G=G₀+across T*E := by
  let L := B-B₀
  let M := F-F₀
  let N := G-G₀
  have h : inc (line*(line*M-L*along T))*offset T+
      inc (line^2*(line*N-L*across T))=0 := by
    unfold package at u
    simp only [L,M,N,map_mul,map_sub,map_pow,inc_line]
    rw [offset_id T] at u
    rw [inc_line] at u
    linear_combination u
  obtain ⟨i,j⟩ := unique_coeff h
  have a := sub_eq_zero.mp ((mul_eq_zero.mp i).resolve_left line_ne)
  have b := sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_left (pow_ne_zero _ line_ne))
  let E := M-L*(2*T+X)
  have q : L=line*E := by
    dsimp [E,line]
    unfold along line phi at a
    linear_combination -a
  have r : M=along T*E := by
    apply mul_left_cancel₀ line_ne
    rw [a,q];ring
  have t : N=across T*E := by
    apply mul_left_cancel₀ line_ne
    rw [b,q];ring
  exact ⟨E,by unfold L at q;linear_combination q,by unfold M at r;linear_combination r,
    by unfold N at t;linear_combination t⟩

lemma free_degree (u : package T B F G=package T B₀ F₀ G₀)
    (l : B.natDegree≤ k+1) (m : B₀.natDegree≤ k+1) :
    ∃ E : ℚ[X],E.natDegree≤ k ∧ B=B₀+line*E ∧ F=F₀+along T*E ∧ G=G₀+across T*E := by
  obtain ⟨E,a,b,c⟩ := freedom u
  refine ⟨E,?_,a,b,c⟩
  by_cases t : E=0
  · simp [t]
  have r := natDegree_sub_le B B₀
  rw [show B-B₀=line*E by rw [a];ring,natDegree_mul line_ne t,line_deg] at r
  omega

#print axioms line_deg
#print axioms line_ne
#print axioms freedom
#print axioms free_degree
end
end SigmaDove

/- Three representatives for the possible degree-five restrictions. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
local notation "ι" => algebraMap ℚ ℂ
variable {K : Type} [CommRing K]

def shift (a : K) := a*(a-1)
def coefficient (a x : K) := -2*a*x^3+(1-2*shift a)*x^2+
  (2*a-1-2*shift a)*x+1+2*shift a
def constant (a x : K) := -x^5+(1-2*a)*x^4-(1+2*shift a)*x^3+
  (2*shift a-1)*x+2*shift a

def five (a : ℚ) := package 0 (2*C a) (coefficient (C a) X) (constant (C a) X)

lemma inc_X : inc X=hold X := by
  change hold (X.map ι)=hold X
  rw [map_X]

lemma zero_pack (B F G : ℚ[X]) :
    package 0 B F G=⟨lin*cyc^2-lin^2*(B.map ι)*cyc+lin^3*(G.map ι),
      cyc^2-lin*cyc-lin*(B.map ι)*cyc+lin^2*(F.map ι)⟩ := by
  rw [package,offset,map_zero,mul_zero,sub_zero,pow_succ root 2,pow_succ (hold lin) 2]
  apply QuadraticAlgebra.ext <;> simp [root,hold,inc,sq] <;> ring

lemma first_five : five 0= -((-cube)^2) := by
  rw [five,zero_pack,neg_sq]
  apply QuadraticAlgebra.ext <;>
    simp only [sq cube,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
    simp [coefficient,constant,shift,cube,lin,cyc] <;> ring

lemma middle_five : five 1= -(low*(-cube)) := by
  rw [five,zero_pack,mul_neg,neg_neg]
  apply QuadraticAlgebra.ext <;>
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
    simp [coefficient,constant,shift,cube,low,lin,cyc] <;> ring

lemma last_five : five 2= -(low^2) := by
  rw [five,zero_pack,show C (2:ℚ)=(2:ℚ[X]) by rw [←one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
  apply QuadraticAlgebra.ext <;>
    simp only [sq low,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;>
    simp [coefficient,constant,shift,low,lin,cyc] <;> ring

#print axioms shift
#print axioms coefficient
#print axioms constant
#print axioms five
#print axioms inc_X
#print axioms zero_pack
#print axioms first_five
#print axioms middle_five
#print axioms last_five
end
end SigmaDove

/- Normalisation at the corner for each possible restriction of a cubic. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma low_one : atPt corner low=1 := by norm_num [at_def,low]
lemma cube_one : atPt corner (-cube)=1 := by rw [map_neg];norm_num [at_def,cube]

lemma signatures (a : 2≤ j) (e : j+k=4) :
    ∃ h : Quad,h^2=comp j k ∧ atPt corner h=1 ∧
      (five 0= -h ∨ five 1= -h ∨ five 2= -h) := by
  rcases (by omega : j=2 ∧ k=2 ∨ j=3 ∧ k=1 ∨ j=4 ∧ k=0) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨(-cube)^2,by rw [comp_eq,neg_sq,←pow_mul],by rw [map_pow,cube_one,one_pow],
      Or.inl first_five⟩
  · refine ⟨low*(-cube),?_,by rw [map_mul,low_one,cube_one,one_mul],Or.inr (Or.inl middle_five)⟩
    rw [SigmaGodwit.comp,mul_pow,neg_sq,←low_high]
    ring
  · exact ⟨low^2,by rw [SigmaGodwit.comp,pow_zero,mul_one,←pow_mul],
      by rw [map_pow,low_one,one_pow],Or.inr (Or.inr last_five)⟩

lemma id_cube : offset (X^3)=cube := by
  rw [offset,map_pow,inc_X,←map_pow,←map_mul]
  apply QuadraticAlgebra.ext
  · change 0-lin*X^3= -(X^4+X^3)
    unfold lin
    ring
  · change (1:ℂ[X])-0=1
    simp

lemma nine : package (X^3) 0 0 0= -((-cube)^3) := by
  rw [package,id_cube,map_zero]
  ring

lemma centre_nine : ((-cube)^3)^2=comp 3 3 := by
  rw [comp_eq,←pow_mul]; ring

#print axioms low_one
#print axioms cube_one
#print axioms signatures
#print axioms id_cube
#print axioms nine
#print axioms centre_nine
end
end SigmaDove

/- A discriminant with at most two odd factors counted with degrees, stable under square cancellation. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {K : Type} [Field K] {H Q W V U : K[X]}

def Thin (H : K[X]) := ∃ Q W : K[X], Q.natDegree≤2 ∧ H=Q*W^2

lemma thin_zero : Thin (0:K[X]) := ⟨0,0,by simp,by simp⟩

lemma descent (u : U≠0) (e : U^2*H=Q*W^2) (l : Q.natDegree≤2) : Thin H := by
  let g := GCDMonoid.gcd W U
  let A := U/g
  let B := W/g
  have c : IsCoprime A B := (isCoprime_div_gcd_div_gcd u).symm
  have gz : g≠0 := ne_zero_of_dvd_ne_zero u (gcd_dvd_right W U)
  have a : g*A=U := EuclideanDomain.mul_div_cancel' gz (gcd_dvd_right W U)
  have b : g*B=W := EuclideanDomain.mul_div_cancel' gz (gcd_dvd_left W U)
  have j := mul_ne_zero_iff.mp (show g*A≠0 by rwa [a])
  have f : A^2*H=Q*B^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 j.1)
    rw [←a,←b,mul_pow,mul_pow] at e
    linear_combination e
  have d : A^2∣Q := c.pow.dvd_of_dvd_mul_right (f ▸ dvd_mul_right _ _ : A^2∣Q*B^2)
  obtain ⟨T,t⟩ := d
  refine ⟨T,B,?_,?_⟩
  · by_cases z : T=0
    · simp [z]
    rw [t,natDegree_mul (pow_ne_zero 2 j.2) z] at l
    omega
  · apply mul_left_cancel₀ (pow_ne_zero 2 j.2)
    rw [f,t,mul_assoc]

lemma Thin.cancel (e : Thin (U^2*H)) (u : U≠0) : Thin H := by
  obtain ⟨Q,W,l,e⟩ := e
  exact descent u e l

#print axioms Thin
#print axioms thin_zero
#print axioms descent
#print axioms Thin.cancel
end
end SigmaDove

/- Homogeneous discriminant tests, suitable for reduction at any prime. -/

namespace SigmaDove
noncomputable section
open SigmaGodwit
open Polynomial
open scoped Classical
variable {K : Type} [CommRing K]

def factorU (x : K) := x^2+x+1
def psi (x : K) := (x+1)*(x^3)^2+factorU x*(x^3+1)
def beta (x : K) := 2*(x+1)*x^3+factorU x
def linear9 (x : K) := 18*(x+1)*beta x*psi x-4*beta x^3
def square9 (x : K) := (x+1)^2*beta x^2-4*(x+1)^3*psi x
def test9 (v d x : K) := -27*d^2*psi x^2+d*v*linear9 x+v^2*square9 x

def quartic (d b c e : K) := b^2*c^2-4*d*c^3-4*b^3*e-27*d^2*e^2+18*d*b*c*e
def test5 (a b d x : K) := quartic d (2*a*d+(x+1)*b)
  (coefficient a x*d+factorU x*b) (constant a x*d+factorU x*b)

lemma nine_delta (v x : K) :
    disc ((x+1)*v) (beta x*v) (psi x*v)=v^2*test9 v 1 x := by
  unfold disc test9 linear9 square9
  ring

lemma five_delta (a b x : K) : disc (2*a+(x+1)*b)
    (coefficient a x+factorU x*b) (constant a x+factorU x*b)=test5 a b 1 x := by
  unfold test5 disc quartic
  ring

lemma nine_scale (w v d x : K) (e : w*d=v) : test9 v d x=d^2*test9 w 1 x := by
  unfold test9
  rw [←e]
  ring

lemma five_scale (a w v d x : K) (e : w*d=v) : test5 a v d x=d^4*test5 a w 1 x := by
  unfold test5 quartic
  rw [←e]
  ring

#print axioms factorU
#print axioms psi
#print axioms beta
#print axioms linear9
#print axioms square9
#print axioms test9
#print axioms quartic
#print axioms test5
#print axioms nine_delta
#print axioms five_delta
#print axioms nine_scale
#print axioms five_scale
end
end SigmaDove

/- Transfer the square factor from the cubic discriminant. A zero characteristic polynomial forces the original function to vanish. -/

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

lemma affine_fibre (α e : ℚ) : (fibre α e).natDegree≤1 := by
  unfold fibre
  exact (natDegree_C_mul_le ..).trans (by simp)

lemma degree_second (l : U.natDegree≤ k) (m : W.natDegree≤ k) (p : ℚ) :
    (second (C p) U W).natDegree≤ k := by
  apply (natDegree_sub_le ..).trans
  apply max_le
  · apply (natDegree_mul_le ..).trans
    have z : (2*C p).natDegree≤(2:ℚ[X]).natDegree+(C p).natDegree := natDegree_mul_le
    simp at z
    omega
  · apply (natDegree_mul_le ..).trans
    simpa using m

lemma thin_of (p α e : ℚ) (U V W : ℚ[X]) :
    Thin (disc (second (C p) U W) (first (C p) (fibre α e) U V W)
      (last (C p) (fibre α e) U V W)) := by
  rw [delta]
  refine ⟨_,_,?_,rfl⟩
  apply (natDegree_sub_le ..).trans
  apply max_le
  · apply (natDegree_mul_le ..).trans
    simp
  · apply (natDegree_mul_le ..).trans
    rw [natDegree_pow]
    have := affine_fibre α e
    simpa using (show 2*(fibre α e).natDegree≤2 by omega)

lemma vanish_value (s : centre P α d p e) (v : represents P S d U V W)
    (i : second (C p) U W=0) (j : first (C p) (fibre α e) U V W=0)
    (k : last (C p) (fibre α e) U V W=0) : S=0 := by
  have t := annihilate _ _ (U.comp P) (V.comp P) (W.comp P) _ s.id
  have a := congrArg (fun Q : ℚ[X] => Q.comp P) i
  have b := congrArg (fun Q : ℚ[X] => Q.comp P) j
  have c := congrArg (fun Q : ℚ[X] => Q.comp P) k
  simp only [second,first,last,add_comp,mul_comp,neg_comp,sub_comp,pow_comp,C_comp,
    ofNat_comp,zero_comp,Nat.cast_ofNat] at a b c
  unfold second first last at t
  dsimp only at t
  rw [a,b,c] at t
  unfold represents at v
  rw [v]
  simpa using t

#print axioms affine_fibre
#print axioms degree_second
#print axioms thin_of
#print axioms vanish_value
end
end SigmaDove

/- Discriminant restrictions for the degree-five and degree-nine models. -/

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

lemma restrict_five (m : P.natDegree=3) (r : R.natDegree=5)
    (y : implicit (P.map ι) (R.map ι)=
      base ((P.map ι).leadingCoeff^(R.map ι).natDegree)*(-five a)) :
    ∃ b : ℚ, Thin (test5 (C a) (C b) 1 X) := by
  obtain ⟨α,d,p,e,s⟩ := centre_of m
  obtain ⟨U,V,W,u,_,w,j⟩ := represent (S:=R-(0:ℚ[X]).comp P) (k:=1) m d (by simp [r])
  have l := matched m s j y
  rw [neg_neg,five] at l
  have f := degree_second u w p
  have q : (2*C a).natDegree ≤ 0+1 := by
    apply (natDegree_mul_le ..).trans
    simp
  obtain ⟨E,h,i,k,o⟩ := free_degree l f q
  have t := thin_of p α e U V W
  rw [i,k,o,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)] at t
  refine ⟨E.coeff 0,?_⟩
  rw [←five_delta]
  simpa only [along,across,line,phi,factorU,mul_zero,zero_pow (by decide : 2≠0),zero_add,mul_one]
    using t

lemma restrict_nine (m : P.natDegree=3) (r : (R-P^3).natDegree≤8)
    (v : R-P^3≠0) (y : implicit (P.map ι) (R.map ι)=
      base ((P.map ι).leadingCoeff^(R.map ι).natDegree)*((-cube)^3)) :
    ∃ E : ℚ[X], E.natDegree≤1 ∧ E≠0 ∧ Thin (test9 E 1 X) := by
  obtain ⟨α,d,p,e,s⟩ := centre_of m
  obtain ⟨U,V,W,u,_,w,j⟩ := represent (S:=R-(X^3:ℚ[X]).comp P) (k:=2) m d
    (by rw [pow_comp,X_comp];exact r)
  have l := matched m s j y
  rw [←nine] at l
  obtain ⟨E,h,i,k,o⟩ := free_degree (k:=1) l (degree_second u w p) (by simp)
  rw [zero_add] at i k o
  have n : E≠0 := by
    intro f
    rw [f,mul_zero] at i k o
    have t := vanish_value s j i k o
    rw [pow_comp,X_comp] at t
    exact v t
  have t := thin_of p α e U V W
  rw [i,k,o] at t
  refine ⟨E,h,n,Thin.cancel ?_ n⟩
  rw [←nine_delta]
  exact t

#print axioms restrict_five
#print axioms restrict_nine
end
end SigmaDove

/- A cubic coordinate would give one of four explicit discriminant tests over the rationals. -/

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

def Exceptional : Prop :=
  (∃ a b : ℚ,(a=0 ∨ a=1 ∨ a=2) ∧ Thin (test5 (C a) (C b) 1 X)) ∨
  (∃ E : ℚ[X], E.natDegree≤1 ∧ E≠0 ∧ Thin (test9 E 1 X))

lemma cubic_drop (w : Tame P R) (p : Top P 3 a) (r : Top R 9 b) (v : R-P^3≠0) :
    (R-P^3).natDegree≤8 := by
  have e := SigmaAvocet.proportional w p r (by decide)
  have k : a^3=b := by
    apply (pow_left_inj₀ (pow_nonneg p.pos.le 3) r.pos.le (by decide : (3:ℕ)≠0)).mp
    rw [←pow_mul]
    exact e
  have f : R.degree=(P^3).degree := by
    rw [degree_eq_natDegree r.ne,degree_eq_natDegree (pow_ne_zero _ p.ne),
      natDegree_pow,p.deg,r.deg]
  have c := degree_sub_lt_left f r.ne (by rw [leadingCoeff_pow,r.lc,p.lc,k])
  rw [degree_eq_natDegree v,degree_eq_natDegree r.ne,r.deg] at c
  exact Nat.le_of_lt_succ (by exact_mod_cast c)

theorem cubic_tests (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P 3 a) (r : Top R n b) (d : 3< n) (l : n≤9) (v : R-P^3≠0) :
    Exceptional := by
  obtain ⟨j,k,h,h0,t,g,f⟩ := norm_data w y p r d
  have dp := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans p.deg
  have dr := (natDegree_map_eq_of_injective (RingHom.injective ι) R).trans r.deg
  have hm := model (by omega) (by omega) (lift_touch y) (by omega) h0 f
  have a₀ := hm.1
  have m (z : Quad) (i : z^2=comp j k) (c : atPt corner z=1) :=
    exact_model (by omega) (by omega) (lift_touch y) (by omega) h0 f i c
  rcases (by omega : n=5 ∨ n=9) with rfl|rfl
  · left
    obtain ⟨z,i,c,a'⟩ := signatures (by omega : 2≤ j) (by omega : j+k=4)
    have b' := m z i c
    have e (s : ℚ) (l : s=0 ∨ s=1 ∨ s=2) (q : five s= -z) :
        ∃ a b : ℚ,(a=0 ∨ a=1 ∨ a=2) ∧ Thin (test5 (C a) (C b) 1 X) := by
      obtain ⟨b,hb⟩ := restrict_five (a:=s) p.deg r.deg (by rw [q,neg_neg];exact b')
      exact ⟨s,b,l,hb⟩
    rcases a' with a'|a'|a'
    · exact e 0 (by simp) a'
    · exact e 1 (by simp) a'
    · exact e 2 (by simp) a'
  · right
    have h' := threshold (by omega) (by omega) (lift_touch y) (by omega) h0 f
    obtain ⟨rfl,rfl⟩ : j=3 ∧ k=3 := by omega
    exact restrict_nine p.deg (cubic_drop w p r v) v
      (m _ centre_nine (by rw [map_pow,cube_one,one_pow]))

#print axioms Exceptional
#print axioms cubic_drop
#print axioms cubic_tests
end
end SigmaDove
