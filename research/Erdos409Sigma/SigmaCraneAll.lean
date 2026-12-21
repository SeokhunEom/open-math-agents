import SigmaWhimbrelDegree

/-! A positivity argument for logarithmic derivatives lowers both strict degree ratios to four. This file uses Mathlib through the preceding polynomial lemmas. -/

/- A logarithmic derivative with positive real weights at all roots has a positive real trace. The inductive step counts one copy of a root. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}

def Good (F Q : ℂ[X]) := ∃ S : ℂ[X],
  F ∣ Q*derivative F-S ∧ S.natDegree < F.natDegree ∧
  0 < (S.coeff (F.natDegree-1)/F.leadingCoeff).re

lemma factor (h : G ∣ Q*derivative G-S) (z : ℂ) :
    (X-C z)*G ∣ Q*derivative ((X-C z)*G)-((X-C z)*S + C (Q.eval z)*G) := by
  rw [derivative_mul,derivative_X_sub_C]
  convert dvd_add (mul_dvd_mul_left (X-C z) h)
    (mul_dvd_mul_right (X_sub_C_dvd_sub_C_eval (a:=z) (p:=Q)) G) using 1
  ring

lemma single (g : G≠0) (a : G.natDegree=0) (b : 0<(Q.eval z).re) :
    Good ((X-C z)*G) Q := by
  have t : derivative G=0  := by
    rw [eq_C_of_natDegree_eq_zero a,derivative_C]
  have d : ((X-C z)*G).natDegree=1 := by
    rw [natDegree_mul (X_sub_C_ne_zero z) g,natDegree_X_sub_C,a]
  refine ⟨C (Q.eval z)*G,?_,(natDegree_C_mul_le _ _).trans_lt (by omega),?_⟩
  · simpa only [mul_zero,zero_add] using factor (Q:=Q) (S:=0) (G:=G)
      (by simp only [t,mul_zero,sub_zero,dvd_zero]) z
  rw [d,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul,coeff_C_mul,show 1-1=G.natDegree by omega,
    coeff_natDegree,mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr g)]
  exact b

lemma extend (g : G≠0) (b : 0<(Q.eval z).re) (v : Good G Q) :
    Good ((X-C z)*G) Q := by
  obtain ⟨S,h,a,t⟩ := v
  have d : ((X-C z)*G).natDegree=1+G.natDegree := by
    rw [natDegree_mul (X_sub_C_ne_zero z) g,natDegree_X_sub_C]
  have u : ((X-C z)*S).natDegree ≤ 1+S.natDegree := by
    exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C])
  refine ⟨_,factor h z,(natDegree_add_le _ _).trans_lt (max_lt (by omega)
    ((natDegree_C_mul_le _ _).trans_lt (by omega))),?_⟩
  have j : (X*S).coeff G.natDegree=S.coeff (G.natDegree-1) := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ G.natDegree by omega)] using
      coeff_X_mul S (G.natDegree-1)
  rw [d,Nat.add_sub_cancel_left,leadingCoeff_mul,leadingCoeff_X_sub_C,one_mul,coeff_add,
    sub_mul,coeff_sub,coeff_C_mul,coeff_eq_zero_of_natDegree_lt a,mul_zero,sub_zero,j,
    coeff_C_mul,coeff_natDegree,add_div,mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr g),
    Complex.add_re]
  exact add_pos t b

#print axioms Good
#print axioms factor
#print axioms single
#print axioms extend
end
end SigmaCrane

/- The coefficient of index deg F - 1 in a polynomial representative of Q F' modulo F detects the real part of the sum over roots with multiplicity. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}

theorem build (d : 0< F.natDegree) (h : ∀ z,IsRoot F z → 0<(Q.eval z).re) : Good F Q := by
  induction F using WellFounded.induction (measure (fun p : ℂ[X] => p.natDegree)).wf with
  | h F ih =>
    obtain ⟨z,w⟩ := Complex.exists_root (natDegree_pos_iff_degree_pos.mp d)
    have b := h z w
    obtain ⟨G,rfl⟩ := dvd_iff_isRoot.mpr w
    have g : G≠0 := right_ne_zero_of_mul (ne_zero_of_natDegree_gt d)
    rcases Nat.eq_zero_or_pos G.natDegree with a|a
    · exact single g a b
    apply extend g b
    refine ih G ?_ a ?_
    · change G.natDegree < ((X-C z)*G).natDegree
      rw [natDegree_mul (X_sub_C_ne_zero z) g,natDegree_X_sub_C]
      omega
    intro x k
    apply h x
    rw [IsRoot.def,eval_mul,k,mul_zero]

theorem trace (d : 0< F.natDegree) (h : ∀ z,IsRoot F z → 0<(Q.eval z).re)
    (w : F ∣ Q*derivative F-T) (l : T.natDegree < F.natDegree) :
    0 < (T.coeff (F.natDegree-1)/F.leadingCoeff).re := by
  obtain ⟨S,k,e,t⟩ := build d h
  have v : F ∣ T-S := by simpa only [sub_sub_sub_cancel_left] using dvd_sub k w
  have s : T=S := by
    by_contra u
    exact ((natDegree_sub_le T S).trans_lt (max_lt l e)).not_ge
      (natDegree_le_of_dvd v (sub_ne_zero.mpr u))
  exact s.symm ▸ t

theorem residue (d : 0< F.natDegree) (h : ∀ z,IsRoot F z → 0<(Q.eval z).re)
    (w : F ∣ Q*derivative F-T) (l : T.natDegree < F.natDegree) :
    T.natDegree+1=F.natDegree ∧ 0 < (T.leadingCoeff/F.leadingCoeff).re := by
  have j := trace d h w l
  have a : T.natDegree=F.natDegree-1 := by
    by_contra a
    rw [coeff_eq_zero_of_natDegree_lt (by omega),zero_div,Complex.zero_re] at j
    exact lt_irrefl _ j
  rw [←a,coeff_natDegree] at j
  exact ⟨by omega,j⟩

#print axioms build
#print axioms trace
#print axioms residue
end
end SigmaCrane

/- At the seven allowed pairs of eighth roots of unity the real part of the weighted expression is one minus the real part of the cube. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}
open SigmaWhimbrel (off disc fiber phi degrees split cross)

lemma below (h : x^8=1) (u : x≠1) : (x^3).re<1 := by
  have r : ‖x^3‖=1 := by rw [norm_pow,Complex.norm_eq_one_of_pow_eq_one h (by decide),one_pow]
  have n : x^3 ≠ 1 := by
    intro a
    apply u
    calc
      x = x^8*x := by rw [h,one_mul]
      _ = (x^3)^3 := by ring
      _ = 1 := by rw [a,one_pow]
  apply lt_of_le_of_ne ((Complex.re_le_norm _).trans_eq r)
  intro e
  have a := Complex.normSq_eq_norm_sq (x^3)
  rw [Complex.normSq_apply,r,e] at a
  apply n
  apply Complex.ext
  · exact e
  rw [Complex.one_im]
  nlinarith [sq_nonneg (x^3).im]

lemma positive (h : x^8=1) (u : x≠1) :
    0 < ((1-x)*(2*(x+1)*x^3+(x^2+x+1))).re := by
  have t : x^5=starRingEnd ℂ (x^3) := by
    have g : x^3*x^5=1 := by rw [←pow_add];exact h
    have f : x^3*starRingEnd ℂ (x^3)=1 := by
      rw [Complex.mul_conj,←Complex.sq_norm,norm_pow,Complex.norm_eq_one_of_pow_eq_one h (by decide)]
      norm_num
    exact mul_left_cancel₀ (left_ne_zero_of_mul (g.symm ▸ one_ne_zero : x^3*x^5 ≠ 0)) (g.trans f.symm)
  rw [show (1-x)*(2*(x+1)*x^3+(x^2+x+1))=1+x^3-2*x^5 by ring,t,two_mul,Complex.sub_re,
    Complex.add_re,Complex.one_re,Complex.add_re,Complex.conj_re]
  linarith [below h u]

def At (P R : ℂ[X]) :=
  ∀ z,IsRoot (fiber P R) z → P.eval z^8=1 ∧ P.eval z≠1 ∧ R.eval z=P.eval z^3

theorem weights (h : At P R) (z : ℂ) (e : IsRoot (off P R^2-disc P) z) :
    0 < (((1-P)*off P R).eval z).re := by
  rw [←split] at e
  simp only [IsRoot.def,eval_mul,eval_ofNat,eval_add,eval_one,mul_eq_zero] at e
  rcases e with (f|f)|f
  · norm_num at f
  · have a : P.eval z = -1 := by linear_combination f
    simp only [off,phi,eval_mul,eval_add,eval_pow,eval_sub,eval_one,eval_ofNat,a]
    norm_num
  obtain ⟨p,u,w⟩ := h z f
  simpa only [off,phi,eval_mul,eval_add,eval_pow,eval_sub,eval_one,eval_ofNat,w] using positive p u

#print axioms below
#print axioms positive
#print axioms At
#print axioms weights
end
end SigmaCrane

/- The leading coefficient in the numerator of the logarithmic derivative records the difference of degrees. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}
open SigmaWhimbrel (off disc fiber phi degrees split cross)

lemma two : (2:ℂ[X]).leadingCoeff=2 := by
  rw [show (2:ℂ[X])=C (2:ℂ) by rw [map_ofNat],leadingCoeff_C]

lemma subtract (a : F.natDegree=n) (b : G.natDegree=n)
    (u : F.leadingCoeff-G.leadingCoeff≠0) :
    (F-G).natDegree=n ∧ (F-G).leadingCoeff=F.leadingCoeff-G.leadingCoeff := by
  have i : (F-G).coeff n=F.leadingCoeff-G.leadingCoeff := by
    rw [coeff_sub,leadingCoeff,leadingCoeff,a,b]
  have j : (F-G).natDegree=n := natDegree_eq_of_le_of_coeff_ne_zero
    ((natDegree_sub_le _ _).trans (by omega)) (i.trans_ne u)
  exact ⟨j,by rw [leadingCoeff,j,i]⟩

lemma cross_top (y : 1 < Y.natDegree) (z : 1 < Z.natDegree)
    (d : Z.natDegree < 2*Y.natDegree) :
    (cross Y Z).natDegree=Y.natDegree+Z.natDegree-1 ∧
    (cross Y Z).leadingCoeff=Y.leadingCoeff*Z.leadingCoeff*(2*Y.natDegree-Z.natDegree) := by
  have i : (2*derivative Y*Z).natDegree=Y.natDegree+Z.natDegree-1 := by
    have t := natDegree_derivative Y
    have a := ne_zero_of_natDegree_gt (by omega : 0<(derivative Y).natDegree)
    rw [natDegree_mul (mul_ne_zero (by norm_num) a) (ne_zero_of_natDegree_gt (by omega)),
      natDegree_mul (by norm_num) a,natDegree_ofNat]
    omega
  have j : (Y*derivative Z).natDegree=Y.natDegree+Z.natDegree-1 := by
    have t := natDegree_derivative Z
    rw [natDegree_mul (ne_zero_of_natDegree_gt (by omega : 0 < Y.natDegree))
      (ne_zero_of_natDegree_gt (by omega : 0 < (derivative Z).natDegree))]
    omega
  have e : (2*derivative Y*Z).leadingCoeff-(Y*derivative Z).leadingCoeff=
      Y.leadingCoeff*Z.leadingCoeff*(2*Y.natDegree-Z.natDegree) := by
    rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,
      leadingCoeff_derivative,two]
    ring
  have f : (2*(Y.natDegree:ℂ)-Z.natDegree)≠0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast d.ne'
  rw [←e]
  exact subtract i j (e.trans_ne (mul_ne_zero
    (mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega)))
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega)))) f))

#print axioms two
#print axioms subtract
#print axioms cross_top
end
end SigmaCrane

/- Leading terms of the quadratic discriminant and its two linear factors. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}
open SigmaWhimbrel (off disc fiber phi degrees split cross)

theorem forms (u : 0 < P.natDegree) (v : P.natDegree < R.natDegree) :
    (off P R).leadingCoeff = 2*P.leadingCoeff*R.leadingCoeff ∧
    (disc P).leadingCoeff = P.leadingCoeff^4 ∧
    (1-P).leadingCoeff = -P.leadingCoeff ∧
    (1-P).natDegree = P.natDegree := by
  have e := SigmaWhimbrel.one u
  have l := SigmaWhimbrel.step u
  have j : (1:ℂ[X]).natDegree< P.natDegree := by simpa using u
  have a : (P+1).leadingCoeff=P.leadingCoeff := leadingCoeff_add_of_degree_lt' (degree_lt_degree j)
  have t : (2*(P+1)*R).natDegree=P.natDegree+R.natDegree := by
    have r : P+1≠0 := ne_zero_of_natDegree_gt (by omega : 0 < (P+1).natDegree)
    rw [natDegree_mul (mul_ne_zero (by norm_num) r)
      (ne_zero_of_natDegree_gt (by omega : 0 < R.natDegree)),
      natDegree_mul (by norm_num) r,natDegree_ofNat,e,zero_add]
  have w : (4*(P+1)).natDegree=P.natDegree := by
    rw [natDegree_mul (by norm_num) (ne_zero_of_natDegree_gt (by omega : 0 < (P+1).natDegree)),
      natDegree_ofNat,e,zero_add]
  refine ⟨?_,?_,leadingCoeff_sub_of_degree_lt' (degree_lt_degree j),
    natDegree_sub_eq_right_of_natDegree_lt j⟩
  · rw [off,leadingCoeff_add_of_degree_lt' (degree_lt_degree (by omega :
      (phi P).natDegree < (2*(P+1)*R).natDegree)),leadingCoeff_mul,leadingCoeff_mul,two,a]
  have y : (P^2+P).natDegree=2*P.natDegree :=
    (natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega)).trans (natDegree_pow P 2)
  have b : (phi P).leadingCoeff=P.leadingCoeff^2 := by
    rw [phi,leadingCoeff_add_of_degree_lt' (degree_lt_degree (by omega :
      (1:ℂ[X]).natDegree < (P^2+P).natDegree)),
      leadingCoeff_add_of_degree_lt' (degree_lt_degree (by rw [natDegree_pow];omega :
        P.natDegree < (P^2).natDegree)),leadingCoeff_pow]
  rw [disc,leadingCoeff_mul,leadingCoeff_sub_of_degree_lt (degree_lt_degree
    (by omega : (4*(P+1)).natDegree < (phi P).natDegree)),b]
  ring

#print axioms forms
end
end SigmaCrane

/- The trace is strictly negative at the critical degree and has the right sign even before using the relation between leading coefficients. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}
open SigmaWhimbrel (off disc fiber phi degrees split cross)

lemma negative {a b : ℝ} (u : 0< a) (v : 0< b) (d : m<2*n) :
    ((-(a:ℂ)*((2*a*b)*(a:ℂ)^4*(2*(n:ℂ)-m)))/(2*a*b)^2).re < 0 := by
  have j : (m:ℝ)<2*n := by exact_mod_cast d
  have h : ((-(a:ℂ)*((2*a*b)*(a:ℂ)^4*(2*(n:ℂ)-m)))/(2*a*b)^2) =
      ((-(a:ℝ)*((2*a*b)*a^4*(2*(n:ℝ)-m))/(2*a*b)^2:ℝ):ℂ) := by push_cast; rfl
  rw [h,Complex.ofReal_re]
  have l := sub_pos.mpr j
  apply div_neg_of_neg_of_pos _ (by positivity)
  rw [neg_mul]
  exact neg_neg_of_pos (by positivity)

lemma divided (P Y Z : ℂ[X]) : Y^2-Z ∣
    (1-P)*Y*derivative (Y^2-Z)-(1-P)*cross Y Z := by
  use 2*(1-P)*derivative Y
  rw [sq,map_sub,derivative_mul,cross]
  ring

#print axioms negative
#print axioms divided
end
end SigmaCrane

/- A strict factor of four for the two polynomial degrees, including the boundary with positive leading coefficients. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G Q T S Y Z H : ℂ[X]} {m n d : ℕ} {x z : ℂ}
open SigmaWhimbrel (off disc fiber phi degrees split cross)

theorem fourth {a b : ℝ} (u : 0< P.natDegree) (v : P.natDegree< R.natDegree)
    (ap : 0< a) (bp : 0< b) (p : P.leadingCoeff=(a:ℂ)) (r : R.leadingCoeff=(b:ℂ))
    (h : At P R) : R.natDegree < 4*P.natDegree := by
  by_contra! l
  obtain ⟨y,z,_⟩ := degrees u v
  obtain ⟨yl,zl,pl,pe⟩ := forms u v
  obtain ⟨c,cl⟩ := cross_top (by omega : 1<(off P R).natDegree)
    (by omega : 1<(disc P).natDegree) (by omega)
  have e : (disc P).natDegree<(off P R^2).natDegree := by rw [natDegree_pow];omega
  have j : (off P R^2-disc P).natDegree=2*(P.natDegree+R.natDegree) := by
    rw [natDegree_sub_eq_left_of_natDegree_lt e,natDegree_pow,y]
  have t : ((1-P)*cross (off P R) (disc P)).natDegree<(off P R^2-disc P).natDegree :=
    natDegree_mul_le.trans_lt (by omega)
  obtain ⟨_,w⟩ := residue (by omega : 0<(off P R^2-disc P).natDegree)
    (weights h) (divided P (off P R) (disc P)) t
  rw [leadingCoeff_mul,cl,pl,leadingCoeff_sub_of_degree_lt (degree_lt_degree e),
    leadingCoeff_pow,yl,zl,p,r] at w
  exact (negative ap bp (by omega : (disc P).natDegree < 2*(off P R).natDegree)).not_ge w.le

#print axioms fourth
end
end SigmaCrane

/- Rational parameters yielding arbitrarily large integral pairs must satisfy the strict factor four in both directions. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many gap Torsion torsion Large Possible Allowed other dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma strict (he : Escape) (l : 0< P.natDegree) (v : R.natDegree≥4*P.natDegree) :
    ¬Many P R := by
  intro w
  have z (G : ℚ[X]) : (G.map ι).natDegree=G.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective ι) _
  have p := (SigmaAvocet.rise w l).pos
  have r := (SigmaAvocet.rise (SigmaAvocet.switch w) (by omega)).pos
  apply v.not_gt
  rw [←z P,←z R]
  refine fourth (by rw [z];exact l) (by rw [z,z];omega)
    (show 0 < (P.leadingCoeff:ℝ) by exact_mod_cast p)
    (show 0 < (R.leadingCoeff:ℝ) by exact_mod_cast r) ?_ ?_ ?_
  · simp [leadingCoeff_map_of_injective (RingHom.injective ι)]
  · simp [leadingCoeff_map_of_injective (RingHom.injective ι)]
  intro x a
  have e : aeval x (gap P R)=0 := by
    simpa only [IsRoot.def,SigmaWhimbrel.fiber,SigmaWhimbrel.phi,eval_add,eval_mul,eval_pow,eval_one,
      eval_map_algebraMap,gap,map_add,map_mul,map_pow,map_one] using a
  simpa only [eval_map_algebraMap] using torsion he w x e

lemma cut (he : Escape) (l : 0< P.natDegree) (v : R.natDegree≥4*P.natDegree) (c : b≠0) :
    ∃ K : ℕ,∀ q r : ℕ,K≤ q → Pair q r → ∀ t : ℕ,P.eval (b*t)=q → R.eval (b*t)≠r := by
  by_contra! h
  apply strict he (P:=dilate b P) (R:=dilate b R)
    (by rw [dilate_deg c];exact l) (by rw [dilate_deg c,dilate_deg c];exact v)
  intro N
  obtain ⟨K,s⟩ := SigmaAvocet.onward P b N
  obtain ⟨q,r,u,w,t,d,e⟩ := h K
  exact ⟨t,s _ u _ d,q,r,w,by rwa [dilate_eval],by rwa [dilate_eval]⟩

lemma allow (he : Escape) (w : Large P R) : R.natDegree<4*P.natDegree := by
  by_contra! h
  have g := SigmaAvocet.nonlinear he w
  obtain ⟨b,c,e⟩ := SigmaAvocet.divisor (P:=P) (by omega)
  obtain ⟨M,u⟩ := cut he (by omega) h c
  obtain ⟨N,v⟩ := cut he (by omega) h (neg_ne_zero.mpr c)
  obtain ⟨q,r,l,_,s,x,y,z⟩ := w (M+N)
  obtain ⟨n,rfl⟩ := e x q y
  rcases le_total 0 n with hn|hn
  · rw [← Int.toNat_of_nonneg hn,Int.cast_natCast] at y z
    exact u _ _ (by omega) s _ y z
  have a : b*(n:ℚ)= -b*(-n).toNat := by
    rw [←Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_mul_neg]
  rw [a] at y z
  exact v _ _ (by omega) s _ y z

def Test (P R : ℚ[X]) := Allowed P R ∧ R.natDegree<4*P.natDegree ∧ P.natDegree<4*R.natDegree

theorem test (he : Escape) (w : Large P R) : Test P R :=
  ⟨SigmaAvocet.restricted he w,allow he w,allow he (other w)⟩

#print axioms strict
#print axioms cut
#print axioms allow
#print axioms Test
#print axioms test
end
end SigmaCrane

/- Rational-function approximations with a quotient failing the new degree test stay uniformly separated. -/

namespace SigmaCrane
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many gap Torsion torsion Large Possible Allowed other dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma bound (he : Escape) (h : ¬Test P R) :
    ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r → ∀ x : ℚ,P.eval x=q → R.eval x≠r := by
  by_contra! t
  exact h (test he t)

lemma apart (he : Escape) (h : ¬Test P R) (b : ℚ) :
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

lemma along (he : Escape) (j : A≠0) (h : ¬Test P (B/A)) (c : b≠0) :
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

theorem separated (he : Escape) (j : A≠0) (h : ¬Test P (B/A)) :
    ∃ ε : ℚ,0<ε ∧ ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r →
      ∀ x : ℚ,P.eval x=q → ε ≤ |B.eval x/A.eval x-r| := by
  by_cases z : P.natDegree=0
  · obtain ⟨N,w⟩ := exists_nat_gt (P.coeff 0)
    refine ⟨1,by decide,N,?_⟩
    intro q r l _ _ x v
    rw [eq_C_of_natDegree_eq_zero z,eval_C] at v
    exact ((w.trans_le (by exact_mod_cast l : (N:ℚ)≤ q)).ne v).elim
  obtain ⟨b,c,t⟩ := SigmaAvocet.divisor (Nat.pos_of_ne_zero z)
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

#print axioms bound
#print axioms apart
#print axioms along
#print axioms separated
end
end SigmaCrane
