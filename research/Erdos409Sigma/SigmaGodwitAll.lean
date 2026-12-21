import SigmaGodwitCurve

/-! The degree ratio two is impossible. On the larger side the sum of the degrees is divisible by four. Include rational parameters and uniform separation. -/

/- Initial coefficients are unchanged by the strict drop in the determinant budget. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma Peak.plus (p : Peak h s d a b) (q : Peak g s d c e) :
    Peak (h+g) s d (a+c) (b+e) := by
  rw [Peak,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,mul_add]
  exact ⟨p.1.add q.1,p.2.add q.2⟩

lemma quiet_top (l : s*m≤ m+n) (p : 0< m)
    (a : Box m n h ((m:ℤ)*d-1)) : Peak h s d 0 0 := by
  constructor
  · by_cases g : h.re=0
    · simp [Rank,g]
    have t : h.re.natDegree< d := by
      have b := a.1.degree g
      apply lt_of_mul_lt_mul_left _ p.le
      exact_mod_cast (show (m:ℤ)*h.re.natDegree<(m:ℤ)*d by omega)
    exact ⟨t.le,coeff_eq_zero_of_natDegree_lt t⟩
  by_cases g : h.im=0
  · simp [Rank,g]
  have b := a.2.degree g
  have k : s+h.im.natDegree< d := by
    apply lt_of_mul_lt_mul_left _ p.le
    have t : (s:ℤ)*m ≤ (m:ℤ)+n := by exact_mod_cast l
    have f : (m:ℤ)*(s+h.im.natDegree)<(m:ℤ)*d := by
      rw [mul_add,mul_comm (m:ℤ) s]
      omega
    exact_mod_cast f
  have t : (X^s*h.im).natDegree< d := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) g,natDegree_X_pow]
    exact k
  exact ⟨t.le,coeff_eq_zero_of_natDegree_lt t⟩

lemma base_peak (x : ℂ) (s : ℕ) : Peak (base x) s 0 x 0 := by
  change Rank (C x) 0 x ∧ Rank (X^s*0) 0 0
  simp [Rank]

lemma inherit_peak (p : Peak g s i a b) (q : Peak (h-g) s i 0 0) :
    Peak h s i a b := by simpa using q.plus p

#print axioms Peak.plus
#print axioms quiet_top
#print axioms base_peak
#print axioms inherit_peak
end
end SigmaGodwit

/- At degree ratio two the initial form equals that of the cubic minus the monic coordinate. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma square_form (p : 0< P.natDegree) (l : R.natDegree=2*P.natDegree)
    (b : R.leadingCoeff=P.leadingCoeff^2) :
    ∃ a : ℂ,Peak (implicit P R) 3 (P.natDegree+R.natDegree) a (-(P.natDegree:ℂ)*a) := by
  have t := drop_form (F:=P^2) (R:=R) (P:=P) rfl l (natDegree_pow ..)
    (by omega) (by rwa [leadingCoeff_pow])
  have g := quiet_top (s:=3) (n:=2*P.natDegree) (d:=P.natDegree+R.natDegree)
    (h:=implicit P R-implicit P (P^2)) (by omega) p (by rw [l];push_cast;exact t)
  refine ⟨P.leadingCoeff^(2*P.natDegree),inherit_peak ?_ g⟩
  rw [exact_square p]
  have q := Peak.mul (by decide : 2<3)
    (base_peak (P.leadingCoeff^(2*P.natDegree)) 3)
    (Peak.power (by decide) square_peak P.natDegree)
  convert q using 1
  · omega
  · ring
  · ring

lemma square_top (p : 0< P.natDegree) (l : R.natDegree=2*P.natDegree)
    (b : R.leadingCoeff=P.leadingCoeff^2) (z : P.natDegree+R.natDegree=2*(j+k)) :
    ∃ a : ℂ, Peak (implicit P R^2) 3 (4*(j+k)) a (-2*(P.natDegree:ℂ)*a) := by
  obtain ⟨a,h⟩ := square_form p l b
  refine ⟨a*a,?_⟩
  rw [sq]
  convert Peak.mul (by decide) h h using 1
  · omega
  · ring

#print axioms square_form
#print axioms square_top
end
end SigmaGodwit

/- Degree ratio two would make the multiplicity of the factor X+1 in the projected polynomial negative. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

theorem not_twice (p : 0< P.natDegree) (l : R.natDegree=2*P.natDegree)
    (b : R.leadingCoeff=P.leadingCoeff^2) (t : Touch P R)
    (z : P.natDegree+R.natDegree=2*(j+k)) (d : P.natDegree≤2*j) (u : x≠0)
    (f : nm (implicit P R)=C x*lin^(2*j)*(X^2+1)^j*(X^4+1)^k) : False := by
  obtain ⟨a,w⟩ := square_top p l b z
  obtain ⟨v,h⟩ := transfer (by decide) w (at_three j k)
    (comparison p t f) (norm_square f) u
  have e : (k:ℂ)=P.natDegree+j := by
    apply mul_left_cancel₀ v
    linear_combination h/2
  have q : k=P.natDegree+j := by exact_mod_cast e
  omega

#print axioms not_twice
end
end SigmaGodwit

/- Exclude the boundary after using the leading coefficient identity over the rationals. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)
open SigmaAvocet (Top Tame constraint outer proportional)
variable {a b : ℚ}

theorem no_double (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P m a) (r : Top R n b) : n≠2*m := by
  intro d
  have mp := p.hi
  have l : m< n := by omega
  have u := proportional w p r l
  rw [d,pow_mul] at u
  have a₀ := p.pos
  have b₀ := r.pos
  have c := (pow_left_inj₀ (by positivity) (by positivity) mp.ne').mp u
  obtain ⟨j,k,h,h0,v,g,f⟩ := norm_data w y p r l
  have dp := (natDegree_map_eq_of_injective (RingHom.injective ι) P).trans p.deg
  have dr := (natDegree_map_eq_of_injective (RingHom.injective ι) R).trans r.deg
  have e : (R.map ι).leadingCoeff=(P.map ι).leadingCoeff^2 := by
    rw [leadingCoeff_map_of_injective (RingHom.injective ι),
      leadingCoeff_map_of_injective (RingHom.injective ι),p.lc,r.lc,←c,map_pow]
  exact not_twice (by omega) (by omega) e (lift_touch y) (by omega) (by omega) h0 f

#print axioms no_double
end
end SigmaGodwit

/- The full set of seven possible abscissas has no collisions. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

def seven : ℂ[X] := lin*(X^2+1)*(X^4+1)

lemma seven_mul : seven*(X-1)=X^8-C (1:ℂ) := by
  rw [seven,lin,map_one]
  ring

lemma seven_size : seven.natDegree=7 := by
  have d : seven*(X-1)≠0 := by
    rw [seven_mul]
    exact ne_zero_of_natDegree_gt (by rw [natDegree_X_pow_sub_C];exact (show 0<8 by decide))
  have h := congrArg natDegree seven_mul
  have e : (X-1:ℂ[X]).natDegree=1 := by simpa using natDegree_X_sub_C (1:ℂ)
  rw [natDegree_mul (mul_ne_zero_iff.mp d).1 (mul_ne_zero_iff.mp d).2,
    e,natDegree_X_pow_sub_C] at h
  omega

lemma seven_distinct : seven.roots.Nodup := by
  apply nodup_roots
  have s := separable_X_pow_sub_C (1:ℂ) (by norm_num : ((8:ℕ):ℂ)≠0) one_ne_zero
  exact s.of_dvd ⟨X-1,seven_mul.symm⟩

lemma seven_bound (P F : ℂ[X]) (h : ∀ x : ℂ,x∈seven.roots →
    ∃ t : ℂ, F.eval t=0 ∧ P.eval t=x) (f : F≠0) : 7≤ F.natDegree := by
  have a : seven.roots ≤ F.roots.map fun z => P.eval z := by
    apply (Multiset.le_iff_subset seven_distinct).mpr
    intro x u
    obtain ⟨z,v,g⟩ := h x u
    exact Multiset.mem_map.mpr ⟨z,(mem_roots f).mpr v,g⟩
  have t := Multiset.card_le_card a
  rw [Multiset.card_map,←(IsAlgClosed.splits _).natDegree_eq_card_roots,
    ←(IsAlgClosed.splits _).natDegree_eq_card_roots,seven_size] at t
  exact t

#print axioms seven
#print axioms seven_mul
#print axioms seven_size
#print axioms seven_distinct
#print axioms seven_bound
end
end SigmaGodwit

/- All seven abscissas must occur in the difference between the given polynomial and the cube. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℂ[X]} {m n d k i j : ℕ} {x y z : ℂ} {u v w : ℤ}
variable {h g f : Quad} {s : ℕ} {a b c e : ℂ}

lemma seven_dvd (e : image F P=lin^(2*j-m)*(X^2+1)^j*(X^4+1)^j)
    (u : m<2*j) : seven ∣ image F P := by
  rw [e,seven]
  exact mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by omega))
    (dvd_pow_self _ (by omega))) (dvd_pow_self _ (by omega))

theorem difference (e : Touch P R) (f : gap P R≠0) (h : seven ∣ image (gap P R) P)
    (q : R-P^3≠0) : 7≤(R-P^3).natDegree := by
  refine seven_bound P _ ?_ q
  intro x t
  have l := (mem_roots (ne_zero_of_natDegree_gt
    (show 0< seven.natDegree by rw [seven_size];decide))).mp t
  obtain ⟨b,_,k⟩ := parts (gap P R) P
  have a := (mem_roots b.ne_zero).mpr (l.dvd h)
  rw [k] at a
  obtain ⟨z,v,rfl⟩ := Multiset.mem_map.mp a
  exact ⟨z,by rw [eval_sub,eval_pow,e z ((mem_roots f).mp v),sub_self],rfl⟩

#print axioms seven_dvd
#print axioms difference
end
end SigmaGodwit

/- A coprime sampled pair rules out equality with the cubic graph, including the quadratic base degree. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G K : ℚ[X]} {m n d k i j : ℕ} {x y z : ℂ}
local notation "ι" => algebraMap ℚ ℂ
open SigmaAvocet (value sumShift Torsion cases_of_eighth squared transport imaginary)
open SigmaAvocet (Top Tame constraint outer proportional)
variable {a b : ℚ}

open SigmaAvocet (Many)

lemma unequal (w : Many P R) : R-P^3≠0 := by
  intro g
  obtain ⟨t,_,q,r,h,a,b⟩ := w 0
  rw [sub_eq_zero] at g
  rw [g,eval_pow,a] at b
  have d : q^3=r := by exact_mod_cast b
  have m := h.rel.gcd_eq_one
  rw [Nat.gcd_eq_left (show q∣r by rw [←d]; exact dvd_pow_self q (by decide))] at m
  exact h.first.ne m.symm

theorem bound_diff (w : Tame P R) (y : Torsion (SigmaAvocet.gap P R) P R)
    (p : Top P m a) (r : Top R n b) (d : 2*m< n) (t : Many P R) :
    n≤3*m ∧ 4∣m+n ∧ 7≤(R-P^3).natDegree ∧ 3≤ m := by
  obtain ⟨v,j,z,g⟩ := beyond w y p r d
  have h : Top (P+R) n b := by rw [add_comm];exact r.inc (p.deg.trans_lt (by omega))
  obtain ⟨_,_,q⟩ := outer p r h
  have f : (SigmaAvocet.gap P R).map ι≠0 := mt (Polynomial.map_eq_zero ι).mp q.ne
  rw [map_gap] at f g
  have e : (R-P^3).map ι≠0 := mt (Polynomial.map_eq_zero ι).mp (unequal t)
  rw [Polynomial.map_sub,Polynomial.map_pow] at e
  have l := difference (lift_touch y) f (seven_dvd g (by omega)) e
  rw [←Polynomial.map_pow,←Polynomial.map_sub,natDegree_map_eq_of_injective (RingHom.injective ι)]
    at l
  have k := natDegree_sub_le R (P^3)
  rw [natDegree_pow,p.deg,r.deg] at k
  exact ⟨v,⟨j,z⟩,l,by omega⟩

#print axioms unequal
#print axioms bound_diff
end
end SigmaGodwit

/- The degree and nonvanishing conditions persist under nonzero rescalings of the parameter. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

def Rule (P R : ℚ[X]) :=
  R.natDegree < 2*P.natDegree ∨
  2*P.natDegree < R.natDegree ∧ R.natDegree≤3*P.natDegree ∧
    4 ∣ P.natDegree+R.natDegree ∧ 7≤(R-P^3).natDegree ∧ 3≤ P.natDegree

lemma many_rule (he : Escape) (w : Many P R) (l : 0< P.natDegree) : Rule P R := by
  rcases lt_or_ge R.natDegree (2*P.natDegree) with h|h
  · exact Or.inl h
  have t := SigmaAvocet.typed he w
  have g := torsion he w
  have p := SigmaAvocet.rise w l
  have r := SigmaAvocet.rise (SigmaAvocet.switch w) (by omega)
  have v := lt_of_le_of_ne h (no_double t g p r).symm
  exact Or.inr ⟨v,bound_diff t g p r v w⟩

lemma change (c : b≠0) (u : Rule (dilate b P) (dilate b R)) : Rule P R := by
  have a : dilate b R-dilate b P^3=dilate b (R-P^3) := by
    rw [dilate,dilate,dilate,sub_comp,pow_comp]
  rwa [Rule,a,dilate_deg c,dilate_deg c,dilate_deg c] at u

lemma cut (he : Escape) (l : 0< P.natDegree) (v : ¬Rule P R) (c : b≠0) :
    ∃ K : ℕ,∀ q r : ℕ,K≤ q → Pair q r → ∀ t : ℕ,P.eval (b*t)=q → R.eval (b*t)≠r := by
  by_contra! h
  apply v
  apply change c
  apply many_rule he _ (by rw [dilate_deg c];exact l)
  intro N
  obtain ⟨K,s⟩ := SigmaAvocet.onward P b N
  obtain ⟨q,r,u,w,t,d,e⟩ := h K
  exact ⟨t,s _ u _ d,q,r,w,by rwa [dilate_eval],by rwa [dilate_eval]⟩

#print axioms Rule
#print axioms many_rule
#print axioms change
#print axioms cut
end
end SigmaGodwit

/- Apply both orientations and use parity to rule out either degree below three. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma allow (he : Escape) (w : Large P R) : Rule P R := by
  by_contra h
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


lemma minimum (i : Allowed P R) (u : Rule P R) : 3≤ P.natDegree := by
  obtain ⟨a,b,⟨e,_⟩,q⟩ := i
  rcases u with d|d
  · omega
  exact d.2.2.2.2

def Test (P R : ℚ[X]) := Allowed P R ∧ 3≤ P.natDegree ∧ 3≤ R.natDegree ∧ Rule P R ∧ Rule R P

theorem test (he : Escape) (w : Large P R) : Test P R := by
  have a := SigmaAvocet.restricted he w
  have b := SigmaAvocet.restricted he (SigmaAvocet.other w)
  have p := allow he w
  have r := allow he (SigmaAvocet.other w)
  exact ⟨a,minimum a p,minimum b r,p,r⟩

lemma Rule.use {P R : ℚ[X]} (u : Rule P R) :
    R.natDegree≤3*P.natDegree ∧ R.natDegree≠2*P.natDegree ∧
    (2*P.natDegree< R.natDegree → 4 ∣ P.natDegree+R.natDegree ∧ 7≤(R-P^3).natDegree) := by
  rcases u with s|⟨s,a,b,c,_⟩
  · omega
  exact ⟨a,s.ne',fun _ => ⟨b,c⟩⟩

#print axioms allow
#print axioms minimum
#print axioms Test
#print axioms test
#print axioms Rule.use
end
end SigmaGodwit

/- Rational functions whose polynomial quotients fail the test stay uniformly separated. -/

namespace SigmaGodwit
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many Torsion torsion Large Possible Allowed dilate dilate_eval dilate_deg)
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
end SigmaGodwit
