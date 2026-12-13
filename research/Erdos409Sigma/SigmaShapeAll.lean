import Mathlib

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

/-! Three independent sample functions generate all others in dimension at most three. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

def castQ (v : J → ℕ) : J → ℚ := fun j => v j

def valQ (q a : J → ℕ) : J → ℚ := fun j => (a j:ℚ)*q j^2

def mix (q a : J → ℕ) : J → ℚ := fun j => (q j:ℚ)*(q j+a j)

structure Box (n : ℕ) (q a : J → ℕ) : Prop where
  pq : ∀ j,(q j).Prime
  pa : ∀ j,(a j).Prime
  tq : ∀ j,q j%3=2
  ta : ∀ j,a j%3=1
  nq : ∀ j,n< q j
  na : ∀ j,n< a j
  cap : ∀ j,a j*q j^2≤ n^5

structure Slice (W : Submodule ℚ (J → ℚ)) (q a : J → ℕ) : Prop where
  left : castQ q ∈ W
  right : castQ a ∈ W
  full : valQ q a ∈ W

def Toward (q a y b : J → ℕ) := ∀ j,Link (q j) (y j) (a j) (b j)

lemma Toward.form (s : Toward q a y b) (j : J) :
    valQ y b j=valQ q a j+((q j:ℚ)+1)*(q j+a j) := by
  have g : (b j:ℚ)*y j^2+1=(a j+1:ℚ)*(q j^2+q j+1) := by
    have u := s j
    unfold Link tri at u
    exact_mod_cast u
  unfold valQ
  linarith only [g]

lemma Slice.mix (r : Slice W q a) (u : Slice W y b) (s : Toward q a y b) :
    SigmaShape.mix q a∈W := by
  have e : SigmaShape.mix q a=valQ y b-valQ q a-castQ a-castQ q := by
    funext j
    simp only [SigmaShape.mix,Pi.sub_apply,castQ,s.form]
    ring
  rw [e]
  exact W.sub_mem (W.sub_mem (W.sub_mem u.full r.full) r.right) r.left

lemma span_three [Fintype J] {u v w : J → ℚ} (dim : Module.finrank ℚ W≤3)
    (mu : u∈W) (mv : v∈W) (mw : w∈W)
    (ind : ∀ c d e : ℚ,(∀ j,c*u j+d*v j+e*w j=0) → c=0 ∧ d=0 ∧ e=0)
    {g : J → ℚ} (mg : g∈W) :
    ∃ c d e : ℚ,∀ j,g j=c*u j+d*v j+e*w j := by
  let f : Fin 3 → J → ℚ := ![u,v,w]
  have le : Submodule.span ℚ (Set.range f) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact mu
    · exact mv
    · exact mw
  have h : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have t := ind (z 0) (z 1) (z 2) (fun j => by
      have b' := congrFun hz j
      simpa [Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul,f,add_assoc] using b')
    intro i
    fin_cases i
    · exact t.1
    · exact t.2.1
    · exact t.2.2
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    rw [finrank_span_eq_card h,Fintype.card_fin]
    exact dim)
  rw [←eq] at mg
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mg
  refine ⟨z 0,z 1,z 2,fun j => ?_⟩
  have m := congrFun hz.symm j
  simpa [Fin.sum_univ_succ,Pi.smul_apply,smul_eq_mul,f,add_assoc] using m

#print axioms Toward.form
#print axioms Slice.mix
#print axioms span_three
end
end SigmaShape

/-! An extra column prime to the row divisors forces those divisors into every maximal minor. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

lemma det_vanish [Fintype J] (dim : Module.finrank ℚ W≤ k)
    (c : Fin (k+1) → J → ℤ)
    (m : ∀ r,(fun j => (c r j:ℚ))∈W)
    (u : Fin (k+1) → J) :
    (Matrix.of (fun i r => c r (u i))).det=0 := by
  apply (Int.cast_injective (α:=ℚ))
  rw [Int.cast_zero,Int.cast_det]
  apply Matrix.det_eq_zero_of_not_linearIndependent_cols
  intro h
  let v : Fin (k+1) → W := fun r => ⟨_,m r⟩
  let f := (LinearMap.funLeft ℚ ℚ u).comp W.subtype
  have hv : LinearIndependent ℚ v := LinearIndependent.of_comp f h
  have g := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at g
  omega

def minor (c : Fin k → J → ℤ) (u : Fin k → J) :=
  (Matrix.of fun i r => c r (u i)).det

lemma minor_dvd [Fintype J] (dim : Module.finrank ℚ W≤ k)
    (c : Fin k → J → ℤ) (m : ∀ r,(fun j => (c r j:ℚ))∈W)
    (e : J → ℤ) (me : (fun j => (e j:ℚ))∈W)
    (u : Fin k → J) (j : J) (d : ℤ) (dv : ∀ r,d∣c r j) :
    d∣e j*minor c u := by
  let v : Fin (k+1) → J → ℤ := Fin.cons e c
  let l : Fin (k+1) → J := Fin.cons j u
  let M := Matrix.of (fun i r => v r (l i))
  have z : M.det=0 := by
    apply det_vanish dim v _ l
    intro r
    cases r using Fin.cases with
    | zero => exact me
    | succ r => exact m r
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_succ] at z
  have t : d∣∑ i : Fin k, (-1:ℤ)^(i.succ.val)*M 0 i.succ*
      (M.submatrix Fin.succ i.succ.succAbove).det := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dv i) _) _
  have p := dvd_neg.mpr t
  rw [←eq_neg_of_add_eq_zero_left z] at p
  simpa [M,v,l,minor,Matrix.submatrix] using p

lemma det_size (A : Matrix (Fin 3) (Fin 3) ℤ)
    (b : ∀ r j,(A r j).natAbs≤ n) : A.det.natAbs≤6*n^3 := by
  have small : ∀ r s t : Fin 3,(A 0 r*A 1 s*A 2 t).natAbs≤ n^3 := by
    intro r s t
    rw [Int.natAbs_mul,Int.natAbs_mul,show n^3=n*n*n by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (b _ _) (b _ _)) (b _ _)
  rw [Matrix.det_fin_three]
  refine (Int.natAbs_sub_le _ _).trans ?_
  refine (Nat.add_le_add (Int.natAbs_add_le _ _) (small _ _ _)).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Int.natAbs_add_le _ _) (small _ _ _)) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Int.natAbs_sub_le _ _) (small _ _ _))
    le_rfl) le_rfl).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Int.natAbs_sub_le _ _) (small _ _ _)) le_rfl) le_rfl) le_rfl).trans ?_
  have f := small 0 1 2
  have g := small 0 2 1
  omega

#print axioms det_vanish
#print axioms minor_dvd
#print axioms det_size
end
end SigmaShape

/-! A determinant with too many different large prime divisors must vanish. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

def Many [Fintype J] (q : J → ℕ) := 16<(univ.image q).card

lemma prime_zero [Fintype J] (hn : 6≤ n) (e : Box n q a) (big : Many q)
    {d : ℤ} (bnd : d.natAbs≤6*(n^5)^3)
    (h : ∀ j,(q j:ℤ)∣(a j:ℤ)*d) : d=0 := by
  have dv : ∏ r∈univ.image q,r ∣ d.natAbs := by
    apply Finset.prod_primes_dvd
    · intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      exact (e.pq j).prime
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    have s := Int.natCast_dvd.mp (h j)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at s
    refine ((e.pq j).dvd_mul.mp s).resolve_left ?_
    intro w
    have := (Nat.prime_dvd_prime_iff_eq (e.pq j) (e.pa j)).mp w
    have := e.ta j
    have := e.tq j
    omega
  have ng : 1< n := by omega
  have lb : n^16<∏ r∈univ.image q,r := by
    apply (Nat.pow_lt_pow_right ng big).trans_le
    rw [←Finset.prod_const]
    apply Finset.prod_le_prod
    all_goals
      intro r hr
      obtain ⟨j,_,rfl⟩ := mem_image.mp hr
      have hq := e.nq j
      omega
  have ub : 6*(n^5)^3≤ n^16 := by
    convert Nat.mul_le_mul_right ((n^5)^3) hn using 1
    ring
  by_contra z
  exact lb.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr z) dv).trans (bnd.trans ub))

def triple (q a : J → ℕ) : Fin 3 → J → ℤ :=
  ![fun j => (q j:ℤ), fun j => (q j:ℤ)*(q j+a j), fun j => (a j:ℤ)*q j^2]

lemma Box.small (g : Box n q a) (gy : Box n y b) (s : Toward q a y b) (j : J) :
    ∀ i,(triple q a i j).natAbs≤ n^5 := by
  intro i
  have e : b j*y j^2=a j*q j^2+(q j+1)*(q j+a j) := by
    have h := s j
    unfold Link tri at h
    linarith only [h]
  have h := gy.cap j
  rw [e] at h
  have r : q j*(q j+a j)≤ n^5 := by
    rw [add_mul,one_mul] at h
    omega
  have t : q j≤ n^5 := by rw [add_mul,one_mul] at h; omega
  fin_cases i
  · simpa [triple] using t
  · change ((q j:ℤ)*(q j+a j)).natAbs≤ n^5
    rw [←Int.natCast_add,←Int.natCast_mul,Int.natAbs_natCast]
    exact r
  · change ((a j:ℤ)*q j^2).natAbs≤ n^5
    rw [←Int.natCast_pow,←Int.natCast_mul,Int.natAbs_natCast]
    exact g.cap j

lemma vanish [Fintype J] (dim : Module.finrank ℚ W≤3) (hn : 6≤ n)
    (g : Box n q a) (gy : Box n y b) (big : Many q)
    (r : Slice W q a) (t : Slice W y b) (s : Toward q a y b) (u : Fin 3 → J) :
    minor (triple q a) u=0 := by
  apply prime_zero hn g big (det_size _ (fun i j => g.small gy s (u i) j))
  intro j
  refine minor_dvd dim (triple q a) ?_ (fun j => (a j:ℤ)) ?_ u j _ ?_
  · intro i
    fin_cases i
    · simp [triple]; exact r.left
    · simp [triple]; exact r.mix t s
    · simp [triple]; exact r.full
  · simp only [Int.cast_natCast]; exact r.right
  · intro i
    fin_cases i
    · exact dvd_refl _
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _

#print axioms prime_zero
#print axioms Box.small
#print axioms vanish
end
end SigmaShape

/-! In rank three, the primes lie on a line of constant sum or on a translated rectangular hyperbola. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

lemma Box.ne (g : Box n q a) (i j : J) : q i≠a j := by
  have u := g.tq i
  have v := g.ta j
  omega

lemma Many.twice [Fintype J] (u : Many q) : ∃ i j,q i≠q j := by
  by_contra! h
  have b : (univ.image q).card≤1 := by
    apply card_le_one.mpr
    intro x hx y' hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact h i j
  unfold Many at u
  omega

def along (q a : J → ℕ) (i : J) := (q i:ℚ)+a i

def across (q a : J → ℕ) (i : J) := (q i:ℚ)*a i

lemma line (g : Box n q a) (z : ∀ u,minor (triple q a) u=0)
    (i j l : J) :
    (along q a j-along q a i)*(across q a l-across q a i)=
    (across q a j-across q a i)*(along q a l-along q a i) := by
  have h := z ![i,j,l]
  simp [minor,Matrix.det_fin_three,triple] at h
  have hq := congrArg (fun n : ℤ => (n:ℚ)) h
  push_cast at hq
  have p (r : J) : (q r:ℚ)≠0 := by exact_mod_cast (g.pq r).ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (p i) (p j)) (p l))
  unfold along across
  linear_combination hq

def Curve (q a : J → ℕ) : Prop :=
  (∃ A : ℚ,1< A ∧ ∀ j,(a j:ℚ)=A) ∨
  (∃ S : ℚ,1< S ∧ ∀ j,(a j:ℚ)=S-q j) ∨
  (∃ u v : ℚ,v≠0 ∧ ∀ j,((q j:ℚ)-u)*(a j-u)=v)

lemma classify [Fintype J] (g : Box n q a) (big : Many q)
    (z : ∀ u,minor (triple q a) u=0) : Curve q a := by
  obtain ⟨i,l,d⟩ := big.twice
  by_cases flat : ∀ j,along q a j=along q a i
  · refine Or.inr (Or.inl ⟨along q a i,?_,?_⟩)
    · have b : 1<(q i:ℚ) := by exact_mod_cast (g.pq i).one_lt
      unfold along
      linarith only [b,Nat.cast_nonneg (α:=ℚ) (a i)]
    intro j
    have r := flat j
    unfold along at *
    linarith only [r]
  push Not at flat
  obtain ⟨t,h⟩ := flat
  let u := (across q a t-across q a i)/(along q a t-along q a i)
  let v := across q a i-u*along q a i+u^2
  have eq (j : J) : ((q j:ℚ)-u)*(a j-u)=v := by
    have hv : across q a j-across q a i=u*(along q a j-along q a i) := by
      unfold u
      rw [div_mul_eq_mul_div,eq_div_iff (sub_ne_zero.mpr h),mul_comm]
      exact line g z i t j
    unfold v
    unfold along across at hv ⊢
    linarith only [hv]
  by_cases zv : v=0
  · have e (j : J) : (q j:ℚ)=u ∨ (a j:ℚ)=u := by
      simpa only [mul_eq_zero,sub_eq_zero] using (eq j).trans zv
    obtain ⟨r,hr⟩ : ∃ r,(a r:ℚ)=u := by
      by_contra! hh
      have hr := ((e i).resolve_right (hh i)).trans ((e l).resolve_right (hh l)).symm
      exact d (by exact_mod_cast hr)
    refine Or.inl ⟨u,?_,fun j => (e j).resolve_left ?_⟩
    · rw [←hr]
      exact_mod_cast (g.pa r).one_lt
    · intro f
      exact g.ne j r (by exact_mod_cast f.trans hr.symm)
  exact Or.inr (Or.inr ⟨u,v,zv,eq⟩)

#print axioms Many.twice
#print axioms line
#print axioms classify
end
end SigmaShape

/-! Bounded-degree interpolation, also on a family with repeated parameters. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

lemma identify [Fintype J] (big : Many q) {P Q : ℚ[X]} (p : P.natDegree≤16)
    (r : Q.natDegree≤16)
    (z : ∀ j, eval (q j:ℚ) P=eval (q j:ℚ) Q) : P=Q := by
  let S := univ.image q
  let f : S → ℚ := fun x => (x.val:ℚ)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q (f:=f)
  · intro x y' h
    apply Subtype.ext
    exact_mod_cast (show (x.val:ℚ)=y'.val from h)
  · intro x
    obtain ⟨j,_,h⟩ := mem_image.mp x.property
    rw [show f x=(q j:ℚ) by unfold f;rw [h]]
    exact z j
  rw [Fintype.card_coe]
  exact (max_le p r).trans_lt big

lemma degprod {p r : ℚ[X]} (pr : p*r≠0) :
    (p*r).natDegree=p.natDegree+r.natDegree := by
  obtain ⟨a,b'⟩ := mul_ne_zero_iff.mp pr
  exact natDegree_mul a b'

lemma cprod {p : ℚ[X]} (u : ℚ) (h : p.natDegree≤ k) :
    (C u*p).natDegree≤ k := (natDegree_C_mul_le u p).trans h

lemma degsum {p r : ℚ[X]} (h : p.natDegree≤ k) (g : r.natDegree≤ k) :
    (p+r).natDegree≤ k := (natDegree_add_le p r).trans (max_le h g)

def Chart (W : Submodule ℚ (J → ℚ)) (q : J → ℕ) :=
  ∀ g∈W,∃ P : ℚ[X],P.natDegree≤3 ∧ ∀ j,g j=eval (q j:ℚ) P

lemma chart [Fintype J] (big : Many q) (dim : Module.finrank ℚ W≤3)
    (one : (fun _ => (1:ℚ))∈W) (qr : castQ q∈W) {P : ℚ[X]}
    (pv : (fun j => eval (q j:ℚ) P)∈W) (h : 2≤ P.natDegree) (l : P.natDegree≤3) :
    Chart W q := by
  have ind : ∀ c d e : ℚ,(∀ j,c*1+d*castQ q j+e*eval (q j:ℚ) P=0) → c=0 ∧ d=0 ∧ e=0 := by
    intro c d e v
    have eq : C c+C d*X+C e*P=0 := by
      apply identify big _ (by simp)
      · intro j
        simpa [castQ] using v j
      apply degsum (degsum (by simp) (cprod _ (by simp))) (cprod _ (by omega))
    have ze : e=0 := by
      by_contra ne
      have u : (C c+C d*X).natDegree≤1 := degsum (by simp) (cprod _ (by simp))
      have t : (C e*P).natDegree=P.natDegree := natDegree_C_mul ne
      have f := natDegree_add_eq_right_of_natDegree_lt
        (p:=C c+C d*X) (q:=C e*P) (by omega)
      rw [eq,natDegree_zero,t] at f
      omega
    rw [ze,map_zero,zero_mul,add_zero] at eq
    have zc := congrArg (eval (0:ℚ)) eq
    have zd := congrArg (eval (1:ℚ)) eq
    simp at zc zd
    exact ⟨zc,by simpa [zc] using zd,ze⟩
  intro g mg
  obtain ⟨c,d,e,t⟩ := span_three dim one qr pv ind mg
  refine ⟨C c+C d*X+C e*P,
    degsum (degsum (by simp) (cprod _ (by simp))) (cprod _ l),?_⟩
  intro j
  simpa [castQ] using t j

#print axioms identify
#print axioms chart
end
end SigmaShape

/-! A positivity test that excludes nonconstant polynomial square factors. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

def Positive (P : ℚ[X]) := ∀ x : ℚ,0<3*eval x P-x*eval x (derivative P)

def Const (q : J → ℕ) := ∀ i j,q i=q j

lemma Positive.not_zero {P : ℚ[X]} (h : Positive P) : P≠0 := by
  rintro rfl
  have z := h 0
  simp at z

lemma Positive.shift {P : ℚ[X]} (h : Positive P)
    {u v : ℚ} (hu : 0< u) (hv : 0≤ v) : Positive (C u*P+C v) := by
  intro x
  simp only [derivative_add,derivative_mul,derivative_C,zero_mul,zero_add,add_zero,
    eval_add,eval_mul,eval_C]
  linarith only [mul_pos hu (h x),hv]

lemma Positive.constant {P Q B : ℚ[X]} (h : Positive P)
    (e : B*Q^2=P) (g : P.natDegree≤3) : Q.natDegree=0 := by
  have nb : B*Q^2≠0 := e.symm ▸ h.not_zero
  have t := degprod nb
  rw [e,natDegree_pow] at t
  have z : Q.natDegree≤1 := by omega
  by_contra non
  have w := eq_X_add_C_of_natDegree_le_one z
  have d : Q.coeff 1≠0 := by
    intro he
    rw [he,map_zero,zero_mul,zero_add] at w
    apply non
    rw [w,natDegree_C]
  let x := -Q.coeff 0/Q.coeff 1
  have r : eval x Q=0 := by
    conv_lhs => rhs;rw [w]
    simp only [eval_add,eval_mul,eval_C,eval_X,x]
    field_simp
    ring
  have hu := h x
  rw [←e,derivative_mul,derivative_pow] at hu
  norm_num [r] at hu

def State (q y b : J → ℕ) :=
  ∃ P : ℚ[X], P.natDegree≤3 ∧ Positive P ∧ ∀ j,valQ y b j=eval (q j:ℚ) P

lemma State.fixed [Fintype J] (big : Many q) (ch : Chart W q)
    (s : Slice W y b) (v : State q y b) : Const y := by
  obtain ⟨P,d,p,e⟩ := v
  obtain ⟨Q,dq,gq⟩ := ch _ s.left
  obtain ⟨B,db,gb⟩ := ch _ s.right
  have eq : B*Q^2=P := by
    apply identify big _ (by omega)
    · intro j
      rw [eval_mul,eval_pow,←gq,←gb,←e]
      rfl
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    omega
  obtain ⟨u,hu⟩ := Polynomial.natDegree_eq_zero.mp (p.constant eq d)
  rw [←hu] at gq
  simp only [eval_C,castQ] at gq
  intro i j
  exact_mod_cast (gq i).trans (gq j).symm

#print axioms Positive.shift
#print axioms Positive.constant
#print axioms State.fixed
end
end SigmaShape

/-! A positive cubic test on a family propagates across the next two transitions. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

variable {z c w d : J → ℕ}

lemma State.next [Fintype J] (big : Many q) (ch : Chart W q)
    (r : Slice W y b) (g : Box n y b) (v : State q y b) (s : Toward y b z c) :
    State q z c := by
  have h := v.fixed big ch r
  obtain ⟨P,t,p,e⟩ := v
  obtain ⟨i,_,_⟩ := big.twice
  let u := (y i:ℚ)
  have hu : 0< u := by unfold u;exact_mod_cast (g.pq i).pos
  let m := (u^2+u+1)/u^2
  have hm : 0< m := by unfold m; positivity
  refine ⟨C m*P+C (u^2+u),degsum (cprod _ t) (by simp),p.shift hm (by positivity),?_⟩
  intro j
  rw [eval_add,eval_mul,eval_C,eval_C,←e,s.form]
  unfold valQ
  rw [h j i]
  change (b j:ℚ)*u^2+(u+1)*(u+b j)=m*(b j*u^2)+(u^2+u)
  unfold m
  field_simp
  ring

structure Window (n : ℕ) (W : Submodule ℚ (J → ℚ)) (q a y b : J → ℕ) : Prop where
  g : Box n q a
  gy : Box n y b
  r : Slice W q a
  t : Slice W y b
  s : Toward q a y b
  future : ∃ z c w d, Box n z c ∧ Box n w d ∧ Slice W z c ∧ Slice W w d ∧
    Toward y b z c ∧ Toward z c w d

lemma Window.freeze [Fintype J] (big : Many q) (ch : Chart W q)
    (u : Window n W q a y b) (v : State q y b) : Const b := by
  obtain ⟨z,c,w,d,gz,gw,rz,rw,s,t⟩ := u.future
  have f := v.next big ch u.t u.gy s
  have l := f.next big ch rz gz t
  have ey := v.fixed big ch u.t
  have ez := f.fixed big ch rz
  have ew := l.fixed big ch rw
  intro i j
  have cap := u.gy.cap j
  have e := s j
  have h := t j
  rw [ey j i] at cap
  rw [ey j i,ez j i] at e
  rw [ez j i,ew j i] at h
  exact recover_unique (u.gy.nq i) (gz.nq i) (gw.nq i) (gz.pq i) (gz.tq i)
    (gw.pq i) (gw.tq i) (u.gy.cap i) cap (s i) (t i) e h

lemma Window.reject [Fintype J] (big : Many q) (ch : Chart W q)
    (u : Window n W q a y b) {P : ℚ[X]} (low : 0< P.natDegree) (high : P.natDegree≤3)
    (p : Positive P) (e : ∀ j,valQ y b j=eval (q j:ℚ) P) : False := by
  have v : State q y b := ⟨P,high,p,e⟩
  have eb := u.freeze big ch v
  have ey := v.fixed big ch u.t
  obtain ⟨i,_,_⟩ := big.twice
  have cut : P=C (valQ y b i) := by
    apply identify big (by omega) (by simp)
    intro j
    rw [eval_C,←e]
    unfold valQ
    rw [ey j i,eb j i]
  rw [cut,natDegree_C] at low
  omega

#print axioms State.next
#print axioms Window.freeze
#print axioms Window.reject
end
end SigmaShape

/-! A cofactor which is constant or complementary to the prime cannot vary along the sample family. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

def affine (c d : ℚ) : ℚ[X] := C c+C d*X

def start (c d : ℚ) : ℚ[X] := affine c d*X^2

def follow (c d : ℚ) : ℚ[X] :=
  start c d+(X+1)*(X+affine c d)

variable {c d : ℚ}

lemma deg_affine (c d : ℚ) : (affine c d).natDegree≤1 :=
  degsum (by simp) (cprod _ (by simp))

lemma deg_start (p : 1< c) (d : ℚ) : 2≤(start c d).natDegree ∧ (start c d).natDegree≤3 := by
  have nz : affine c d≠0 := by
    intro h
    have z := congrArg (eval (0:ℚ)) h
    simp [affine] at z
    linarith
  rw [start,natDegree_mul nz (pow_ne_zero _ X_ne_zero),natDegree_pow,natDegree_X]
  have := deg_affine c d
  omega

lemma deg_follow (p : 1< c) (h : -1≤ d) :
    0<(follow c d).natDegree ∧ (follow c d).natDegree≤3 := by
  constructor
  · by_contra! lo
    obtain ⟨x,hx⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero lo)
    have s := congrArg (eval (0:ℚ)) hx
    have t := congrArg (eval (1:ℚ)) hx
    simp [follow,start,affine] at s t
    linarith
  refine degsum (deg_start p d).2 (natDegree_mul_le.trans ?_)
  have z : ((X:ℚ[X])+1).natDegree≤1 := degsum (by simp) (by simp)
  have v : (X+affine c d).natDegree≤1 := degsum (by simp) (deg_affine c d)
  omega

lemma affine_positive (p : 1< c) (h : -1≤ d) (l : d≤0) : Positive (follow c d) := by
  intro x
  simp only [follow,start,affine,derivative_add,derivative_mul,derivative_pow,derivative_X,
    derivative_one,derivative_C,eval_mul,eval_pow,eval_add,eval_C,eval_X,eval_one,eval_zero]
  norm_num
  have t : 0< c+d+1 := by linarith
  have v := mul_nonneg t.le (sq_nonneg (x+1))
  linarith only [p,l,v]

lemma Window.not_affine [Fintype J] (dim : Module.finrank ℚ W≤3) (big : Many q)
    (u : Window n W q a y b) (p : 1< c) (h : -1≤ d) (l : d≤0)
    (f : ∀ j,(a j:ℚ)=c+d*q j) : False := by
  have t : (fun _ => (1:ℚ))∈W := by
    have z : (fun _ : J => (1:ℚ))=c⁻¹ • (castQ a-d • castQ q) := by
      funext j
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,castQ,f,add_sub_cancel_right]
      exact (inv_mul_cancel₀ (by linarith : c≠0)).symm
    rw [z]
    exact W.smul_mem _ (W.sub_mem u.r.right (W.smul_mem _ u.r.left))
  have pv : (fun j => eval (q j:ℚ) (start c d))∈W := by
    have w : (fun j => eval (q j:ℚ) (start c d))=valQ q a := by
      funext j
      simp [start,affine,valQ,f]
    rw [w]
    exact u.r.full
  have ch := chart big dim t u.r.left pv (deg_start p d).1 (deg_start p d).2
  exact u.reject big ch (deg_follow p h).1 (deg_follow p h).2 (affine_positive p h l) fun j => by
    rw [u.s.form]
    simp [follow,start,affine,valQ,f]

#print axioms deg_follow
#print axioms affine_positive
#print axioms Window.not_affine
end
end SigmaShape

/-! Two changing prime columns at a constant ratio must agree. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

variable {u v : ℚ}

lemma at_ratio (pq : ∀ j,(q j).Prime) (py : ∀ j,(y j).Prime)
    (nc : ¬Const q) (e : ∀ j,(y j:ℚ)=u*q j) (t : ∀ j,q j≠y j) : False := by
  unfold Const at nc
  push Not at nc
  obtain ⟨i,j,h⟩ := nc
  have a' : q i*y j=y i*q j := by
    have b' : (q i:ℚ)*y j=y i*q j := by rw [e,e];ring
    exact_mod_cast b'
  have dv : q i∣y i*q j := a' ▸ dvd_mul_right _ _
  rcases (pq i).dvd_mul.mp dv with d|d
  · exact t i ((Nat.prime_dvd_prime_iff_eq (pq i) (py i)).mp d)
  · exact h ((Nat.prime_dvd_prime_iff_eq (pq i) (pq j)).mp d)

lemma Window.next_ne (t : Window n W q a y b) (j : J) : q j≠y j := by
  intro z
  have p := t.s j
  unfold Link tri at p
  rw [←z] at p
  have e : a j+q j*((a j+1)*(q j+1))=q j*(b j*q j) := by
    linarith only [p]
  have d : q j∣a j :=
    (Nat.dvd_add_iff_left (dvd_mul_right (q j) ((a j+1)*(q j+1)))).mpr
      (e.symm ▸ dvd_mul_right _ _)
  exact t.g.ne j j ((Nat.prime_dvd_prime_iff_eq (t.g.pq j) (t.g.pa j)).mp d)

structure Hyper (q a : J → ℕ) (u v : ℚ) : Prop where
  nz : v≠0
  eq : ∀ j, ((q j:ℚ)-u)*(a j-u)=v

lemma Hyper.den (h : Hyper q a u v) (j : J) : (q j:ℚ)-u≠0 :=
  (mul_ne_zero_iff.mp ((h.eq j).symm ▸ h.nz)).1

lemma Many.varies [Fintype J] (big : Many q) : ¬Const q := by
  obtain ⟨i,j,d⟩ := big.twice
  exact fun e => d (e i j)

lemma Hyper.varies [Fintype J] (h : Hyper q a u v) (big : Many q) : ¬Const a := by
  obtain ⟨i,j,d⟩ := big.twice
  intro flat
  have nz : (a j:ℚ)-u≠0 := (mul_ne_zero_iff.mp ((h.eq j).symm ▸ h.nz)).2
  have eq := (h.eq i).trans (h.eq j).symm
  rw [flat i j] at eq
  have u' : (q i:ℚ)=q j := by linarith only [mul_right_cancel₀ nz eq]
  exact d (by exact_mod_cast u')

lemma Window.cannot_scale [Fintype J] (t : Window n W q a y b) (big : Many q)
    (h : Hyper q a u v) (r s : ℚ) :
    (∀ j,(y j:ℚ)=r*q j) ∨ (∀ j,(y j:ℚ)=s*a j) → False := by
  rintro (p|p)
  · exact at_ratio t.g.pq t.gy.pq big.varies p t.next_ne
  · apply at_ratio t.g.pa t.gy.pq (h.varies big) p
    intro j
    have := t.g.ta j
    have := t.gy.tq j
    omega

#print axioms at_ratio
#print axioms Window.next_ne
#print axioms Window.cannot_scale
end
end SigmaShape

/-! Clearing the unique denominator on the hyperbola separates three degrees. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

variable {u v : ℚ}

def denP (u : ℚ) : ℚ[X] := X-C u
def lowP (u v : ℚ) : ℚ[X] := C u*denP u+C v
def midP (u : ℚ) : ℚ[X] := X*denP u
def topP (u v : ℚ) : ℚ[X] := X*(midP u+lowP u v)
def outP (u v : ℚ) : ℚ[X] := lowP u v*X^2+(X+1)*(midP u+lowP u v)

def numP (u v r s t : ℚ) : ℚ[X] :=
  C r*midP u+C s*lowP u v+C t*topP u v

lemma den_deg (u : ℚ) : (denP u).natDegree=1 := natDegree_X_sub_C _

lemma low_deg (u v : ℚ) : (lowP u v).natDegree≤1 :=
  degsum (cprod _ (den_deg u).le) (by simp)

lemma mid_deg (u : ℚ) : (midP u).natDegree=2 := by
  rw [midP,natDegree_mul X_ne_zero (by intro h;have := den_deg u;rw [h] at this;simp at this),
    natDegree_X,den_deg]

lemma top_deg (u v : ℚ) : (topP u v).natDegree=3 := by
  have hl : (lowP u v).natDegree<(midP u).natDegree := by
    rw [mid_deg]
    exact (low_deg u v).trans_lt (by decide)
  have s := natDegree_add_eq_left_of_natDegree_lt hl
  rw [mid_deg] at s
  rw [topP,natDegree_mul X_ne_zero (by intro h;rw [h] at s;simp at s),natDegree_X,s]

lemma out_deg (u v : ℚ) : (outP u v).natDegree≤3 := by
  have f : ((X:ℚ[X])+1).natDegree≤1 := degsum (by simp) (by simp)
  have g : (midP u+lowP u v).natDegree≤2 :=
    degsum (mid_deg u).le ((low_deg u v).trans (by decide))
  apply degsum (natDegree_mul_le.trans ?_) (natDegree_mul_le.trans ?_)
  · rw [natDegree_pow,natDegree_X]
    have := low_deg u v
    omega
  · omega

variable {r s t : ℚ}

lemma num_deg (u v r s t : ℚ) : (numP u v r s t).natDegree≤3 :=
  degsum (degsum (cprod _ ((mid_deg u).le.trans (by decide)))
    (cprod _ ((low_deg u v).trans (by decide)))) (cprod _ (top_deg u v).le)

lemma drop_top (h : (numP u v r s t).natDegree≤2) : t=0 := by
  by_contra ne
  have b : (C r*midP u+C s*lowP u v).natDegree≤2 :=
    degsum (cprod _ (mid_deg u).le) (cprod _ ((low_deg u v).trans (by decide)))
  have e : (C t*topP u v).natDegree=3 := by rw [natDegree_C_mul ne,top_deg]
  rw [numP,natDegree_add_eq_right_of_natDegree_lt (b.trans_lt (by omega)),e] at h
  omega

lemma drop_mid (h : (numP u v r s t).natDegree≤1) : r=0 ∧ t=0 := by
  have z := drop_top (h.trans (by decide))
  refine ⟨?_,z⟩
  by_contra ne
  have b : (C s*lowP u v).natDegree≤1 := cprod _ (low_deg u v)
  have e : (C r*midP u).natDegree=2 := by rw [natDegree_C_mul ne,mid_deg]
  rw [numP,z,map_zero,zero_mul,add_zero,
    natDegree_add_eq_left_of_natDegree_lt (b.trans_lt (by omega)),e] at h
  omega

#print axioms top_deg
#print axioms out_deg
#print axioms drop_top
#print axioms drop_mid
end
end SigmaShape

/-! Every column has one of the three numerator terms after clearing the denominator. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

variable {u v : ℚ}

variable {r s t : ℚ}

lemma low_at (u v : ℚ) : eval u (lowP u v)=v := by simp [lowP,denP]

lemma num_at (u v r s : ℚ) :
    eval u (numP u v r s 0)=s*v := by
  simp [numP,midP,denP,low_at]

lemma Hyper.low (h : Hyper q a u v) (j : J) :
    eval (q j:ℚ) (lowP u v)=(a j:ℚ)*(q j-u) := by
  simp only [lowP,denP,eval_add,eval_mul,eval_sub,eval_C,eval_X]
  linarith only [h.eq j]

lemma Hyper.eval_num (h : Hyper q a u v) (j : J) (r s t : ℚ) :
    eval (q j:ℚ) (numP u v r s t)=
      (r*castQ q j+s*castQ a j+t*mix q a j)*(q j-u) := by
  simp only [numP,topP,midP,eval_add,eval_mul,eval_C,eval_X,h.low,denP,eval_sub,castQ,mix]
  ring

lemma Hyper.eval_out (h : Hyper q a u v) (e : Toward q a y b) (j : J) :
    eval (q j:ℚ) (outP u v)=valQ y b j*(q j-u) := by
  rw [e.form]
  simp only [outP,midP,denP,eval_add,eval_mul,eval_pow,eval_sub,eval_C,eval_X,eval_one,h.low,valQ]
  ring

lemma nonzero_num (nv : v≠0) (h : numP u v r s t=0) :
    r=0 ∧ s=0 ∧ t=0 := by
  obtain ⟨hr,ht⟩ := drop_mid (show (numP u v r s t).natDegree≤1 by rw [h];simp)
  rw [ht] at h
  have z := num_at u v r s
  rw [h,eval_zero] at z
  exact ⟨hr,(mul_eq_zero.mp z.symm).resolve_right nv,ht⟩

lemma Hyper.indep [Fintype J] (h : Hyper q a u v) (big : Many q) :
    ∀ r s t : ℚ, (∀ j,r*castQ q j+s*castQ a j+t*mix q a j=0) → r=0 ∧ s=0 ∧ t=0 := by
  intro r s t e
  apply nonzero_num (u:=u) h.nz
  apply identify big ((num_deg _ _ _ _ _).trans (by decide)) (by simp)
  intro j
  rw [h.eval_num,e,zero_mul,eval_zero]

lemma Window.combo [Fintype J] (dim : Module.finrank ℚ W≤3) (big : Many q)
    (h : Hyper q a u v) (g : Window n W q a y b) {f : J → ℚ} (m : f∈W) :
    ∃ r s t : ℚ,∀ j,f j=r*castQ q j+s*castQ a j+t*mix q a j :=
  span_three dim g.r.left g.r.right (g.r.mix g.t g.s) (h.indep big) m

#print axioms Hyper.eval_num
#print axioms Hyper.eval_out
#print axioms Hyper.indep
#print axioms Window.combo
end
end SigmaShape

/-! The next prime is proportional to one of the two current primes, an impossibility. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {W : Submodule ℚ (J → ℚ)} {n i k : ℕ}
variable {q a y b : J → ℕ}

open Polynomial

variable {u v : ℚ}

lemma deg_right (u v : ℚ) :
    (outP u v*denP u^2).natDegree≤5 := by
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,den_deg]
  have := out_deg u v
  omega

lemma collapse {r s t R S T : ℚ} (nz : v≠0)
    (pos : numP u v R S T*numP u v r s t^2≠0)
    (eq : numP u v R S T*numP u v r s t^2=outP u v*denP u^2) :
    t=0 ∧ (r=0 ∨ s=0) := by
  have b := deg_right u v
  rw [←eq,degprod pos,natDegree_pow] at b
  have z := drop_top (show (numP u v r s t).natDegree≤2 by omega)
  refine ⟨z,?_⟩
  by_cases d : (numP u v r s t).natDegree≤1
  · exact Or.inl (drop_mid d).1
  obtain ⟨hR,hT⟩ := drop_mid (show (numP u v R S T).natDegree≤1 by omega)
  rw [hT,hR] at pos
  have hs : S≠0 := by
    rintro rfl
    simp [numP] at pos
  have h := congrArg (eval u) eq
  rw [hT,z,eval_mul,eval_pow,num_at,num_at,eval_mul,eval_pow] at h
  simp only [denP,eval_sub,eval_X,eval_C,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero] at h
  by_contra! z'
  exact mul_ne_zero (mul_ne_zero hs nz) (pow_ne_zero 2 (mul_ne_zero z'.2 nz)) h

lemma Window.not_hyper [Fintype J] (dim : Module.finrank ℚ W≤3) (big : Many q)
    (g : Window n W q a y b) (h : Hyper q a u v) : False := by
  obtain ⟨r,s,t,p⟩ := g.combo dim big h g.t.left
  obtain ⟨R,S,T,w⟩ := g.combo dim big h g.t.right
  have ev (j : J) : eval (q j:ℚ) (numP u v R S T*numP u v r s t^2)=
      valQ y b j*(q j-u)^3 := by
    rw [eval_mul,eval_pow,h.eval_num,h.eval_num,←p,←w]
    unfold valQ castQ
    ring
  have eq : numP u v R S T*numP u v r s t^2=outP u v*denP u^2 := by
    apply identify big _ ((deg_right u v).trans (by decide))
    · intro j
      rw [ev,eval_mul,eval_pow,h.eval_out g.s]
      simp only [denP,eval_sub,eval_X,eval_C]
      ring
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow]
    have := num_deg u v R S T
    have := num_deg u v r s t
    omega
  have nz : numP u v R S T*numP u v r s t^2≠0 := by
    intro z
    obtain ⟨j,_,_⟩ := big.twice
    have n := ev j
    rw [z,eval_zero] at n
    have p' : valQ y b j≠0 := by
      unfold valQ
      exact_mod_cast (mul_ne_zero (g.gy.pa j).ne_zero (pow_ne_zero 2 (g.gy.pq j).ne_zero))
    exact mul_ne_zero p' (pow_ne_zero 3 (h.den j)) n.symm
  obtain ⟨ht,hr|hs⟩ := collapse h.nz nz eq
  · exact g.cannot_scale big h r s (Or.inr fun j => by simpa [ht,hr,castQ] using p j)
  · exact g.cannot_scale big h r s (Or.inl fun j => by simpa [ht,hs,castQ] using p j)

theorem Window.scarce [Fintype J] (dim : Module.finrank ℚ W≤3) (hn : 6≤ n)
    (g : Window n W q a y b) : (univ.image q).card≤16 := by
  by_contra! big
  have z := vanish dim hn g.g g.gy big g.r g.t g.s
  rcases classify g.g big z with ⟨A,p,h⟩|⟨S,p,h⟩|⟨u,v,b',h⟩
  · exact g.not_affine dim big p (d:=0) (by norm_num) le_rfl fun j => by simp [h]
  · exact g.not_affine dim big p (d:=-1) le_rfl (by norm_num) fun j => by
      rw [h];ring
  · exact g.not_hyper dim big (show Hyper q a u v from ⟨b',h⟩)

#print axioms collapse
#print axioms Window.not_hyper
#print axioms Window.scarce
end
end SigmaShape

/-! Apply the local bound to an arbitrary set of samples in one rational subspace. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {n i k : ℕ}

structure Chain (n : ℕ) where
  a : ℕ → ℕ
  q : ℕ → ℕ
  box : ∀ i≤5,(a i).Prime ∧ (q i).Prime ∧ a i%3=1 ∧ q i%3=2 ∧
    n< a i ∧ n< q i ∧ a i*q i^2≤ n^5
  step : ∀ i<5, Link (q i) (q (i+1)) (a i) (a (i+1))

abbrev Index := Fin 6 × Fin 3
abbrev Space := Submodule ℚ (Index → ℚ)

def Chain.vec (s : Chain n) : Index → ℚ := fun ⟨i,j⟩ =>
  ![(s.q i:ℚ),(s.a i:ℚ),(s.a i:ℚ)*s.q i^2] j

def base (S : J → Chain n) (i : ℕ) : J → ℕ := fun j => (S j).q i
def cof (S : J → Chain n) (i : ℕ) : J → ℕ := fun j => (S j).a i

def samples (S : J → Chain n) : Matrix J Index ℚ :=
  Matrix.of fun j => (S j).vec

def columns (S : J → Chain n) :=
  Submodule.span ℚ (Set.range (samples S).col)

lemma rank_columns [Fintype J] (S : J → Chain n) {V : Space}
    (d : Module.finrank ℚ V≤3) (m : ∀ j,(S j).vec∈V) :
    Module.finrank ℚ (columns S)≤3 := by
  rw [columns,←Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_row]
  refine (Submodule.finrank_mono ?_).trans d
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact m j

lemma box_samples (S : J → Chain n) (e : i≤5) : Box n (base S i) (cof S i) := by
  have z (j : J) := (S j).box i e
  exact ⟨fun j => (z j).2.1,fun j => (z j).1,fun j => (z j).2.2.2.1,
    fun j => (z j).2.2.1,fun j => (z j).2.2.2.2.2.1,fun j => (z j).2.2.2.2.1,
    fun j => (z j).2.2.2.2.2.2⟩

lemma slice_samples (S : J → Chain n) (e : i≤5) : Slice (columns S) (base S i) (cof S i) := by
  have entry (t : Fin 3) :
      (samples S).col (⟨i,by omega⟩,t)∈columns S :=
    Submodule.subset_span (Set.mem_range_self _)
  exact ⟨entry 0,entry 1,entry 2⟩

lemma step_samples (S : J → Chain n) (e : i<5) :
    Toward (base S i) (cof S i) (base S (i+1)) (cof S (i+1)) :=
  fun j => (S j).step i e

theorem first_three [Fintype J] (hn : 6≤ n) (S : J → Chain n) {V : Space}
    (d : Module.finrank ℚ V≤3) (m : ∀ j,(S j).vec∈V) (hi : i≤2) :
    (univ.image (base S i)).card≤16 := by
  apply Window.scarce (rank_columns S d m) hn (a:=cof S i)
    (y:=base S (i+1)) (b:=cof S (i+1))
  refine ⟨box_samples S (by omega),box_samples S (by omega),
    slice_samples S (by omega),slice_samples S (by omega),step_samples S (by omega),?_⟩
  exact ⟨base S (i+2),cof S (i+2),base S (i+3),cof S (i+3),
    box_samples S (by omega),box_samples S (by omega),slice_samples S (by omega),
    slice_samples S (by omega),step_samples S (by omega),step_samples S (by omega)⟩

#print axioms rank_columns
#print axioms first_three
end
end SigmaShape

/-! The first three bases recover both the entry and the first pair of differences. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {n i k : ℕ}

abbrev Code := ℕ × ℕ × ℕ
abbrev Answer := ℕ × ℤ × ℤ

def Chain.code (s : Chain n) : Code := (s.q 0,s.q 1,s.q 2)
def Chain.answer (s : Chain n) : Answer :=
  (s.a 0*s.q 0^2,(s.q 1:ℤ)-s.q 0,(s.a 1:ℤ)-s.a 0)

lemma Chain.sound (s t : Chain n) (e : s.code=t.code) : s.answer=t.answer := by
  simp only [Chain.code,Prod.mk.injEq] at e
  obtain ⟨e0,e1,e2⟩ := e
  have h := t.step 0 (by decide)
  have g := t.step 1 (by decide)
  have cap := (t.box 0 (by decide)).2.2.2.2.2.2
  rw [←e0,←e1] at h
  rw [←e1,←e2] at g
  rw [←e0] at cap
  have b (i : ℕ) (hi : i≤5) := s.box i hi
  have z := b 0 (by decide)
  have u := b 1 (by decide)
  have v := b 2 (by decide)
  have eq := recover_unique z.2.2.2.2.2.1 u.2.2.2.2.2.1 v.2.2.2.2.2.1
    u.2.1 u.2.2.2.1 v.2.1 v.2.2.2.1 z.2.2.2.2.2.2 cap
    (s.step 0 (by decide)) (s.step 1 (by decide)) h g
  have r : s.a 1=t.a 1 := by
    rw [←eq] at h
    have p : 0< s.q 1^2 := pow_pos u.2.1.pos _
    exact Nat.eq_of_mul_eq_mul_right p
      (Nat.add_right_cancel ((s.step 0 (by decide)).trans h.symm))
  rw [Chain.answer,Chain.answer,eq,e0,e1,r]

noncomputable def decode (n : ℕ) (c : Code) : Answer :=
  if h : ∃ s : Chain n,s.code=c then h.choose.answer else (0,0,0)

lemma Chain.decoded (s : Chain n) : decode n s.code=s.answer := by
  have h : ∃ t : Chain n,t.code=s.code := ⟨s,rfl⟩
  unfold decode
  split
  · exact h.choose.sound s h.choose_spec
  · contradiction

def options (n i : ℕ) (V : Space) : Finset ℕ :=
  (range (n^5+1)).filter (fun x => ∃ s : Chain n,s.vec∈V ∧ s.q i=x)

lemma Chain.mem_options {V : Space} (s : Chain n) (m : s.vec∈V) (g : i≤5) :
    s.q i∈options n i V := by
  refine mem_filter.mpr ⟨mem_range.mpr ?_,s,m,rfl⟩
  obtain ⟨pa,pq,_,_,_,_,h⟩ := s.box i g
  have h' : s.q i≤ s.a i*s.q i^2 := by
    simpa using Nat.mul_le_mul (show 1≤ s.a i from pa.pos)
      (Nat.le_self_pow (by decide : 2≠0) (s.q i))
  omega

theorem few_options (hn : 6≤ n) {V : Space} (d : Module.finrank ℚ V≤3) (hi : i≤2) :
    (options n i V).card≤16 := by
  let U := options n i V
  have h (x : U) : ∃ s : Chain n,s.vec∈V ∧ s.q i=x.val := (mem_filter.mp x.property).2
  choose S m eq using h
  refine (card_le_card ?_).trans (first_three hn S d m hi)
  intro x hx
  exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,eq _⟩

#print axioms Chain.sound
#print axioms Chain.decoded
#print axioms few_options
end
end SigmaShape

/-! A uniform list of starts and first differences on a rational space of dimension at most three. -/

namespace SigmaShape
noncomputable section
open Finset
open scoped Classical

variable {J : Type} {n i k : ℕ}

def answers (n : ℕ) (V : Space) : Finset Answer :=
  ((options n 0 V) ×ˢ ((options n 1 V) ×ˢ (options n 2 V))).image (decode n)

theorem card_answers (hn : 6≤ n) {V : Space} (d : Module.finrank ℚ V≤3) :
    (answers n V).card≤4096 := by
  refine card_image_le.trans ?_
  rw [card_product,card_product]
  exact Nat.mul_le_mul (few_options hn d (by decide))
    (Nat.mul_le_mul (few_options hn d (by decide)) (few_options hn d (by decide)))

theorem listed {V : Space} (s : Chain n) (m : s.vec∈V) : s.answer∈answers n V := by
  refine mem_image.mpr ⟨s.code,?_,s.decoded⟩
  exact mem_product.mpr ⟨s.mem_options m (by decide),
    mem_product.mpr ⟨s.mem_options m (by decide),s.mem_options m (by decide)⟩⟩

def readSix (q a : ℕ → ℕ) : Index → ℚ := fun ⟨i,j⟩ =>
  ![(q i:ℚ),(a i:ℚ),(a i:ℚ)*q i^2] j

def Good (n : ℕ) (q a : ℕ → ℕ) :=
  (∀ i≤5,(a i).Prime ∧ (q i).Prime ∧ a i%3=1 ∧ q i%3=2 ∧
    n< a i ∧ n< q i ∧ a i*q i^2≤ n^5) ∧
  (∀ i<5,a (i+1)*q (i+1)^2+1=(a i+1)*(q i^2+q i+1))

theorem three_dimensions (hn : 6≤ n) {V : Space} (d : Module.finrank ℚ V≤3) :
    ∃ S : Finset (ℕ × ℤ × ℤ), S.card≤4096 ∧
      ∀ q a : ℕ → ℕ, Good n q a → readSix q a∈V →
        (a 0*q 0^2,(q 1:ℤ)-q 0,(a 1:ℤ)-a 0)∈S := by
  refine ⟨answers n V,card_answers hn d,?_⟩
  intro q a t m
  exact listed (V:=V) (n:=n) ⟨a,q,t.1,t.2⟩ m

theorem collection (hn : 6≤ n) (L : Finset Space) (d : ∀ V∈L,Module.finrank ℚ V≤3) :
    ∃ S : Finset (ℤ × ℤ), S.card≤ L.card*4096 ∧
      ∀ q a : ℕ → ℕ, Good n q a → (∃ V∈L,readSix q a∈V) →
        ((q 1:ℤ)-q 0,(a 1:ℤ)-a 0)∈S := by
  refine ⟨(L.biUnion (answers n)).image Prod.snd,?_,?_⟩
  · refine card_image_le.trans (card_biUnion_le.trans ?_)
    exact (sum_le_sum (fun i hi => card_answers hn (d i hi))).trans
      (by simp)
  rintro q a t ⟨V,h,m⟩
  exact mem_image.mpr ⟨(a 0*q 0^2,(q 1:ℤ)-q 0,(a 1:ℤ)-a 0),
    mem_biUnion.mpr ⟨V,h,listed (V:=V) (n:=n) ⟨a,q,t.1,t.2⟩ m⟩,rfl⟩

#print axioms card_answers
#print axioms listed
#print axioms three_dimensions
#print axioms collection
end
end SigmaShape
