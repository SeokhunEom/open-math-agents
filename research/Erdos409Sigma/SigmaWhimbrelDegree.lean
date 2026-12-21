import SigmaAvocetAll

/-! A strict degree-ratio obstruction for polynomial parametrizations of the two-square support condition. -/

/- A square minus a polynomial must have sufficiently many different roots. -/

namespace SigmaWhimbrel
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V Y Z H : ℂ[X]} {m n d k : ℕ}

def cross (Y Z : ℂ[X]) := 2*derivative Y*Z-Y*derivative Z

lemma cross_ne (y : 0< Y.natDegree) (z : 0< Z.natDegree)
    (h : Z.natDegree < 2*Y.natDegree) : cross Y Z ≠0 := by
  intro t
  have i := congrArg leadingCoeff (sub_eq_zero.mp (show 2*derivative Y*Z-Y*derivative Z=0 from t))
  rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_derivative,
    leadingCoeff_derivative,show leadingCoeff (2 : ℂ[X])=2 by rw [show (2 : ℂ[X])=C (2:ℂ) by rw [map_ofNat],leadingCoeff_C]] at i
  have g : (2:ℂ)*Y.natDegree=Z.natDegree := by
    apply mul_left_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt y))
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt z)))
    linear_combination i
  exact (ne_of_gt h) (by exact_mod_cast g)

lemma cross_div (g : F=Y^2-Z) (d : F∣derivative F*H) :
    F∣cross Y Z*H := by
  have j : cross Y Z*H=Y*(derivative F*H)-F*(2*derivative Y*H) := by
    rw [g,pow_two,map_sub,derivative_mul,cross]
    ring
  rw [j]
  exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_right ..)

theorem degree_gap (f : F ≠0) (s : ∀ z,IsRoot F z → IsRoot H z) (g : F=Y^2-Z)
    (y : 0< Y.natDegree) (z : 0< Z.natDegree) (h : Z.natDegree < 2*Y.natDegree)
    (u : H≠0) : F.natDegree < Y.natDegree+Z.natDegree+H.natDegree := by
  have d := cross_div g ((isRoot_of_isRoot_iff_dvd_derivative_mul f).mp s)
  have t := natDegree_le_of_dvd d (mul_ne_zero (cross_ne y z h) u)
  apply t.trans_lt
  apply natDegree_mul_le.trans_lt
  have a : (cross Y Z).natDegree < Y.natDegree+Z.natDegree := by
    apply (natDegree_sub_le _ _).trans_lt
    apply max_lt
    · apply natDegree_mul_le.trans_lt
      apply Nat.add_lt_add_right
      exact
        (natDegree_mul_le (p:=(2:ℂ[X])) (q:=derivative Y)).trans_lt
          (show (2:ℂ[X]).natDegree+(derivative Y).natDegree< Y.natDegree by
            simp only [natDegree_ofNat,zero_add]
            exact (natDegree_derivative_le _).trans_lt (by omega))
    · exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left
        ((natDegree_derivative_le _).trans_lt (by omega)) _)
  omega

#print axioms cross
#print axioms cross_ne
#print axioms cross_div
#print axioms degree_gap
end
end SigmaWhimbrel

/- The degrees in the completed square and the seven allowed values of the first polynomial. -/

namespace SigmaWhimbrel
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V Y Z H : ℂ[X]} {m n d k : ℕ}

def phi (P : ℂ[X]) := P^2+P+1
def off (P R : ℂ[X]) := 2*(P+1)*R+phi P
def disc (P : ℂ[X]) := phi P*(phi P-4*(P+1))
def rootsAt (P : ℂ[X]) := (P+1)*(P^2+1)*(P^4+1)

lemma one (u : 0< P.natDegree) : (P+1).natDegree=P.natDegree :=
  natDegree_add_eq_left_of_natDegree_lt (by simpa using u)

lemma step (u : 0< P.natDegree) : (phi P).natDegree=2*P.natDegree := by
  have a : (P^2+P).natDegree=2*P.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),natDegree_pow]
  exact (one (by rw [a];omega : 0<(P^2+P).natDegree)).trans a

lemma positive_ne {f : ℂ[X]} (h : 0 < f.natDegree) : f≠0 := ne_zero_of_natDegree_gt h

lemma degrees (u : 0< P.natDegree) (v : P.natDegree< R.natDegree) :
    (off P R).natDegree=P.natDegree+R.natDegree ∧
    (disc P).natDegree=4*P.natDegree ∧ (rootsAt P).natDegree=7*P.natDegree := by
  have c : (P+1).natDegree=P.natDegree := one u
  have b : (P+1)≠0 := positive_ne (by omega)
  have a : (2*(P+1)).natDegree=P.natDegree := by
    rw [natDegree_mul (by norm_num) b,natDegree_ofNat,c,zero_add]
  have r : (2*(P+1)*R).natDegree=P.natDegree+R.natDegree := by
    rw [natDegree_mul (positive_ne (by omega)) (positive_ne (by omega)),a]
  have f := step u
  refine ⟨(natDegree_add_eq_left_of_natDegree_lt (by omega : (phi P).natDegree<
    (2*(P+1)*R).natDegree)).trans r,?_,?_⟩
  · have l : (4*(P+1)).natDegree=P.natDegree := by
      rw [natDegree_mul (by norm_num) b,natDegree_ofNat,c,zero_add]
    have h : (phi P-4*(P+1)).natDegree=2*P.natDegree :=
      (natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans f
    unfold disc
    rw [natDegree_mul (positive_ne (by omega)) (positive_ne (by omega))]
    omega
  have j : (P^2+1).natDegree=2*P.natDegree := by
    rw [one (by rw [natDegree_pow];omega),natDegree_pow]
  have k : (P^4+1).natDegree=4*P.natDegree := by
    rw [one (by rw [natDegree_pow];omega),natDegree_pow]
  have l : P^2+1 ≠0 := positive_ne (by omega)
  have h : P^4+1 ≠0 := positive_ne (by omega)
  rw [rootsAt,natDegree_mul (mul_ne_zero b l) h,natDegree_mul b l]
  omega

#print axioms phi
#print axioms off
#print axioms disc
#print axioms rootsAt
#print axioms degrees
end
end SigmaWhimbrel

/- The degree ratio is strictly below ten, including the endpoint excluded by differentiation. -/

namespace SigmaWhimbrel
noncomputable section
open Polynomial
open scoped Classical
variable {P R F G J U V Y Z H : ℂ[X]} {m n d k : ℕ}

def fiber (P R : ℂ[X]) := (P+1)*R^2+phi P*(R+1)

lemma split (P R : ℂ[X]) :
    4*(P+1)*fiber P R=off P R^2-disc P := by
  unfold fiber off disc
  ring

lemma include_roots (h : ∀ z,IsRoot (fiber P R) z → (P.eval z)^8=1 ∧ P.eval z≠1) :
    ∀ z,IsRoot (4*(P+1)*fiber P R) z → IsRoot (rootsAt P) z := by
  intro z u
  simp only [IsRoot.def,rootsAt,eval_mul,eval_add,eval_pow,eval_one,eval_ofNat] at u ⊢
  rcases mul_eq_zero.mp u with l|l
  · rw [show P.eval z+1=0 from (mul_eq_zero.mp l).resolve_left (by norm_num)]
    ring
  obtain ⟨i,j⟩ := h z l
  apply mul_left_cancel₀ (sub_ne_zero.mpr j)
  linear_combination i

theorem ratio (u : 0< P.natDegree) (v : P.natDegree< R.natDegree)
    (h : ∀ z,IsRoot (fiber P R) z → (P.eval z)^8=1 ∧ P.eval z≠1) :
    R.natDegree < 10*P.natDegree := by
  obtain ⟨y,z,b⟩ := degrees u v
  have a : (4*(P+1)*fiber P R).natDegree=2*(P.natDegree+R.natDegree) := by
    rw [split,natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow];omega),
      natDegree_pow,y]
  have t := degree_gap (positive_ne (by omega)) (include_roots h) (split P R)
    (by omega) (by omega) (by omega) (positive_ne (by omega))
  omega

#print axioms fiber
#print axioms split
#print axioms include_roots
#print axioms ratio
end
end SigmaWhimbrel

/- Two-sided degree bounds for polynomial parametrizations with large integral values. -/

namespace SigmaWhimbrel
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many gap Torsion torsion Large Possible Allowed other dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma at_complex (h : Torsion (gap P R) P R)
    (u : 0< P.natDegree) (v : P.natDegree< R.natDegree) :
    R.natDegree<10*P.natDegree := by
  have z (G : ℚ[X]) : (G.map ι).natDegree=G.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective ι) _
  rw [←z P,←z R]
  refine ratio (by rw [z];exact u) (by rw [z,z];exact v) ?_
  intro x a
  have e : aeval x (gap P R)=0 := by
    simpa only [IsRoot.def,fiber,phi,eval_add,eval_mul,eval_pow,eval_one,
      eval_map_algebraMap,gap,map_add,map_mul,map_pow,map_one] using a
  simpa only [eval_map_algebraMap] using And.intro (h x e).1 (h x e).2.1

lemma strict (he : Escape) (l : 0< P.natDegree) (v : R.natDegree≥10*P.natDegree) :
    ¬Many P R := by
  intro w
  exact v.not_gt (at_complex (torsion he w) l (by omega))

lemma cut (he : Escape) (l : 0< P.natDegree) (v : R.natDegree≥10*P.natDegree) (c : b≠0) :
    ∃ K : ℕ,∀ q r : ℕ,K≤ q → Pair q r → ∀ t : ℕ,P.eval (b*t)=q → R.eval (b*t)≠r := by
  by_contra! h
  apply strict he (P:=dilate b P) (R:=dilate b R)
    (by rw [dilate_deg c];exact l) (by rw [dilate_deg c,dilate_deg c];exact v)
  intro N
  obtain ⟨K,s⟩ := SigmaAvocet.onward P b N
  obtain ⟨q,r,u,w,t,d,e⟩ := h K
  exact ⟨t,s _ u _ d,q,r,w,by rwa [dilate_eval],by rwa [dilate_eval]⟩

lemma allow (he : Escape) (w : Large P R) : R.natDegree<10*P.natDegree := by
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

def Narrow (P R : ℚ[X]) := Allowed P R ∧ R.natDegree<10*P.natDegree ∧ P.natDegree<10*R.natDegree

theorem narrow (he : Escape) (w : Large P R) : Narrow P R :=
  ⟨SigmaAvocet.restricted he w,allow he w,allow he (other w)⟩

#print axioms at_complex
#print axioms strict
#print axioms cut
#print axioms allow
#print axioms Narrow
#print axioms narrow
end
end SigmaWhimbrel

/- Apply rational lattice separation with the strict bound on both degree ratios. -/

namespace SigmaWhimbrel
noncomputable section
open Polynomial
open scoped Classical
open SigmaSora (Pair Escape)
open SigmaAvocet (Many gap Torsion torsion Large Possible Allowed other dilate dilate_eval dilate_deg)
variable {P R F G A B : ℚ[X]} {b : ℚ} {m n k : ℕ}
local notation "ι" => algebraMap ℚ ℂ

lemma bound (he : Escape) (h : ¬Narrow P R) :
    ∃ N : ℕ,∀ q r : ℕ,N≤ q → N≤ r → Pair q r → ∀ x : ℚ,P.eval x=q → R.eval x≠r := by
  by_contra! t
  exact h (narrow he t)

lemma apart (he : Escape) (h : ¬Narrow P R) (b : ℚ) :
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

lemma along (he : Escape) (j : A≠0) (h : ¬Narrow P (B/A)) (c : b≠0) :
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

theorem separated (he : Escape) (j : A≠0) (h : ¬Narrow P (B/A)) :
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
end SigmaWhimbrel
