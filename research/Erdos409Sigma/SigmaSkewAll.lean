import SigmaSieveAll
import SigmaFlatAll
import Mathlib

/-! When the discriminant vanishes, the cubic has a rational repeated root. Both the double and triple root formulas use the same linear remainder. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}

section
variable {K : Type} [CommRing K]

def f (A B C D t : K) := A*t^3+B*t^2+C*t+D
def df (A B C t : K) := 3*A*t^2+2*B*t+C
def delta (A B C D : K) :=
  B^2*C^2-4*A*C^3-4*B^3*D-27*A^2*D^2+18*A*B*C*D
end

theorem double {A B C D : ℚ} (ha : A ≠ 0) (hd : delta A B C D = 0) :
    ∃ w : ℚ, ∀ t : ℚ, f A B C D t=(t-w)^2*(A*t+B+2*A*w) := by
  let R := B^2-3*A*C
  let S := 9*A*D-B*C
  have e : 3*A*S^2+4*B*S*R+4*C*R^2=0 := by
    unfold R S
    unfold delta at hd
    linear_combination -9*A*hd
  have d : ∃ w : ℚ, 2*R*w=S ∧ df A B C w=0 := by
    by_cases h : R=0
    · rw [h] at e
      simp [ha] at e
      refine ⟨-B/(3*A),by rw [h, e]; ring,?_⟩
      unfold df
      field_simp
      unfold R at h
      linear_combination -h
    refine ⟨S/(2*R),by field_simp,?_⟩
    unfold df
    field_simp
    linear_combination e
  obtain ⟨w,l,q⟩ := d
  have z : f A B C D w=0 := by
    apply (mul_eq_zero.mp (show 9*A*f A B C D w=0 from ?_)).resolve_left (by positivity)
    unfold R S at l
    unfold df at q
    unfold f
    linear_combination (3*A*w+B)*q-l
  refine ⟨w,fun t => ?_⟩
  unfold f at *
  unfold df at q
  linear_combination z+(t-w)*q

#print axioms double
end
end SigmaSkew

/-! Clearing the rational root in primitive coordinates introduces no exceptional primes, even at primes dividing the leading coefficient. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}

def line (w : ℚ) (t : ℤ) := (w.den:ℤ)*t-w.num
def Split (A B C D : ℤ) (w : ℚ) :=
  ∀ t : ℚ, f (A:ℚ) B C D t=(t-w)^2*(A*t+B+2*A*w)

lemma split_of_zero (ha : A ≠ 0) (h : delta A B C D = 0) :
    ∃ w : ℚ, Split A B C D w := by
  apply double (by exact_mod_cast ha)
  unfold delta at *
  exact_mod_cast h

lemma square {w : ℚ} (e : Split A B C D w) (t : ℤ) :
    line w t ^ 2 ∣ f A B C D t := by
  have co : IsCoprime (line w t) (w.den:ℤ) :=
    Rat.isCoprime_num_den w |>.neg_left |>.mul_add_left_left t
  apply (co.pow (m:=2) (n:=3)).dvd_of_dvd_mul_left
  refine ⟨w.den*A*t+w.den*B+2*A*w.num,?_⟩
  have hh := e t
  rw [←Rat.num_div_den w] at hh
  have ne : (w.den:ℚ) ≠ 0 := by exact_mod_cast w.den_nz
  unfold line f
  unfold f at hh
  apply Int.cast_injective (α:=ℚ)
  push_cast
  rw [hh]
  field_simp

lemma prime_square {m : ℕ} (p : r.Prime) (j : b.Prime)
    (d : m^2 ∣ b*r^2) : m=1 ∨ m=r := by
  by_cases e : r∣m
  · obtain ⟨k,rfl⟩ := e
    rw [mul_pow,mul_comm b] at d
    have w : k*k ∣ b := by
      rw [←sq]
      exact (Nat.mul_dvd_mul_iff_left (pow_pos p.pos 2)).mp d
    simp [Nat.isUnit_iff.mp (j.squarefree k w)]
  have co := (p.coprime_iff_not_dvd.mpr e).symm
  have g := (co.pow 2 2).dvd_of_dvd_mul_right d
  rw [sq] at g
  exact .inl (Nat.isUnit_iff.mp (j.squarefree m g))

theorem identify {w : ℚ} (e : Split A B C D w) (g : Step N q a r b)
    (i : f A B C D x=(↑(b*r^2):ℤ)) :
    (line w x).natAbs=1 ∨ (line w x).natAbs=r := by
  have d := Int.natAbs_dvd_natAbs.mpr (square e x)
  rw [i,Int.natAbs_pow,Int.natAbs_natCast] at d
  exact prime_square g.dst.qp g.dst.ap d

#print axioms split_of_zero
#print axioms square
#print axioms identify
end
end SigmaSkew

/-! On any line with nonzero rational slope, ordering by the first coordinate gives a nonnegative integral parameter with the primitive tangent vector. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}

abbrev Pair := ℕ × ℕ
def On (m z : ℚ) (p : Pair) := (p.2:ℚ)=m*p.1+z

structure Frame where
  Q : ℕ
  H : ℕ
  m : ℚ

def Fits (g : Frame) (t : ℕ) (p : Pair) : Prop :=
  p.1=g.Q+g.m.den*t ∧ (p.2:ℤ)=g.H+g.m.num*t

lemma param (e : On m z (Q,H)) (d : On m z (q,a)) (l : Q ≤ q) :
    ∃ t : ℕ, Fits ⟨Q,H,m⟩ t (q,a) := by
  change (H:ℚ)=m*Q+z at e
  change (a:ℚ)=m*q+z at d
  have em : m*m.den=m.num := (div_eq_iff (by exact_mod_cast m.den_nz : (m.den:ℚ)≠0)).mp
    (Rat.num_div_den m) |>.symm
  have j : (m.den:ℤ)*(a-H)=m.num*(↑(q-Q):ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    push_cast [l]
    rw [e,d,←em]
    ring
  have v := (Rat.isCoprime_num_den m).symm.dvd_of_dvd_mul_left (z:=(↑(q-Q):ℤ)) ⟨(a:ℤ)-H,j.symm⟩
  obtain ⟨t,ht⟩ := Int.ofNat_dvd.mp v
  refine ⟨t,show q=Q+m.den*t by omega,?_⟩
  rw [ht,Nat.cast_mul] at j
  change (a:ℤ)=H+m.num*t
  apply mul_left_cancel₀ (show (m.den:ℤ)≠0 by exact_mod_cast m.den_nz)
  linear_combination j

variable {g : Frame} {p y' : Pair}

lemma Fits.unique (e : Fits g t p) (d : Fits g t y') : p=y' :=
  Prod.ext (e.1.trans d.1.symm) (by exact_mod_cast e.2.trans d.2.symm)

lemma Fits.slope (e : Fits g t p) : ((p.1:ℤ)-g.Q).natAbs=g.m.den*t ∧
    ((p.2:ℤ)-g.H).natAbs=g.m.num.natAbs*t := by
  rw [e.1,e.2]
  simp [Int.natAbs_mul]

#print axioms param
#print axioms Fits.unique
#print axioms Fits.slope
end
end SigmaSkew

/-! Selecting either orientation of the two primes bounds the primitive parameter by the range of the smaller prime, even for negative slopes. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

def Sector (j : Bool) (p : Pair) := if j then p.1 ≤ p.2 else p.2 ≤ p.1

def Box (N : ℕ) (g : Frame) : Prop :=
  g.Q ≤ N^3 ∧ g.H ≤ N^3 ∧ g.m.den ≤ N^3 ∧ g.m.num.natAbs ≤ N^3

lemma power (e : Row N q a) : q ≤ N^3 :=
  e.base.trans (Nat.pow_le_pow_right e.scale (by decide))

lemma sizeG (d : Row N g.Q g.H) (e : Row N p.1 p.2)
    (f : Fits g t p) (w : p ≠ (g.Q,g.H)) : Box N g := by
  have pt : 0 < t := by
    by_contra! l
    have r : Fits g 0 (g.Q,g.H) := by simp [Fits]
    rw [show t=0 by omega] at f
    exact w (f.unique r)
  obtain ⟨s,r⟩ := f.slope
  have a := power d
  have b := d.other
  have c := power e
  have h := e.other
  refine ⟨a,b,(Nat.le_mul_of_pos_right _ pt).trans ?_,(Nat.le_mul_of_pos_right _ pt).trans ?_⟩
  · rw [←s]
    omega
  rw [←r]
  omega

lemma min_pow (e : Row N q a) : min q a ^ 3 ≤ N^5 := by
  rw [show 3=2+1 by rfl, pow_succ']

  exact (Nat.mul_le_mul (min_le_right _ _) (Nat.pow_le_pow_left (min_le_left _ _) 2)).trans e.cap

lemma fits_t {j : Bool} (nm : g.m≠0)
    (d : Row N g.Q g.H) (l : Sector j (g.Q,g.H))
    (e : Row N p.1 p.2) (r : Sector j p)
    (f : Fits g t p) : t^3 ≤ N^5 := by
  obtain ⟨u,v⟩ := f.slope
  have c := Nat.le_mul_of_pos_left t g.m.den_pos
  have a := Nat.le_mul_of_pos_left t (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr nm))
  have k := min_pow e
  have h := min_pow d
  cases j <;> simp only [Sector, Bool.false_eq_true, ite_false, ite_true] at l r
  · rw [min_eq_right l] at h
    rw [min_eq_right r] at k
    rcases le_total p.2 g.H with s|s
    · exact (Nat.pow_le_pow_left (show t ≤ g.H by omega) 3).trans h
    exact (Nat.pow_le_pow_left (show t ≤ p.2 by omega) 3).trans k
  have fe := f.1
  rw [min_eq_left r] at k
  exact (Nat.pow_le_pow_left (show t ≤ p.1 by omega) 3).trans k

#print axioms sizeG
#print axioms min_pow
#print axioms fits_t
end
end SigmaSkew

/-! The cubic giving the next term has integral coefficients. Its homogeneous term never vanishes on a line of nonzero slope. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

namespace Frame
variable (g : Frame)
def U : ℤ := g.m.den
def V : ℤ := g.m.num
def lead := g.V*g.U^2
def quad := (g.H+1:ℤ)*g.U^2+g.V*(2*g.Q+1)*g.U
def lin := (g.H+1:ℤ)*(2*g.Q+1)*g.U+g.V*((g.Q:ℤ)^2+g.Q+1)
def cst := (g.H+1:ℤ)*((g.Q:ℤ)^2+g.Q+1)-1
def poly := f g.lead g.quad g.lin g.cst
def slope := df g.lead g.quad g.lin
def disc := delta g.lead g.quad g.lin g.cst

lemma primitive : IsCoprime g.V g.U := g.m.isCoprime_num_den
lemma pos : 0 < g.U := by unfold U; exact_mod_cast g.m.den_pos
lemma leading (h : g.m≠0) : g.lead≠0 :=
  mul_ne_zero (Rat.num_ne_zero.mpr h) (pow_ne_zero _ g.pos.ne')

lemma expand (k : ℚ) :
    f (g.lead:ℚ) g.quad g.lin g.cst k =
      (g.H+g.V*k+1)*SigmaFlat.norm (g.Q+g.U*k)-1 := by
  unfold lead quad lin cst SigmaFlat.norm f
  push_cast
  ring

lemma evaluate (u : Fits g t (q,a)) (e : Step N q a r b) :
    g.poly t = (↑(b*r^2):ℤ) := by
  have qx : (q:ℤ)=g.Q+g.U*t := by unfold U; exact_mod_cast u.1
  have ax : (a:ℤ)=g.H+g.V*t := u.2
  have j := e.cast
  unfold SigmaThreeMin.phi at j
  push_cast at j
  rw [ax,qx] at j
  unfold poly f lead quad lin cst
  push_cast
  linear_combination -j
end Frame

#print axioms Frame.leading
#print axioms Frame.expand
#print axioms Frame.evaluate
end
end SigmaSkew

/-! Coarse heights suffice. They will only enter the threshold in the square divisor estimate and the number of prime factors to discard. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

def Ht (N e : ℕ) (x : ℤ) := x.natAbs ≤ N^e
namespace Ht
variable {i j : ℕ}

lemma up (v : Ht N i x) (n : 2 ≤ N) (b : i ≤ j) : Ht N j x :=
  le_trans v (Nat.pow_le_pow_right (by omega) b)

lemma mul (a : Ht N i x) (b : Ht N j y) : Ht N (i+j) (x*y) := by
  unfold Ht
  rw [Int.natAbs_mul,pow_add]
  exact Nat.mul_le_mul a b

lemma power (a : Ht N i x) (k : ℕ) : Ht N (i*k) (x^k) := by
  unfold Ht
  rw [Int.natAbs_pow,pow_mul]
  exact Nat.pow_le_pow_left a _

lemma add (a : Ht N i x) (b : Ht N j y) (n : 2 ≤ N) : Ht N (max i j+1) (x+y) := by
  unfold Ht
  rw [pow_succ]
  refine (Int.natAbs_add_le _ _).trans ?_
  apply le_trans _ (Nat.mul_le_mul_left _ n)
  rw [mul_two]
  exact Nat.add_le_add (a.up n (le_max_left _ _)) (b.up n (le_max_right _ _))

lemma sub (a : Ht N i x) (b : Ht N j y) (n : 2 ≤ N) : Ht N (max i j+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (show Ht N j (-y) by simpa [Ht] using b) n

lemma of_nat (e : t ≤ N^i) : Ht N i (t:ℤ) := by simpa [Ht]

lemma const (n : 27 ≤ N) (h : x.natAbs ≤ 27) : Ht N 1 x := by
  unfold Ht
  rw [pow_one]
  exact h.trans n
end Ht

lemma coeff_height (n : 27 ≤ N) (h : Box N g) :
    Ht N 16 g.lead ∧ Ht N 16 g.quad ∧ Ht N 16 g.lin ∧ Ht N 16 g.cst := by
  obtain ⟨q,a,d,v⟩ := h
  have u : Ht N 3 g.U := Ht.of_nat d
  have b : Ht N 3 g.V := v
  have k := Ht.of_nat q
  have l : 2 ≤ N := by omega
  have o := Ht.const (x:=1) n (by decide)
  have j := (Ht.of_nat a).add o l
  have m := (((Ht.const (x:=2) n (by decide)).mul k).add o l)
  have p := (((k.power 2).add k l).add o l)
  exact ⟨(b.mul (u.power 2)).up l (by decide),
    ((j.mul (u.power 2)).add ((b.mul m).mul u) l).up l (by decide),
    (((j.mul m).mul u).add (b.mul p) l).up l (by decide),
    ((j.mul p).sub o l).up l (by decide)⟩

lemma disc_height (n : 27 ≤ N) (h : Box N g) : g.disc.natAbs ≤ N^80 := by
  obtain ⟨a,b,c,d⟩ := coeff_height n h
  have l : 2 ≤ N := by omega
  have x := (b.power 2).mul (c.power 2)
  have y := ((Ht.const (x:=4) n (by decide)).mul a).mul (c.power 3)
  have z := ((Ht.const (x:=4) n (by decide)).mul (b.power 3)).mul d
  have w := ((Ht.const (x:=27) n (by decide)).mul (a.power 2)).mul (d.power 2)
  have t := ((((Ht.const (x:=18) n (by decide)).mul a).mul b).mul c).mul d
  exact ((((x.sub y l).sub z l).sub w l).add t l).up l (j:=80) (by decide)

#print axioms coeff_height
#print axioms disc_height
end
end SigmaSkew

/-! A primitive direction prevents the entire cubic from disappearing modulo a prime. The argument also covers primes dividing either component of the direction. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

open Polynomial

def fp (g : Frame) (r : ℕ) : Polynomial (ZMod r) :=
  Polynomial.C (g.lead:ZMod r)*X^3+Polynomial.C (g.quad:ZMod r)*X^2+
    Polynomial.C (g.lin:ZMod r)*X^1+Polynomial.C (g.cst:ZMod r)

lemma degree (g : Frame) (r : ℕ) : (fp g r).natDegree ≤ 3 := by
  unfold fp
  apply natDegree_add_le_of_degree_le _ (by simp)
  apply natDegree_add_le_of_degree_le _ ((natDegree_C_mul_X_pow_le _ _).trans (by decide))
  exact natDegree_add_le_of_degree_le (natDegree_C_mul_X_pow_le _ _)
    ((natDegree_C_mul_X_pow_le _ _).trans (by decide))

lemma nonzero (g : Frame) (r : ℕ) [Fact r.Prime] : fp g r ≠ 0 := by
  intro e
  have a := congrArg (fun p => Polynomial.coeff p 3) e
  have b := congrArg (fun p => Polynomial.coeff p 2) e
  have c := congrArg (fun p => Polynomial.coeff p 1) e
  have d := congrArg (fun p => Polynomial.coeff p 0) e
  simp only [fp, coeff_add, coeff_C_mul_X_pow, coeff_C, coeff_zero] at a b c d
  norm_num [Frame.lead,Frame.quad,Frame.lin,Frame.cst] at a b c d
  have co := g.primitive.map (Int.castRingHom (ZMod r))
  change IsCoprime (g.V:ZMod r) (g.U:ZMod r) at co
  by_cases u : (g.U:ZMod r)=0
  · have v : (g.V:ZMod r)≠0 := by
      intro z
      simp [z,u] at co
    simp [u,v] at c
    simp [c] at d
  have v : (g.V:ZMod r)=0 := a.resolve_right u
  simp [v,u] at b
  simp [b] at d

theorem roots (g : Frame) (pr : r.Prime) (l : N < r) {S : Finset ℕ}
    (s : ∀ i∈S, t ≤ i ∧ i ≤ t+N ∧ (r:ℤ)∣g.poly i) :
    S.card ≤ 3 := by
  let _ : Fact r.Prime := ⟨pr⟩
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (fp g r)).trans (degree g r)))
  apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod r))
  · intro i h
    have a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (s i h).2.2
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (nonzero g r)]
    unfold Polynomial.IsRoot
    simpa [fp,Frame.poly,f] using a
  intro i h j k v
  obtain ⟨a,b,_⟩ := s i h
  obtain ⟨c,d,_⟩ := s j k
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp v).eq_of_abs_lt (abs_lt.mpr (by omega))

#print axioms nonzero
#print axioms roots
end
end SigmaSkew

/-! A root of both the polynomial and its formal derivative is charged to the discriminant. Its prime factors above the scale give at most 240 inputs in each window. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

lemma disc_of_root {K : Type} [CommRing K] {A B C D t : K}
    (e : f A B C D t=0) (d : df A B C t=0) : delta A B C D=0 := by
  have h : C = -3*A*t^2-2*B*t := by unfold df at d;linear_combination d
  have q : D = -A*t^3-B*t^2-C*t := by unfold f at e;linear_combination e
  unfold delta
  rw [q,h]
  ring

lemma discrim (u : (r:ℤ)∣g.poly i) (v : (r:ℤ)∣g.slope i) :
    (r:ℤ)∣g.disc := by
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at u v ⊢
  unfold Frame.disc delta
  push_cast
  apply disc_of_root (t:=(i:ZMod r))
  · simpa [Frame.poly,f] using u
  simpa [Frame.slope,df] using v

lemma large_factors {N m M : ℕ} (n : 1 < N) (nz : 0 < m) (bound : m ≤ N^M) :
    (m.primeFactors.filter (N < ·)).card ≤ M := by
  let A := m.primeFactors.filter (N < ·)
  have r : ∏ p ∈ A, p ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset A m.primeFactors id (filter_subset _ _))
      (Nat.prod_primeFactors_dvd m)
  apply (Nat.pow_le_pow_iff_right n).mp
  calc
    N^A.card = ∏ _p ∈ A, N := (prod_const N).symm
    _ ≤ ∏ p ∈ A, p := prod_le_prod (fun p t => le_of_lt (show N < p from (mem_filter.mp t).2))
    _ ≤ m := Nat.le_of_dvd nz r
    _ ≤ N^M := bound

def Critical (g : Frame) (N i : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ N < r ∧ (r:ℤ)∣g.poly i ∧ (r:ℤ)∣g.slope i

theorem critical (n : 27 ≤ N) (b : Box N g) (h : g.disc≠0)
    (S : Finset ℕ) (d : ∀ i∈S, t ≤ i ∧ i ≤ t+N ∧ Critical g N i) : S.card ≤ 240 := by
  let R := g.disc.natAbs.primeFactors.filter (N < ·)
  have count : R.card ≤ 80 := large_factors (by omega) (Int.natAbs_pos.mpr h) (disc_height n b)
  let D (r : ℕ) := S.filter (fun i : ℕ => (r:ℤ)∣g.poly i)
  have cover : S ⊆ R.biUnion D := by
    intro i hi
    obtain ⟨_,_,r,pr,k,x,y⟩ := d i hi
    have z := Int.natAbs_dvd_natAbs.mpr (discrim x y)
    rw [Int.natAbs_natCast] at z
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨pr,z,Int.natAbs_ne_zero.mpr h⟩,k⟩,mem_filter.mpr ⟨hi,x⟩⟩
  refine (card_le_card cover).trans ((card_biUnion_le_card_mul _ _ 3 ?_).trans (by omega))
  intro r k
  have e := mem_filter.mp k
  apply roots g (Nat.mem_primeFactors.mp e.1).1 e.2 (t:=t)
  intro i hi
  have u := mem_filter.mp hi
  exact ⟨(d i u.1).1,(d i u.1).2.1,u.2⟩

#print axioms discrim
#print axioms critical
end
end SigmaSkew

/-! Each signed coefficient is a difference of positive parameters. Use one fixed polynomial for all possible choices of the input line. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

open MvPolynomial SigmaSieve

abbrev Labels := Fin 4 × Bool
abbrev MP := MvPolynomial (Option Labels) ℤ
def varC (j : Fin 4) : MP := X (some (j,true))-X (some (j,false))
def cubic : MP := varC 0*X none^3+varC 1*X none^2+varC 2*X none+varC 3

def coeffs (g : Frame) : Fin 4 → ℤ := ![g.lead,g.quad,g.lin,g.cst]
def signs (x : ℤ) (a : Bool) : ℕ := if a then x.toNat+1 else (-x).toNat+1
def params (g : Frame) (j : Labels) : ℕ := signs (coeffs g j.1) j.2

lemma decode (g : Frame) (i : ℕ) :
    val cubic (params g) i = g.poly i ∧ val (diff cubic) (params g) i=g.slope i := by
  have a (j : Fin 4) : (params g (j,true):ℤ)-params g (j,false)=coeffs g j := by
    simp [params,signs]
  constructor
  · simp [SigmaSieve.val,cubic,varC,arg,a,Frame.poly,f]
    rfl
  simp [SigmaSieve.val,diff,cubic,varC,arg,a,Frame.slope,df]
  unfold coeffs
  simp
  ring

lemma inputs (n : 27 ≤ N) (h : Box N g) :
    (∀ j, 0 < params g j) ∧ (∀ j, params g j ≤ N^17) := by
  have b (j : Fin 4) : (coeffs g j).natAbs ≤ N^16 := by
    obtain ⟨a,b,c,d⟩ := coeff_height n h
    fin_cases j
    · exact a
    · exact b
    · exact c
    · exact d
  constructor
  · intro j
    unfold params signs
    split <;> omega
  intro j
  have p : 0 < N^16 := by positivity
  have v : N^16*2 ≤ N^17 := by
    rw [show 17=16+1 by rfl,pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have r := b j.1
  unfold params signs
  split <;> omega

#print axioms decode
#print axioms inputs
end
end SigmaSkew

/-! The fixed cubic sieve is uniform in the line. In each interval the derivative can only cause a bounded number of exceptions unless the discriminant vanishes identically. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

def Marked (g : Frame) (N i : ℕ) : Prop :=
  i^3 ≤ N^5 ∧ g.poly i≠0 ∧ ∃ r : ℕ, r.Prime ∧ N < r ∧ r^2 ∣ (g.poly i).natAbs

lemma mark {j : Bool} (nm : g.m≠0)
    (d : Row N g.Q g.H) (l : Sector j (g.Q,g.H))
    (e : Step N q a r b) (v : Sector j (q,a))
    (u : Fits g t (q,a)) : Marked g N t := by
  unfold Marked
  rw [g.evaluate u e,Int.natAbs_natCast]
  have h := Nat.mul_pos e.dst.ap.pos (pow_pos e.dst.qp.pos 2)
  exact ⟨fits_t nm d l e.src v u,by positivity,r,e.dst.qp,e.dst.lq,dvd_mul_left _ _⟩

lemma clean (m : Marked g N i) (s : ¬Critical g N i) :
    SigmaSieve.simple cubic (params g) N i := by
  obtain ⟨_,u,r,p,h,v⟩ := m
  unfold SigmaSieve.simple
  rw [(decode g i).1,(decode g i).2]
  refine ⟨u,r,p,h,v,fun w => s ⟨r,p,h,?_,?_⟩⟩
  · rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact dvd_trans (dvd_pow_self _ (by decide : 2≠0)) v
  rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  exact w

def Local (N h : ℕ) := ∀ g : Frame, Box N g → g.disc≠0 →
    ∀ t : ℕ, ∀ S : Finset ℕ, (∀ i∈S, t ≤ i ∧ i ≤ t+N ∧ Marked g N i) →
      S.card^h ≤ N

theorem window (h : ℕ) (ph : 0 < h) : ∃ L : ℕ, ∀ N ≥ L, Local N h := by
  obtain ⟨K,k⟩ := SigmaSieve.sieve cubic 17 (2*h) (by positivity)
  refine ⟨max (max K 27) (max (241^(2*h)) (2^(2*h))),?_⟩
  intro N l g b e t S d
  simp only [ge_iff_le, max_le_iff] at l
  obtain ⟨⟨l,n⟩,w1,w2⟩ := l
  let good (i : ℕ) := 0< i ∧ ¬Critical g N i
  rw [←card_filter_add_card_filter_not good]
  apply SigmaProgression.add_small _ _ w2
  · apply k N l (params g) (inputs n b).1 (inputs n b).2 t
    intro i f
    obtain ⟨a,p,y⟩ := mem_filter.mp f
    obtain ⟨w,r,m⟩ := d i a
    have u := (Nat.le_self_pow (by decide : 3≠0) i).trans m.1
    exact ⟨w,r,p,u.trans (Nat.pow_le_pow_right (by omega) (by decide)),clean m y⟩
  have w : (S.filter (fun i => ¬good i)).card ≤ 241 := by
    let A := S.filter (Critical g N)
    have bb : A.card ≤ 240 := by
      apply critical n b e (t:=t)
      intro i a
      obtain ⟨z,r⟩ := mem_filter.mp a
      exact ⟨(d i z).1,(d i z).2.1,r⟩
    have s : S.filter (fun i => ¬good i) ⊆ insert 0 A := by
      intro i a
      obtain ⟨z,r⟩ := mem_filter.mp a
      by_cases m : i=0
      · exact mem_insert.mpr (.inl m)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨z,by by_contra x;exact r ⟨by omega,x⟩⟩))
    exact (card_le_card s).trans ((card_insert_le ..).trans (by omega))
  exact (Nat.pow_le_pow_left w _).trans w1

#print axioms mark
#print axioms clean
#print axioms window
end
end SigmaSkew

/-! There are order N to the two thirds windows of length N for the primitive parameter. In a nonsingular frame they each have subpower cost. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

def cost (N h : ℕ) := h.nthRoot N * ((3:ℕ).nthRoot (N^2)+1)

theorem nonsingular (n : 0< N) (ph : 0< h) (l : Local N h) (b : Box N g)
    (e : g.disc≠0) (S : Finset ℕ) (d : ∀ i∈S, Marked g N i) : S.card ≤ cost N h := by
  let U := range ((3:ℕ).nthRoot (N^2)+1)
  have t : ∀ i∈S, i/N∈U := by
    intro i hi
    rw [show U=range _ from rfl,mem_range,Nat.lt_succ_iff,Nat.le_nthRoot_iff (by decide : 3≠0)]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos n 3)
    rw [←mul_pow,←pow_add]
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self i N) 3).trans (d i hi).1
  have c : cost N h=h.nthRoot N*U.card := by simp [U,cost]
  rw [c]
  apply card_le_mul_card_image_of_maps_to (f:=fun i => i/N) t
  intro k _
  apply (Nat.le_nthRoot_iff ph.ne').mpr
  apply l g b e (k*N)
  intro i hi
  obtain ⟨y,j⟩ := mem_filter.mp hi
  subst k
  have v := Nat.mod_add_div i N
  rw [mul_comm] at v
  have r := Nat.mod_lt i n
  exact ⟨Nat.div_mul_le_self i N,by omega,d i y⟩

lemma cost_pos (n : 0< N) (ph : 0< h) : 0 < cost N h := by
  have a : 1 ≤ h.nthRoot N := (Nat.le_nthRoot_iff ph.ne').mpr (by simpa)
  unfold cost
  positivity

#print axioms nonsingular
#print axioms cost_pos
end
end SigmaSkew

/-! A rational line deformation of one edge is recorded by its input and output slopes. A second deformation with the matching slope could be reparametrized to contradict the two-row theorem. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}

def Motion (m z : ℚ) (p y : Pair) : Prop :=
  ∃ u v : ℚ, u≠0 ∧ v≠0 ∧ ∀ k : ℚ,
    SigmaFlat.RowAt p.1 y.1 p.2 y.2 u v (m*u) (z*v) k

lemma block (n : 2 ≤ N) (e : Step N q a r b) (h : Step N r b s c)
    (hr : ¬3∣r) (u : Motion m w (q,a) (r,b)) (v : Motion w z (r,b) (s,c)) : False := by
  obtain ⟨x,y,_,ny,u⟩ := u
  obtain ⟨l,k,nl,_,v⟩ := v
  have d : ∀ j : ℚ, SigmaFlat.RowAt r s b c y (y/l*k) (w*y) (z*(y/l*k)) j := by
    intro j
    have o := v (j*(y/l))
    change SigmaFlat.RowAt r s b c l k (w*l) (z*k) (j*(y/l)) at o
    unfold SigmaFlat.RowAt at o
    rw [show j*(y/l)*l=j*y by field_simp,
        show j*(y/l)*(w*l)=j*(w*y) by field_simp,
        show j*(y/l)*k=j*(y/l*k) by ring,
        show j*(y/l)*(z*k)=j*(z*(y/l*k)) by ring] at o
    exact o
  have lq := e.dst.lq
  have la := e.dst.la
  have yo := e.dst.qp.odd_of_ne_two (by omega)
  have bo := e.dst.ap.odd_of_ne_two (by omega)
  have f := SigmaFlat.two (x:=q) (y:=r) (z:=s) (a:=a) (b:=b) (c:=c)
    (u:=x) (v:=y) (w:=y/l*k) (h:=m*x) (k:=w*y) (l:=z*(y/l*k))
    (by push_cast; exact u) (by push_cast; exact d)
    (by exact_mod_cast e.src.ap.pos) (by exact_mod_cast e.dst.ap.pos)
    (by exact_mod_cast h.dst.ap.pos) (by exact_mod_cast e.dst.qp.pos)
    (by exact_mod_cast yo) (by exact_mod_cast bo) (by exact_mod_cast hr)
  exact ny f.2.1

lemma dir (g : Frame) : g.m*g.U=g.V := by
  unfold Frame.U Frame.V
  push_cast
  exact ((div_eq_iff (by exact_mod_cast g.m.den_nz : (g.m.den:ℚ)≠0)).mp
    (Rat.num_div_den g.m)).symm

def branch (w e : ℚ) := e*w.den
def vel (g : Frame) (w : ℚ) := (g.lead:ℚ)/w.den^2
def out (g : Frame) (w e : ℚ) := vel g w/branch w e
def off (g : Frame) (w e : ℚ) :=
  ((g.quad:ℚ)+2*g.lead*w)/w.den^2+out g w e*e*w.num
def Pt (w e : ℚ) (t r : ℕ) := (r:ℚ)=e*((w.den:ℚ)*t-w.num)

lemma nz_branch {e : ℚ} (ne : e^2=1) (w : ℚ) : branch w e≠0 := by
  have he : e≠0 := by intro h; simp [h] at ne
  exact mul_ne_zero he (by exact_mod_cast w.den_nz)

lemma out_ne {e : ℚ} (ne : e^2=1) (gm : g.m≠0) (w : ℚ) : out g w e≠0 := by
  apply div_ne_zero _ (nz_branch ne _)
  exact div_ne_zero (by exact_mod_cast g.leading gm) (pow_ne_zero _ (by exact_mod_cast w.den_nz))

lemma Pt.inj {e : ℚ} (ne : e^2=1) (u : Pt w e t r) (v : Pt w e i r) : t=i := by
  have n := nz_branch ne w
  unfold Pt at u v
  apply Nat.cast_injective (R:=ℚ)
  apply mul_left_cancel₀ n
  unfold branch
  linear_combination v-u

#print axioms block
#print axioms dir
#print axioms out_ne
#print axioms Pt.inj
end
end SigmaSkew

/-! In a singular frame, each sign of the primitive square root gives an output line. Its slope and intercept depend only on the frame, the root and the sign. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}

def Double (g : Frame) (w : ℚ) := Split g.lead g.quad g.lin g.cst w
def base (w e k : ℚ) := e*((w.den:ℚ)*k-w.num)
def other (g : Frame) (w k : ℚ) := (g.lead*k+g.quad+2*g.lead*w)/w.den^2

lemma formula (d : Double g w) (u : e^2=1) (k : ℚ) :
    other g w k * base w e k ^ 2+1=(g.H+g.V*k+1)*SigmaFlat.norm (g.Q+g.U*k) := by
  have hd : (w.den:ℚ)≠0 := by exact_mod_cast w.den_nz
  have hw : (w.num:ℚ)=w*w.den := (div_eq_iff hd).mp (Rat.num_div_den w)
  have q := (g.expand k).symm.trans (d k)
  have r : base w e k ^ 2=(w.den:ℚ)^2*(k-w)^2 := by
    unfold base
    rw [mul_pow,u,hw]
    ring
  rw [r,←mul_assoc]
  unfold other
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  linear_combination -q

lemma translate (g : Frame) (w : ℚ) (u : e^2=1) (t j : ℚ) :
    base w e (t+j)=base w e t+j*branch w e ∧
    other g w (t+j)=other g w t+j*(out g w e*branch w e) := by
  constructor
  · unfold base branch
    ring
  unfold out
  rw [div_mul_cancel₀ _ (nz_branch u w)]
  unfold vel other
  ring

lemma output (u : e^2=1) (g : Frame) (w k : ℚ) :
    other g w k=out g w e*base w e k+off g w e := by
  have d := (translate g w u 0 k).2
  rw [zero_add] at d
  rw [d]
  unfold off base branch other
  ring

lemma read (d : Double g w) (v : Fits g t (q,a)) (h : Step N q a r b)
    (u : e^2=1) (p : Pt w e t r) :
    (b:ℚ)=other g w t := by
  have m : (q:ℚ)=g.Q+g.U*t := by unfold Frame.U; exact_mod_cast v.1
  have n : (a:ℚ)=g.H+g.V*t := by exact_mod_cast (show (a:ℤ)=g.H+g.V*t from v.2)
  have k := formula d u t
  change (r:ℚ)=base w e t at p
  rw [←m,←n,←p] at k
  have hq : (b:ℚ)*r^2+1=(a+1:ℚ)*SigmaFlat.norm q := by
    unfold SigmaFlat.norm
    exact_mod_cast h.eq
  apply mul_right_cancel₀ (show (r:ℚ)^2 ≠ 0 from pow_ne_zero _ (by exact_mod_cast h.dst.qp.ne_zero))
  exact add_right_cancel (hq.trans k.symm)

#print axioms formula
#print axioms output
#print axioms read
end
end SigmaSkew

/-! The affine output identity holds for all rational changes of parameter through the observed edge. The only untracked exceptions occur at the two possible unit values of the linear factor. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}

lemma trace (d : Double g w) (v : Fits g t (q,a)) (h : Step N q a r b)
    (u : e^2=1) (p : Pt w e t r) :
    On (out g w e) (off g w e) (r,b) ∧ Motion g.m (out g w e) (q,a) (r,b) := by
  have hb := read d v h u p
  change (r:ℚ)=base w e t at p
  refine ⟨show (b:ℚ)=out g w e*r+off g w e by rw [hb,p,output u],
    g.U,branch w e,by exact_mod_cast g.pos.ne',nz_branch u w,?_⟩
  have m : (q:ℚ)=g.Q+g.U*t := by unfold Frame.U; exact_mod_cast v.1
  have n : (a:ℚ)=g.H+g.V*t := by exact_mod_cast (show (a:ℤ)=g.H+g.V*t from v.2)
  intro j
  obtain ⟨x,y⟩ := translate g w u t j
  change SigmaFlat.RowAt q r a b g.U (branch w e) (g.m*g.U) (out g w e*branch w e) j
  unfold SigmaFlat.RowAt
  rw [m,n,hb,p,dir,←x,←y,formula d u]
  ring_nf

lemma choices (d : Double g w) (v : Fits g t (q,a)) (h : Step N q a r b) :
    Pt w 1 t 1 ∨ Pt w (-1) t 1 ∨ Pt w 1 t r ∨ Pt w (-1) t r := by
  have s (x : ℕ) (z : (line w t).natAbs=x) : Pt w 1 t x ∨ Pt w (-1) t x := by
    rw [←Int.natAbs_natCast x,Int.natAbs_eq_natAbs_iff] at z
    unfold Pt
    unfold line at z
    rcases z with z|z
    · left
      rw [one_mul]
      exact_mod_cast z.symm
    right
    rw [neg_one_mul]
    have w' := congrArg Neg.neg z
    rw [neg_neg] at w'
    exact_mod_cast w'.symm
  rcases identify d h (g.evaluate v h) with j|j
  · rcases s 1 j with a|a
    · exact .inl a
    exact .inr (.inl a)
  exact .inr (.inr (s r j))

lemma unit_bound (w : ℚ) (T : Finset ℕ)
    (u : ∀ t∈T, Pt w 1 t 1 ∨ Pt w (-1) t 1) : T.card ≤ 2 := by
  rw [←card_filter_add_card_filter_not (fun t => Pt w 1 t 1)]
  refine Nat.add_le_add (b:=1) (d:=1) ?_ ?_
  · apply Finset.card_le_one.mpr
    exact fun t a i b => Pt.inj (by norm_num : (1:ℚ)^2=1)
      (mem_filter.mp a).2 (mem_filter.mp b).2
  apply Finset.card_le_one.mpr
  intro i a j b
  obtain ⟨r,s⟩ := mem_filter.mp a
  obtain ⟨l,m⟩ := mem_filter.mp b
  exact Pt.inj (by norm_num : (-1:ℚ)^2=1) ((u i r).resolve_left s) ((u j l).resolve_left m)

#print axioms trace
#print axioms choices
#print axioms unit_bound
end
end SigmaSkew

/-! Pass from actual pairs on a moving line to a finite set of distinct parameters. We need no height bound on the equation defining the line. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

def Accept (N : ℕ) (P : Pair → Pair → Prop) (p : Pair) :=
  ∃ r b, Step N p.1 p.2 r b ∧ P p (r,b)
def Sample (N : ℕ) (g : Frame) (P : Pair → Pair → Prop) (t : ℕ) :=
  ∃ q a r b, Fits g t (q,a) ∧ Step N q a r b ∧ P (q,a) (r,b)
def Special (N : ℕ) (m : ℚ) (P : Pair → Pair → Prop) (M : ℕ) :=
  ∀ g : Frame, g.m=m → ∀ w, Double g w → ∀ T : Finset ℕ, (∀ t∈T, Sample N g P t) → T.card ≤ M

lemma Accept.row (v : Accept N P p) : Row N p.1 p.2 := by
  obtain ⟨_,_,e,_⟩ := v
  exact e.src

lemma sector (n : 0< N) (ph : 0< h) (l : Local N h) (nm : m≠0)
    (j : Bool) (S : Finset Pair)
    (hit : ∀ p∈S, On m z p ∧ Accept N P p ∧ Sector j p)
    (bound : cost N h ≤ M) (sp : Special N m P M) : S.card ≤ M := by
  by_cases sm : S.card ≤ 1
  · exact sm.trans ((cost_pos n ph).trans_le bound)
  obtain ⟨u,hu,v⟩ := S.exists_min_image Prod.fst
    (Finset.card_pos.mp (by omega))
  let g : Frame := ⟨u.1,u.2,m⟩
  obtain ⟨o,d,y⟩ := hit u hu
  have f : ∀ p∈S, ∃ t, Fits g t p := fun p hp =>
    param (Q:=u.1) (H:=u.2) (q:=p.1) (a:=p.2) o (hit p hp).1 (v p hp)
  choose! tt p using f
  have r : Set.InjOn tt ↑S := fun i a k b e => (p i a).unique (e.symm ▸ p k b)
  rw [←card_image_of_injOn r]
  by_cases e : g.disc=0
  · obtain ⟨w,j⟩ := split_of_zero (g.leading nm) e
    apply sp g rfl w j
    intro t k
    obtain ⟨x,a,rfl⟩ := mem_image.mp k
    obtain ⟨r,b,i,hp⟩ := (hit x a).2.1
    exact ⟨x.1,x.2,r,b,p x a,i,hp⟩
  have b : Box N g := by
    obtain ⟨x,xs,xn⟩ := Finset.exists_mem_ne (lt_of_not_ge sm) u
    exact sizeG d.row (hit x xs).2.1.row (p x xs) xn
  refine (nonsingular n ph l b e _ ?_).trans bound
  intro t k
  obtain ⟨x,a,rfl⟩ := mem_image.mp k
  obtain ⟨_,⟨r,b,i,_⟩,s⟩ := hit x a
  exact mark (g:=g) nm d.row y i s (p x a)

lemma bridge (n : 0< N) (ph : 0< h) (l : Local N h) (nm : m≠0)
    (S : Finset Pair) (hit : ∀ p∈S, On m z p ∧ Accept N P p)
    (bound : cost N h ≤ M) (sp : Special N m P M) : S.card ≤ M+M := by
  rw [←card_filter_add_card_filter_not (Sector true)]
  refine Nat.add_le_add (sector n ph l nm true _ ?_ bound sp (z:=z))
    (sector n ph l nm false _ ?_ bound sp (z:=z))
  · intro p hp
    obtain ⟨i,k⟩ := mem_filter.mp hp
    exact ⟨(hit p i).1,(hit p i).2,k⟩
  intro p hp
  obtain ⟨i,k⟩ := mem_filter.mp hp
  exact ⟨(hit p i).1,(hit p i).2,le_of_not_ge (show ¬p.1≤ p.2 from k)⟩

#print axioms sector
#print axioms bridge
end
end SigmaSkew

/-! In a singular frame every edge not supported by a line deformation comes from one of at most two unit inputs. Combining sectors gives a bound valid for any rational slope. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

def Stop (m : ℚ) (p y : Pair) := ∀ z : ℚ, ¬Motion m z p y

lemma stopped (N : ℕ) (m : ℚ) (le : 2 ≤ M) : Special N m (Stop m) M := by
  intro g v w d T u
  subst m
  refine (unit_bound w _ ?_).trans le
  intro t h
  obtain ⟨q,a,r,b,i,j,k⟩ := u t h
  rcases choices d i j with h|h|h|h
  · exact Or.inl h
  · exact Or.inr h
  · exact (k _ (trace d i j (by norm_num) h).2).elim
  exact (k _ (trace d i j (by norm_num) h).2).elim

lemma no_motion (n : 0< N) (ph : 0< h) (l : Local N h) (nm : m≠0)
    (S : Finset Pair) (hit : ∀ p∈S, On m z p ∧ Accept N (Stop m) p) :
    S.card ≤ 2*cost N h+4 := by
  have b := bridge n ph l nm S hit (Nat.le_add_right _ 2) (stopped N m (by omega))
  omega

def Continues (N : ℕ) (_p y : Pair) :=
  ¬3∣y.1 ∧ ∃ s c, Step N y.1 y.2 s c

lemma stops (n : 2 ≤ N) (i : Step N q a r b)
    (h : Continues N (q,a) (r,b)) (u : Motion m z (q,a) (r,b)) :
    Accept N (Stop z) (r,b) := by
  obtain ⟨d,s,c,f⟩ := h
  exact ⟨s,c,f,fun _ y => block n i f d u y⟩

def Arm (N : ℕ) (g : Frame) (w e : ℚ) (t : ℕ) (y : Pair) :=
  ∃ q a, Fits g t (q,a) ∧ Step N q a y.1 y.2 ∧ Continues N (q,a) y ∧ Pt w e t y.1

lemma arm (n : 2 ≤ N) (ph : 0< h) (l : Local N h) (nm : g.m≠0)
    (d : Double g w) (j : e^2=1) (T : Finset ℕ) (u : ∀ t∈T, ∃ y, Arm N g w e t y) :
    T.card ≤ 2*cost N h+4 := by
  choose! y a using u
  have sub (t) (k : t∈T) : Pt w e t (y t).1 := by
    obtain ⟨_,_,_,_,_,i⟩ := a t k
    exact i
  have r : Set.InjOn y ↑T := by
    intro i hi t ht q
    apply Pt.inj j (sub i hi)
    rw [q]
    exact sub t ht
  rw [←card_image_of_injOn r]
  apply no_motion (by omega : 0< N) ph l (out_ne j nm w) (z:=off g w e)
  intro p k
  obtain ⟨t,f,rfl⟩ := mem_image.mp k
  obtain ⟨q,b,x,m,o,v⟩ := a t f
  obtain ⟨s,r⟩ := trace d x m j v
  exact ⟨s,stops n m o r⟩

#print axioms stopped
#print axioms no_motion
#print axioms stops
#print axioms arm
end
end SigmaSkew

/-! The two signs produce two output lines on which no further deformation is allowed. Count the two arms and the at most two exceptional unit parameters. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

lemma singular (n : 2 ≤ N) (ph : 0< h) (l : Local N h) (nm : m≠0) :
    Special N m (Continues N) (4*cost N h+10) := by
  intro g e w d T u
  subst m
  let ex (t : ℕ) := Pt w 1 t 1 ∨ Pt w (-1) t 1
  let pos (t : ℕ) := ∃ y, Arm N g w 1 t y
  let U := T.filter (fun i => ¬ ex i)
  have a : (T.filter ex).card ≤ 2 :=
    unit_bound w _ (fun _ v => (mem_filter.mp v).2)
  have b : (U.filter pos).card ≤ 2*cost N h+4 :=
    arm n ph l nm d (by norm_num : (1:ℚ)^2=1) _ (fun _ v => (mem_filter.mp v).2)
  have c : (U.filter (fun t => ¬pos t)).card ≤ 2*cost N h+4 := by
    apply arm n ph l nm d (by norm_num : (-1:ℚ)^2=1)
    intro t p
    obtain ⟨f,k⟩ := mem_filter.mp p
    obtain ⟨o,i⟩ := mem_filter.mp f
    obtain ⟨q,a,r,b,v,j,s⟩ := u t o
    rcases choices d v j with x|x|x|x
    · exact (i (.inl x)).elim
    · exact (i (.inr x)).elim
    · exact (k ⟨(r,b),q,a,v,j,s,x⟩).elim
    exact ⟨(r,b),q,a,v,j,s,x⟩
  have h1 : (T.filter ex).card+U.card=T.card := card_filter_add_card_filter_not ex
  have h2 := card_filter_add_card_filter_not pos (s:=U)
  omega

def Two (N : ℕ) (p : Pair) :=
  ∃ r b s c, Step N p.1 p.2 r b ∧ Step N r b s c ∧ ¬3∣r

lemma both (n : 2 ≤ N) (ph : 0< h) (l : Local N h) (nm : m≠0)
    (S : Finset Pair) (u : ∀ p∈S, On m z p ∧ Two N p) :
    S.card ≤ 28*cost N h := by
  have r : ∀ p∈S, On m z p ∧ Accept N (Continues N) p := by
    intro p hp
    obtain ⟨o,t,b,s,c,x,y,v⟩ := u p hp
    exact ⟨o,t,b,x,v,s,c,y⟩
  have a := cost_pos (show 0< N by omega) ph
  have b := bridge (by omega : 0< N) ph l nm S r (by omega) (singular n ph l nm)
  omega

#print axioms singular
#print axioms both
end
end SigmaSkew

/-! A uniform exponent for the number of pairs on a nonvertical nonhorizontal line. The threshold depends only on the error exponent. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

lemma pay (ph : 0< h) (n : 56^(6*h) ≤ N) (b : M ≤ 28*cost N (6*h)) :
    M^(3*h) ≤ N^(2*h+1) := by
  let B := (6*h).nthRoot N
  let D := (3:ℕ).nthRoot (N^2)
  have g : 0<6*h := by omega
  have v : 56 ≤ B := (Nat.le_nthRoot_iff g.ne').mpr n
  have m : 0< N := lt_of_lt_of_le (by positivity) n
  have d : 1 ≤ D := (Nat.le_nthRoot_iff (by decide : 3≠0)).mpr (by rw [one_pow];exact Nat.one_le_pow 2 N m)
  have e : M ≤ D*B^2 := calc
    _ ≤ 28*(B*(D+1)) := b
    _ ≤ 28*(B*(D*2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = D*B*56 := by ring
    _ ≤ D*B*B := Nat.mul_le_mul_left _ v
    _ = D*B^2 := by ring
  apply le_trans (Nat.pow_le_pow_left e _)
  rw [mul_pow,pow_mul D,←pow_mul B,show 2*(3*h)=6*h by ring,
    pow_succ N (2*h),pow_mul N]
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.pow_nthRoot_le (Or.inl (by decide : 3≠0))) h)
    (Nat.pow_nthRoot_le (Or.inl g.ne'))

theorem moving (h : ℕ) (ph : 0< h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ m z : ℚ, m≠0 → ∀ S : Finset Pair,
      (∀ p∈S, On m z p ∧ Two N p) → S.card^(3*h) ≤ N^(2*h+1) := by
  obtain ⟨L,l⟩ := window (6*h) (by positivity)
  refine ⟨max (max L 2) (56^(6*h)),?_⟩
  intro N n m z nm S d
  obtain ⟨w,b⟩ := max_le_iff.mp n
  obtain ⟨u,t⟩ := max_le_iff.mp w
  exact pay ph b (both t (by positivity) (l N u) nm S d)

#print axioms pay
#print axioms moving
end
end SigmaSkew

/-! A prescribed larger coordinate also leaves at most order N to the two thirds times a subpower number of inputs. Divide the smaller coordinate into intervals, then apply the two orientations of the fiber sieve. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

open SigmaSieve

def ByAxis (z : ℕ) (f : Bool) (i : ℕ) : Pair := if f then (i,z) else (z,i)
def Fib (N h : ℕ) : Prop :=
  ∀ t z : ℕ, ∀ T : Finset ℕ,
    ((∀ i∈T, t ≤ i ∧ i ≤ t+N ∧ Next N N i z) ∨
    (∀ i∈T, t ≤ i ∧ i ≤ t+N ∧ Next N N z i)) → T.card^h ≤ N

lemma Two.edge (v : Two N p) : Next N N p.1 p.2 := by
  obtain ⟨r,b,_,_,g,_⟩ := v
  exact ⟨r,b,g,g.dst.lq⟩

lemma Two.low (v : Two N p) : lo p^3 ≤ N^5 := by
  obtain ⟨_,_,g,_⟩ := v.edge
  exact min_pow g.src

lemma axis (n : 0< N) (ph : 0< h) (l : Fib N h) (f : Bool) (z : ℕ)
    (T : Finset ℕ) (d : ∀ i∈T, i ≤ z ∧ Two N (ByAxis z f i)) : T.card ≤ cost N h := by
  let U := range ((3:ℕ).nthRoot (N^2)+1)
  have t : ∀ i∈T, i/N∈U := by
    intro i hi
    rw [show U=range _ from rfl,mem_range,Nat.lt_succ_iff,Nat.le_nthRoot_iff (by decide : 3≠0)]
    apply Nat.le_of_mul_le_mul_right _ (pow_pos n 3)
    rw [←mul_pow,←pow_add]
    obtain ⟨a,b⟩ := d i hi
    have y : lo (ByAxis z f i)=i := by
      cases f <;> simp [lo,ByAxis,min_eq_left a,min_eq_right a]
    have q := b.low
    rw [y] at q
    exact (Nat.pow_le_pow_left (Nat.div_mul_le_self i N) 3).trans q
  have c : cost N h=h.nthRoot N*U.card := by simp [U,cost]
  rw [c]
  apply card_le_mul_card_image_of_maps_to (f:=fun i => i/N) t
  intro k _
  apply (Nat.le_nthRoot_iff ph.ne').mpr
  apply l (k*N) z
  have w (i : ℕ) (x : i∈T.filter (fun i => i/N=k)) :
      k*N ≤ i ∧ i ≤ k*N+N ∧ Edge N N (ByAxis z f i) := by
    obtain ⟨y,j⟩ := mem_filter.mp x
    subst k
    have v := Nat.mod_add_div i N
    rw [mul_comm] at v
    have r := Nat.mod_lt i n
    exact ⟨Nat.div_mul_le_self i N,by omega,(d i y).2.edge⟩
  cases f
  · exact Or.inr w
  exact Or.inl w

#print axioms Two.low
#print axioms axis
end
end SigmaSkew

/-! Encode a proper affine line as a nonconstant graph or a prescribed coordinate. One coordinate code is allowed to stand for both axes. Each code determines a short list of exact pairs and at most one exceptional minimum. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}

open SigmaSieve

inductive Cut
  | graph (m z : ℚ)
  | axis (x : ℕ)

def Contains : Cut → Pair → Prop
  | .graph m z, p => m≠0 ∧ On m z p
  | .axis x, p => x=p.1 ∨ x=p.2

def key : Cut → ℕ
  | .graph _ _ => 0
  | .axis x => x

lemma Two.mem_grid (v : Two N p) : p ∈ range (N^2+1) ×ˢ range (N^3+1) := by
  obtain ⟨_,_,j,_⟩ := v.edge
  exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le j.src.base),
    mem_range.mpr (Nat.lt_succ_of_le j.src.other)⟩

lemma vertical (n : 0< N) (ph : 0< h) (l : Fib N h) (f : Bool) (z : ℕ) :
    ∃ S : Finset Pair, S.card ≤ cost N h ∧
      ∀ i, i ≤ z → Two N (ByAxis z f i) → ByAxis z f i ∈ S := by
  let T := (range (z+1)).filter (fun i => Two N (ByAxis z f i))
  refine ⟨T.image (ByAxis z f),card_image_le.trans (axis n ph l f z T ?_),?_⟩
  · intro i h
    obtain ⟨j,k⟩ := mem_filter.mp h
    exact ⟨Nat.le_of_lt_succ (mem_range.mp j),k⟩
  intro i j k
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le j),k⟩,rfl⟩

theorem one_cut (n : 2 ≤ N) (ph : 0< h) (l : Local N h) (f : Fib N h) (c : Cut) :
    ∃ S : Finset Pair, S.card ≤ 28*cost N h ∧
      ∀ p, Contains c p → Two N p → p∈S ∨ lo p=key c := by
  cases c with
  | graph m z =>
    by_cases e : m=0
    · exact ⟨∅,by simp,fun _ u => (u.1 e).elim⟩
    let T := (range (N^2+1) ×ˢ range (N^3+1)).filter (fun p => On m z p ∧ Two N p)
    refine ⟨T,both n ph l e T (z:=z) (fun _ j => (mem_filter.mp j).2),?_⟩
    exact fun p u v => Or.inl (mem_filter.mpr ⟨v.mem_grid,u.2,v⟩)
  | axis z =>
    obtain ⟨U,a,w⟩ := vertical (by omega : 0< N) ph f false z
    obtain ⟨V,b,r⟩ := vertical (by omega : 0< N) ph f true z
    refine ⟨U ∪ V,(card_union_le _ _).trans (by omega),?_⟩
    rintro ⟨q,x⟩ u v
    change z=q ∨ z=x at u
    rcases u with rfl|rfl
    · rcases le_total z x with k|k
      · exact Or.inr (min_eq_left k)
      exact Or.inl (mem_union_left _ (w x k v))
    rcases le_total z q with k|k
    · exact Or.inr (min_eq_right k)
    exact Or.inl (mem_union_right _ (r q k v))

#print axioms vertical
#print axioms one_cut
end
end SigmaSkew

/-! A collection of order N to a power strictly below one third pays for all its nonexceptional pairs. Exceptional minima cost one ordered pair of keys. The estimate also absorbs a separate sublinear list of observations. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}
variable {d L : ℕ}

lemma family_cost {u v : ℕ}
    (n : 56^(12*(d+1)) ≤ N) (t : u^(3*(d+1)) ≤ N^d)
    (q : v ≤ 28*cost N (6*(2*(d+1)))) :
    (u*v)^(6*(d+1)) ≤ N^(6*d+5) := by
  have h : 0 < 2*(d+1) := by omega
  have r := pay h (N:=N) (by rwa [show 6*(2*(d+1))=12*(d+1) by ring]) q
  have k := Nat.pow_le_pow_left t 2
  rw [←pow_mul,←pow_mul,show 3*(d+1)*2=6*(d+1) by ring] at k
  rw [show 3*(2*(d+1))=6*(d+1) by ring] at r
  rw [mul_pow,show 6*d+5=d*2+(2*(2*(d+1))+1) by ring,pow_add]
  exact Nat.mul_le_mul k r

lemma budget {a b m u : ℕ}
    (n : 56^(12*(d+1)) ≤ N) (t : u^(3*(d+1)) ≤ N^d)
    (s : a^(d+1) ≤ N^d) (r : b^(6*(d+1)) ≤ N^(6*d+5))
    (j : m ≤ a+b+u^2) : m^(12*d+11+1) ≤ N^(12*d+11) := by
  have p : 0< N := lt_of_lt_of_le (by positivity) n
  have s' := Nat.pow_le_pow_left s 6
  rw [←pow_mul,←pow_mul,mul_comm (d+1) 6] at s'
  have v := Nat.pow_le_pow_left t 4
  rw [←pow_mul,←pow_mul,show 3*(d+1)*4=2*(6*(d+1)) by ring,pow_mul u] at v
  let B := max a (max b (u^2))
  have l : B^(6*(d+1)) ≤ N^(6*d+5) := by
    unfold B
    rcases le_total a (max b (u^2)) with y|y
    · rw [max_eq_right y]
      rcases le_total b (u^2) with z|z
      · rw [max_eq_right z]
        exact v.trans (Nat.pow_le_pow_right p (by omega))
      rw [max_eq_left z]
      exact r
    rw [max_eq_left y]
    exact s'.trans (Nat.pow_le_pow_right p (by omega))
  have h := Nat.pow_le_pow_left l 2
  rw [←pow_mul,←pow_mul,show 6*(d+1)*2=12*(d+1) by ring] at h
  have k := Nat.pow_le_pow_left (show m ≤ 56*B by unfold B;omega) (12*(d+1))
  rw [mul_pow] at k
  rw [show 12*d+11+1=12*(d+1) by ring,show 12*d+11=1+(6*d+5)*2 by ring,pow_add,pow_one]
  exact k.trans (Nat.mul_le_mul n h)

#print axioms family_cost
#print axioms budget
end
end SigmaSkew

/-! Convert line hits into a list of consecutive minima. An edge can be recognized by a line excluding its exceptional minimum, or by two consecutive line hits with arbitrary orientations. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}
variable {d L : ℕ}

open SigmaSieve

def Meets (F : Finset Cut) (x y : Pair) :=
  ∃ c∈F, Contains c x ∧ (lo x≠key c ∨ ∃ d∈F, Contains d y)

def Minima (p : Pair) : Pair := (lo p,lo (later p))

lemma event {F : Finset Cut} {D : Finset Pair}
    (w : ∀ c∈F, ∀ p, Contains c p → Two N p → p∈D ∨ lo p=key c)
    (e : Step N q a r b) (g : Step N r b s c)
    (v : Two N (q,a)) (u : Two N (r,b)) (m : Meets F (q,a) (r,b)) :
    (lo (q,a),lo (r,b)) ∈ D.image Minima ∨
    (lo (r,b),lo (s,c)) ∈ D.image Minima ∨
    (lo (q,a),lo (r,b)) ∈ F.image key ×ˢ F.image key := by
  obtain ⟨i,k,z,f⟩ := m
  rcases w _ k _ z v with j|j
  · exact .inl (mem_image.mpr ⟨_,j,by unfold Minima;rw [definite e]⟩)
  obtain ⟨y,r',h⟩ := f.resolve_left (not_not.mpr j)
  rcases w _ r' _ h u with l|l
  · exact .inr (.inl (mem_image.mpr ⟨_,l,by unfold Minima;rw [definite g]⟩))
  exact .inr (.inr (mem_product.mpr ⟨mem_image.mpr ⟨_,k,j.symm⟩,mem_image.mpr ⟨_,r',l.symm⟩⟩))

lemma lists (d : ℕ) : ∃ L : ℕ, ∀ N ≥ L, ∀ A : Finset Pair, ∀ F : Finset Cut,
    A.card^(d+1) ≤ N^d → F.card^(3*(d+1)) ≤ N^d →
    ∃ U : Finset Pair, U.card^(12*d+11+1) ≤ N^(12*d+11) ∧ A ⊆ U ∧
      ∀ q a r b s c, Step N q a r b → Step N r b s c → Two N (q,a) → Two N (r,b) →
        Meets F (q,a) (r,b) →
        (lo (q,a),lo (r,b)) ∈ U ∨ (lo (r,b),lo (s,c)) ∈ U := by
  let h := 6*(2*(d+1))
  have ph : 0< h := by unfold h;omega
  obtain ⟨K,k⟩ := window h ph
  obtain ⟨J,j⟩ := fibres h ph
  refine ⟨max (K+J+2) (56^(12*(d+1))),?_⟩
  intro N n A F a f
  obtain ⟨m,t⟩ := max_le_iff.mp n
  have u : Fib N h := j N (by omega) N le_rfl
  choose G g p using one_cut (by omega : 2≤ N) ph (k N (by omega)) u
  let D := F.biUnion G
  have v : (D.image Minima).card^(6*(d+1)) ≤ N^(6*d+5) := by
    have r : (D.image Minima).card ≤ F.card*(28*cost N h) :=
      card_image_le.trans (card_biUnion_le_card_mul _ _ _ (fun _ _ => g _))
    exact (Nat.pow_le_pow_left r _).trans (family_cost t f le_rfl)
  let R := F.image key ×ˢ F.image key
  have b : R.card ≤ F.card^2 := by
    rw [show R= _ ×ˢ _ from rfl,card_product,sq]
    exact Nat.mul_le_mul card_image_le card_image_le
  refine ⟨A ∪ D.image Minima ∪ R,budget t f a v ?_,fun _ i =>
    mem_union_left _ (mem_union_left _ i),?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) b)
  intro q a r b s c z w y i l
  have x : ∀ c∈F, ∀ p, Contains c p → Two N p → p∈D ∨ lo p=key c := by
    intro c h x u i
    exact (p c x u i).imp_left (fun r => mem_biUnion.mpr ⟨_,h,r⟩)
  rcases event x z w y i l with j|j|j
  · exact .inl (mem_union_left _ (mem_union_right _ j))
  · exact .inr (mem_union_left _ (mem_union_right _ j))
  exact .inl (mem_union_right _ j)

#print axioms event
#print axioms lists
end
end SigmaSkew

/-! An exact reformulation of the H1 target of PR 288062. The line collection can depend on N with no separate coefficient bound. Its size may be any fixed power strictly below one third. -/

namespace SigmaSkew
noncomputable section
open Finset
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N q a r b s c t i h : ℕ} {A B C D u v x y : ℤ}
variable {m z w : ℚ} {Q H : ℕ}
variable {g : Frame} {p : Pair}
variable {e : ℚ}
variable {P : Pair → Pair → Prop} {M : ℕ}
variable {d L : ℕ}

open SigmaSieve SigmaPairTarget

def Flexible : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ A : Finset Pair, ∃ F : Finset Cut,
    A.card^(d+1) ≤ N^d ∧ F.card^(3*(d+1)) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → ∃ i, i+3 ≤ L ∧
      ((lo (q i,a i),lo (q (i+1),a (i+1))) ∈ A ∨ Meets F (q i,a i) (q (i+1),a (i+1)))

lemma two_at {a q : ℕ → ℕ} (v : Chain N L a q) (hi : i+2 ≤ L) :
    Two N (q i,a i) := by
  have x := (v.1 (i+1) (by omega)).2.2.2.2.1
  refine ⟨q (i+1),a (i+1),q (i+2),a (i+2),v.edge (by omega),v.edge (by omega),?_⟩
  omega

theorem flexible_iff : H1 ↔ Flexible := by
  constructor
  · intro p
    obtain ⟨L,d,T,l,h⟩ := equivalent.mp p
    refine ⟨L+2,d,T,by omega,?_⟩
    intro N n
    obtain ⟨A,a,b⟩ := h N n
    refine ⟨A,∅,a,?_,?_⟩
    · rw [card_empty,zero_pow (by omega : 3*(d+1)≠0)]
      exact Nat.zero_le _
    intro a q u
    obtain ⟨i,j,v⟩ := b a q (fun k t => u.1 k (by omega)) (fun k t => u.2 k (by omega))
    exact ⟨i,by omega,.inl v⟩
  rintro ⟨L,d,T,l,h⟩
  obtain ⟨K,k⟩ := lists d
  apply equivalent.mpr
  refine ⟨L,12*d+11,max K T,l,?_⟩
  intro N n
  obtain ⟨u,v⟩ := max_le_iff.mp n
  obtain ⟨A,F,a,b,y⟩ := h N v
  obtain ⟨U,t,f,g⟩ := k N u A F a b
  refine ⟨U,t,?_⟩
  intro a q h e
  have c : Chain N L a q := ⟨h,e⟩
  obtain ⟨i,j,r⟩ := y a q c
  rcases r with r|r
  · exact ⟨i,by omega,f r⟩
  rcases g _ _ _ _ _ _ (c.edge (i:=i) (by omega)) (c.edge (i:=i+1) (by omega))
      (two_at c (by omega)) (two_at c (by omega)) r with q|q
  · exact ⟨i,by omega,q⟩
  exact ⟨i+1,by omega,q⟩

#print axioms two_at
#print axioms flexible_iff
end
end SigmaSkew
