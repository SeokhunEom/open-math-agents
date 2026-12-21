import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1
import Mathlib

-- Step Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos409.erdos_409.variants.sigma_termination.R2.H2.R3.H2.R1.H3.R1
-- Credit: @SeokhunEom
-- H1 := ∃ T : ℕ, ∀ N ≥ T, ∀ H : ℕ → ℤ, ∃ S : Finset (ℤ × ℤ), S.card^96 ≤ N^95 ∧       ∀ a q : ℕ → ℕ,       (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧         a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →       (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →       (∀ t ≤ 6, (q t:ℤ) = (q 0:ℤ) + H t) →         ((q 1:ℤ)-q 0, (a 1:ℤ)-a 0) ∈ S

/-!
For fixed offsets, a starting base determines the first two cofactors.
Write B for the integer 192nd root of N. Group starting bases by the
power band of their smallest base among positions 0 through 5, then
by a subinterval of relative length at most B^(-186).

In each subinterval an integer linear combination of six cofactors
and a constant, with affine polynomial coefficients, gives one rational
relation for the initial mass. After clearing denominators, two choices
agree to enough precision to force exact equality by divisibility.
The squared linear factors ensure that the relation is nontrivial.

Repeated integral pseudodivision bounds exceptional starts in a
subinterval by 27 + 54 B. All remaining starts, across all subintervals,
lie on one polynomial graph of degree at most eleven. Here the sixth
transition is essential, since the product of the six denominator
factors has degree twelve. The cubic case is ruled out at odd bases,
and the higher degree case is counted by a determinant on residue
classes. The global graph is counted just once.
-/

/- A weighted bound for integer polynomials. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}

structure Weight (s : ℤ) (d : ℕ) (u : ℤ) (P : ℤ[X]) : Prop where
  deg : P.natDegree ≤ d
  nonneg : 0 ≤ u
  bound : ∀ k,|P.coeff k| * s^k ≤ u

lemma Weight.weaken (h : Weight s d u P) (a : d ≤ e) (b : u ≤ v) :
    Weight s e v P := ⟨h.deg.trans a,h.nonneg.trans b,fun k => (h.bound k).trans b⟩

lemma Weight.add (h : Weight s d u P) (g : Weight s d v Q) (a : 0 ≤ s) :
    Weight s d (u+v) (P+Q) := by
  refine ⟨natDegree_add_le_of_degree_le h.deg g.deg,add_nonneg h.nonneg g.nonneg,?_⟩
  intro k
  rw [coeff_add]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg a k)).trans
  rw [add_mul]
  exact add_le_add (h.bound k) (g.bound k)

lemma Weight.mul (h : Weight s d u P) (g : Weight s e v Q) (a : 0 ≤ s) :
    Weight s (d+e) (((d+e+1:ℕ):ℤ)*(u*v)) (P*Q) := by
  have f := mul_nonneg h.nonneg g.nonneg
  have l := natDegree_mul_le.trans (Nat.add_le_add h.deg g.deg)
  refine ⟨l,mul_nonneg (by positivity) f,?_⟩
  intro k
  by_cases b : k ≤ d+e
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => P.coeff i * Q.coeff j)]
    apply (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg a k)).trans
    rw [sum_mul]
    have j : (∑ _i ∈ range k.succ, u*v) ≤ (((d+e+1:ℕ):ℤ)*(u*v)) := by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by omega) f
    apply le_trans _ j
    apply sum_le_sum
    intro i r
    have q := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp r))
    rw [abs_mul,show s^k=s^i*s^(k-i) by rw [←pow_add,q],mul_mul_mul_comm]
    exact mul_le_mul (h.bound i) (g.bound _) (by positivity) h.nonneg
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt l (lt_of_not_ge b)),abs_zero,zero_mul]
  exact mul_nonneg (by positivity) f
end
end SigmaShortPin

/- Linear factors and the three coefficients of a transition. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}

def lin (u v : ℤ) : ℤ[X] := C u + C v * X
def L (u : ℤ) := lin u 1
def D (u : ℤ) := L u ^ 2
def S (u : ℤ) := D u + L u
def R (u : ℤ) := S u + 1

@[simp] lemma lin_eval : (lin u v).eval t = u+v*t := by simp [lin]
@[simp] lemma L_eval : (L u).eval t = u+t := by simp [L]

lemma wzero (b : 0 ≤ u) : Weight s d u 0 := by
  exact ⟨by simp,b,fun k => by simpa using b⟩

lemma wone : Weight s d 1 1 := by
  refine ⟨by simp,by decide,?_⟩
  intro k
  cases k <;> simp [coeff_one]

lemma wlin (a : |u| ≤ z) (b : |v| * s ≤ z) : Weight s 1 z (lin u v) := by
  have h : (lin u v).natDegree ≤ 1 := by
    unfold lin
    compute_degree!
  refine ⟨h,(abs_nonneg u).trans a,?_⟩
  rintro (_|_|k)
  · simpa [lin] using a
  · rw [lin,coeff_add,coeff_C,coeff_C_mul,coeff_X_one]
    simpa using b
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simpa using (abs_nonneg u).trans a

lemma factors (a : 1 ≤ s) (b : s ≤ u) :
    Weight s 2 (5*u^2) (D u) ∧ Weight s 2 (5*u^2) (S u) ∧
    Weight s 2 (5*u^2) (R u) := by
  have p : 0 ≤ s := by omega
  have l : Weight s 1 u (L u) :=
    wlin (by rw [abs_of_nonneg (show 0 ≤ u by omega)]) (by simpa using b)
  have d : Weight s 2 (3*u^2) (D u) := by
    simpa [D,sq] using l.mul l p
  have f := d.add (l.weaken (e:=2) (by decide) le_rfl) p
  have i := f.add wone p
  exact ⟨d.weaken le_rfl (by nlinarith),f.weaken le_rfl (by nlinarith),
    i.weaken le_rfl (by nlinarith)⟩
end
end SigmaShortPin

/- Clear denominators together, using the same prefix for every linear form. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}

def E (x : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => D (x i)*E x i
def A (x : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 1
  | i+1 => R (x i)*A x i
def Y (x : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | i+1 => R (x i)*Y x i + S (x i)*(D (x i)*E x i)
def F (x : ℕ → ℤ) (U : ℕ → ℤ[X]) : ℕ → ℤ[X]
  | 0 => 0
  | i+1 => D (x i)*F x U i + U i*A x i
def G (x : ℕ → ℤ) (U : ℕ → ℤ[X]) (V : ℤ[X]) : ℕ → ℤ[X]
  | 0 => V
  | i+1 => D (x i)*G x U V i + U i*Y x i

def Steps (x a : ℕ → ℤ) (t : ℤ) (n : ℕ) : Prop :=
  ∀ i < n, a (i+1)*(x (i+1)+t)^2 = ((x i+t)^2+(x i+t)+1)*a i+((x i+t)^2+(x i+t))

lemma evolve (h : Steps x a t n) :
    (E x n).eval t * (a n * (x n+t)^2) =
      (A x n).eval t * (a 0 * (x 0+t)^2) + (Y x n).eval t := by
  induction n with
  | zero => simp [E,A,Y]
  | succ n ih =>
    specialize ih (fun i b => h i (by omega))
    rw [E,A,Y,eval_mul,eval_mul,eval_add,eval_mul,eval_mul,eval_mul,h n (by omega)]
    simp only [R,S,D,eval_add,eval_pow,L_eval,eval_one]
    linear_combination ((x n+t)^2+(x n+t)+1) * ih

lemma clear (U : ℕ → ℤ[X]) (V : ℤ[X]) (h : Steps x a t n) :
    (E x n).eval t ∣ (F x U n).eval t * (a 0 * (x 0+t)^2) + (G x U V n).eval t := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    have j : Steps x a t n := fun i b => h i (by omega)
    obtain ⟨b,hb⟩ := ih j
    refine ⟨b + (U n).eval t * a n,?_⟩
    rw [E,F,G]
    simp only [eval_mul,eval_add]
    have hd : (D (x n)).eval t = (x n+t)^2 := by simp [D]
    rw [hd]
    linear_combination (x n+t)^2*hb - (U n).eval t * evolve j
end
end SigmaShortPin

/- Recover the last affine coefficient from divisibility by a squared linear factor. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}

lemma primeL (u : ℤ) : Prime (L u) := by
  simpa [L,lin,sub_eq_add_neg,add_comm] using prime_X_sub_C (-u)

lemma degreeD (u : ℤ) : (D u).natDegree = 2 := by
  rw [D,natDegree_pow]
  have j : L u = X + C u := by simp [L,lin,add_comm]
  rw [j,natDegree_X_add_C]

lemma D_ne (u : ℤ) : D u ≠ 0 := pow_ne_zero _ (primeL u).ne_zero

lemma A_pos (x : ℕ → ℤ) (n : ℕ) (t : ℤ) : 0 < (A x n).eval t := by
  induction n with
  | zero => simp [A]
  | succ n ih =>
    rw [A,eval_mul]
    refine mul_pos ?_ ih
    simp only [R,S,D,eval_add,eval_pow,L_eval,eval_one]
    nlinarith [sq_nonneg (2*(x n+t)+1)]

lemma stripD (u : ℤ) (h : D u ∣ P * A x n) : D u ∣ P := by
  have e : ¬ L u ∣ A x n := by
    rintro ⟨k,hk⟩
    have t := A_pos x n (-u)
    rw [hk,eval_mul,L_eval] at t
    simp at t
  rw [D,sq] at h ⊢
  obtain ⟨T,hT⟩ := ((primeL u).dvd_or_dvd ((dvd_mul_right _ _).trans h)).resolve_right e
  rw [hT,mul_assoc] at h
  rw [hT,mul_dvd_mul_iff_left (primeL u).ne_zero]
  exact ((primeL u).dvd_or_dvd ((mul_dvd_mul_iff_left (primeL u).ne_zero).mp h)).resolve_right e

lemma recover (hu : ∀ i < n, (U i).natDegree ≤ 1) (hw : ∀ i < n, (W i).natDegree ≤ 1)
    (h : F x U n = F x W n) : ∀ i < n, U i = W i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [F,F] at h
    have g : D (x n) ∣ (U n - W n) * A x n := by
      refine ⟨F x W n-F x U n,?_⟩
      linear_combination h
    have r : U n = W n := by
      by_contra z
      have m := natDegree_le_of_dvd (stripD _ g) (sub_ne_zero.mpr z)
      rw [degreeD] at m
      have j := natDegree_sub_le (U n) (W n)
      have l := hu n (by omega)
      have k := hw n (by omega)
      omega
    rw [r] at h
    intro i b
    by_cases p : i = n
    · exact p.symm ▸ r
    exact ih (fun j q => hu j (by omega)) (fun j q => hw j (by omega))
      (mul_left_cancel₀ (D_ne _) (add_right_cancel h)) i (by omega)

lemma recoverV (hU : ∀ i < n, U i = W i)
    (h : G x U V n = G x W V' n) : V = V' := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [G,G,hU n (by omega)] at h
    exact ih (fun i b => hU i (by omega)) (mul_left_cancel₀ (D_ne _) (add_right_cancel h))
end
end SigmaShortPin

/- Uniform bounds on all prefixes of six rows. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}

def mass (x : ℕ → ℤ) (n : ℕ) := (E x n).eval 0
def budget (x : ℕ → ℤ) (n : ℕ) := 100000^n * mass x n

@[simp] lemma mass_zero : mass x 0 = 1 := by simp [mass,E]
lemma mass_step : mass x (n+1) = (x n)^2 * mass x n := by simp [mass,E,D]
@[simp] lemma budget_zero : budget x 0 = 1 := by simp [budget]
lemma budget_step : budget x (n+1) = 100000 * (x n)^2 * budget x n := by
  unfold budget
  rw [mass_step,pow_succ]
  ring

lemma mass_pos (h : ∀ i < n, 1 ≤ x i) : 0 < mass x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mass_step]
    exact mul_pos (pow_pos (h n (by omega)) _) (ih (fun i g => h i (by omega)))

lemma Weight.times (p : Weight s d u P) (q : Weight s e v Q)
    (hs : 0 ≤ s) (hn : d+e ≤ 19) : Weight s (d+e) (20*(u*v)) (P*Q) :=
  (p.mul q hs).weaken le_rfl
    (mul_le_mul_of_nonneg_right (by omega) (mul_nonneg p.nonneg q.nonneg))

lemma basicWeight (hn : n ≤ 6) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (hx : ∀ i < n, s ≤ x i ∧ x i ≤ b^386) :
    Weight s (2*n) (budget x n) (E x n) ∧
    Weight s (2*n) (budget x n) (A x n) ∧
    Weight s (2*n+2) (budget x n*b^772) (Y x n) := by
  have h0 : 0 ≤ s := by omega
  have b0 : 0 ≤ b := by omega
  induction n with
  | zero =>
    rw [E,A,Y,budget_zero]
    exact ⟨wone,wone,wzero (by positivity)⟩
  | succ n ih =>
    obtain ⟨e,a,y⟩ := ih (by omega) (fun i h => hx i (by omega))
    obtain ⟨l,r⟩ := hx n (by omega)
    obtain ⟨d,g,f⟩ := factors hs l
    have w := d.times e h0 (by omega)
    have u := f.times a h0 (by omega)
    have j := f.times y h0 (by omega)
    have k := g.times w h0 (by omega)
    have v : 0 ≤ (x n)^2 * budget x n := mul_nonneg (sq_nonneg _) e.nonneg
    have z : 0 ≤ (x n)^2 * budget x n * b^772 := by positivity
    have o : (x n)^2 ≤ b^772 := by
      rw [show 772 = 386*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by omega) r _
    rw [budget_step,E,A,Y]
    refine ⟨w.weaken (by omega) (by linarith only [v]),
      u.weaken (by omega) (by linarith only [v]),?_⟩
    have jk := j.add (k.weaken (e:=2+(2*n+2)) (by omega) le_rfl) h0
    exact jk.weaken (by omega) (by linarith only [mul_le_mul_of_nonneg_left o v,z])
end
end SigmaShortPin

/- Two weighted coefficient ranges for the pigeonhole argument. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}

lemma formWeight (hn : n ≤ 6) (hs : 1 ≤ s) (hb : 1 ≤ b)
    (hx : ∀ i < n, s ≤ x i ∧ x i ≤ b^386)
    (hu : ∀ i < n, Weight s 1 (b^336*s^2) (U i))
    (hv : Weight s 1 (b^1108) V) :
    Weight s (2*n+1) (budget x n*b^336) (F x U n) ∧
    Weight s (2*n+1) (budget x n*b^1108) (G x U V n) := by
  have h0 : 0 ≤ s := by omega
  have b0 : 0 ≤ b := by omega
  induction n with
  | zero =>
    rw [F,G,budget_zero,one_mul,one_mul]
    exact ⟨wzero (by positivity),hv⟩
  | succ n ih =>
    have h : ∀ i < n, s ≤ x i ∧ x i ≤ b^386 := fun i hi => hx i (by omega)
    obtain ⟨f,g⟩ := ih (by omega) h (fun i hi => hu i (by omega))
    obtain ⟨_,a,y⟩ := basicWeight (by omega : n ≤ 6) hs hb h
    obtain ⟨l,_⟩ := hx n (by omega)
    have d := (factors hs l).1
    have u := hu n (by omega)
    have j := u.times a h0 (by omega)
    have k := u.times y h0 (by omega)
    have w := (d.times f h0 (by omega)).add
      (j.weaken (e:=2+(2*n+1)) (by omega) le_rfl) h0
    have z := (d.times g h0 (by omega)).add
      (k.weaken (e:=2+(2*n+1)) (by omega) le_rfl) h0
    have o : s^2 ≤ (x n)^2 := pow_le_pow_left₀ h0 l _
    have p := a.nonneg
    have t : 0 ≤ budget x n*b^336 := by positivity
    have r : 0 ≤ budget x n*b^1108 := by positivity
    rw [F,G,budget_step]
    refine ⟨w.weaken (by omega) ?_,z.weaken (by omega) ?_⟩
    · linarith only [mul_le_mul_of_nonneg_right o t,mul_nonneg (sq_nonneg s) t]
    · linarith only [mul_le_mul_of_nonneg_right o r,mul_nonneg (sq_nonneg s) r]

lemma mass_upper (hb : 1 ≤ b) (hx : ∀ i < n, 1 ≤ x i ∧ x i ≤ b^386) :
    mass x n ≤ b^(772*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p := hx n (by omega)
    have u : (x n)^2 ≤ b^772 := by
      rw [show 772 = 386*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by omega) p.2 _
    rw [mass_step,Nat.mul_succ,pow_add,mul_comm (x n ^ 2)]
    exact mul_le_mul (ih (fun i h => hx i (by omega))) u (sq_nonneg _) (pow_nonneg (by omega) _)
end
end SigmaShortPin

/- A shifted integer quotient, including the case of a single interval. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

def bucket (b r : ℤ) (p k : ℕ) (z : ℤ) : ℤ :=
  (1000000 * (z + 100000^6*r*b^p)) / (r*b^(186*k))

lemma bucket_range (hb : 2000000*100000^6 < b) (hr : 0 < r)
    (h : |z| ≤ 100000^6*r*b^p) :
    0 ≤ bucket b r p k z ∧ bucket b r p k z < b^(p+3-186*k) := by
  have b1 : 1 ≤ b := by omega
  have b0 : 0 < b := by omega
  obtain ⟨l,u⟩ := abs_le.mp h
  refine ⟨Int.ediv_nonneg (mul_nonneg (by decide) (by linarith)) (by positivity),?_⟩
  apply (Int.ediv_lt_iff_lt_mul (by positivity : 0 < r*b^(186*k))).mpr
  calc
    _ ≤ (2000000*100000^6) * (r*b^p) := by linarith
    _ < b * (r*b^p) := mul_lt_mul_of_pos_right hb (by positivity)
    _ = b^(p+1) * r := by rw [pow_succ]; ring
    _ ≤ b^(p+3-186*k+186*k)*r :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ b1 (by omega)) hr.le
    _ = _ := by rw [pow_add]; ring

lemma quotient_close (hr : 0 < r) (h : u/r = v/r) : |u-v| ≤ r := by
  have a := Int.lt_ediv_add_one_mul_self u hr
  have b := Int.lt_ediv_add_one_mul_self v hr
  have c := Int.ediv_mul_le u hr.ne'
  have d := Int.ediv_mul_le v hr.ne'
  rw [h] at a c
  rw [abs_sub_le_iff]
  constructor <;> linarith

lemma bucket_close (hb : 0 < b) (hr : 0 < r) (h : bucket b r p k u = bucket b r p k v) :
    1000000 * |u-v| ≤ r*b^(186*k) := by
  have m := quotient_close (by positivity : 0 < r*b^(186*k)) h
  rw [show 1000000*(u+100000^6*r*b^p)-1000000*(v+100000^6*r*b^p) =
    1000000*(u-v) by ring,abs_mul,abs_of_pos (by decide : (0:ℤ) < 1000000)] at m
  exact m
end
end SigmaShortPin

/- Encode all coefficients in a finite product. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

abbrev Digits (B p : ℕ) := (k : Fin 14) → Fin (B^(p+3-186*k.val))

def scale (P : ℤ[X]) (s b : ℤ) (q k : ℕ) := P.coeff k * s^k * b^q

lemma scale_bound (hs : 0 ≤ s) (hb : 0 ≤ b)
    (h : Weight s 13 (100000^6*r*b^p) P) :
    |scale P s b q k| ≤ 100000^6*r*b^(p+q) := by
  rw [scale,abs_mul,abs_mul,abs_of_nonneg (pow_nonneg hs _),abs_of_nonneg (pow_nonneg hb _),
    pow_add,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.bound k) (pow_nonneg hb _)

def code (q : ℕ) (hs : 0 ≤ s) (hb : 2000000*100000^6 < (B:ℤ)) (hr : 0 < r)
    (h : Weight s 13 (100000^6*r*(B:ℤ)^p) P) : Digits B (p+q) :=
  fun k =>
    let g := bucket_range (k:=k.val) hb hr (scale_bound (q:=q) (k:=k.val) hs (by positivity) h)
    ⟨(bucket B r (p+q) k.val (scale P s B q k.val)).toNat,
      (Int.toNat_lt g.1).mpr (by push_cast; exact g.2)⟩

lemma code_eq (hs : 0 ≤ s) (hb : 2000000*100000^6 < (B:ℤ)) (hr : 0 < r)
    (h : Weight s 13 (100000^6*r*(B:ℤ)^p) P)
    (g : Weight s 13 (100000^6*r*(B:ℤ)^p) Q)
    (eq : code q hs hb hr h = code q hs hb hr g) (hk : k < 14) :
    1000000 * |(P-Q).coeff k| * s^k * (B:ℤ)^q ≤ r*(B:ℤ)^(186*k) := by
  have e := congrArg (fun f : Digits B (p+q) => ((f ⟨k,hk⟩).val:ℤ)) eq
  change ((bucket B r (p+q) k (scale P s B q k)).toNat:ℤ) =
    ((bucket B r (p+q) k (scale Q s B q k)).toNat:ℤ) at e
  rw [Int.toNat_of_nonneg (bucket_range hb hr (scale_bound hs (by positivity) h)).1,
    Int.toNat_of_nonneg (bucket_range hb hr (scale_bound hs (by positivity) g)).1] at e
  have l := bucket_close (by omega : 0 < (B:ℤ)) hr e
  unfold scale at l
  rw [←sub_mul,←sub_mul,←coeff_sub,abs_mul,abs_mul,
    abs_of_nonneg (pow_nonneg hs _),abs_of_nonneg (pow_nonneg (Int.natCast_nonneg B) _),
    ←mul_assoc,←mul_assoc] at l
  exact l
end
end SigmaShortPin

/- On a short interval, equal codes make every term small. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

lemma smallTerm (hb : 0 < b) (ht : |t| * b^186 ≤ s)
    (h : 1000000 * |u| * s^k * b^q ≤ r*b^(186*k)) :
    1000000 * |u*t^k| * b^q ≤ r := by
  apply (mul_le_mul_iff_left₀ (show 0 < b^(186*k) by positivity)).mp
  have a := pow_le_pow_left₀ (by positivity) ht k
  rw [mul_pow,←pow_mul] at a
  rw [abs_mul,abs_pow]
  calc
    _ = 1000000 * |u| * (|t|^k*b^(186*k)) * b^q := by ring
    _ ≤ 1000000 * |u| * s^k * b^q := by gcongr
    _ ≤ _ := h

lemma code_eval (hs : 0 ≤ s) (hb : 2000000*100000^6 < (B:ℤ)) (hr : 0 < r)
    (h : Weight s 13 (100000^6*r*(B:ℤ)^p) P)
    (g : Weight s 13 (100000^6*r*(B:ℤ)^p) Q)
    (eq : code q hs hb hr h = code q hs hb hr g) (ht : |t| * (B:ℤ)^186 ≤ s) :
    1000000 * |(P-Q).eval t| * (B:ℤ)^q ≤ 14*r := by
  have hq : (P-Q).natDegree < 14 :=
    Nat.lt_succ_of_le ((natDegree_sub_le _ _).trans (max_le h.deg g.deg))
  rw [eval_eq_sum_range' hq]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by decide : (0:ℤ) ≤ 1000000))
    (pow_nonneg (Int.natCast_nonneg B) q)).trans
  rw [Finset.mul_sum,Finset.sum_mul]
  have c : ∑ _i ∈ range 14, r = 14*r := by simp
  apply le_trans _ c.le
  exact sum_le_sum fun i e => smallTerm (by omega : 0 < (B:ℤ)) ht
    (code_eq hs hb hr h g eq (mem_range.mp e))

lemma mass_eval (hb : 2 ≤ b) (hs : 1 ≤ s)
    (hx : ∀ i < n, s ≤ x i) (ht : |t| * b^186 ≤ s) :
    mass x n ≤ 4^n * (E x n).eval t := by
  have r : 2 ≤ b^186 := hb.trans (le_self_pow₀ (by omega) (by decide))
  have h : 2 * |t| ≤ s := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left r (abs_nonneg _)).trans ht
  induction n with
  | zero => simp [E]
  | succ n ih =>
    specialize ih (fun i hh => hx i (by omega))
    have a := hx n (by omega)
    have neg := neg_le_abs t
    have c : (x n)^2 ≤ 4 * (x n+t)^2 := by
      rw [show 4 * (x n+t)^2 = (2*(x n+t))^2 by ring]
      exact pow_le_pow_left₀ (by omega) (by omega) _
    rw [mass_step,E,eval_mul,D,eval_pow,L_eval,pow_succ (4:ℤ) n]
    have p : 0 ≤ mass x n := (mass_pos (fun i hi => hs.trans (hx i (by omega)))).le
    have k := mul_le_mul c ih p (by positivity)
    linarith only [k]
end
end SigmaShortPin

/- There are strictly more choices of forms than possible pairs of codes. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

abbrev Draw (B M : ℕ) :=
  (Fin 6 → Fin (B^336*M^2) × Fin (B^336*M)) × Fin (B^1108) × Fin (B^722)

lemma digits_card : Fintype.card (Digits B p) = B^(∑ i : Fin 14, (p+3-186*i.val)) := by
  simp only [Digits,Fintype.card_pi,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]

lemma code_card : Fintype.card (Digits B 1301 × Digits B 1108) = B^9100 := by
  rw [Fintype.card_prod,digits_card,digits_card,←pow_add]
  congr 1

lemma draw_card (hm : B^192 ≤ M) : B^9318 ≤ Fintype.card (Draw B M) := by
  simp only [Draw,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  calc
    _ = (B^336*(B^192)^2*(B^336*B^192))^6*(B^1108*B^722) := by ring
    _ ≤ _ := by gcongr

lemma many (hb : 1 < B) (hm : B^192 ≤ M) :
    Fintype.card (Digits B 1301 × Digits B 1108) < Fintype.card (Draw B M) := by
  rw [code_card]
  exact (pow_lt_pow_right₀ hb (show 9100 < 9318 by decide)).trans_le (draw_card hm)
end
end SigmaShortPin

/- Independent integral coefficients for each row and the constant term. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

def pencil (v : Fin i × Fin j) := lin v.1.val v.2.val

lemma pencil_injective : Function.Injective (pencil (i:=i) (j:=j)) := by
  intro a b h
  have p := congrArg (eval 0) h
  have q := congrArg (eval 1) h
  simp [pencil] at p q
  apply Prod.ext <;> apply Fin.ext <;> omega

lemma pencil_weight (v : Fin i × Fin j) (hj : j*M ≤ i) :
    Weight M 1 i (pencil v) := by
  apply wlin
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast v.1.isLt.le
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.mul_le_mul_right M v.2.isLt.le).trans hj

def rows (v : Draw B M) (i : ℕ) : ℤ[X] :=
  if h : i < 6 then pencil (v.1 ⟨i,h⟩) else 0

lemma rows_weight (v : Draw B M) (hi : i < 6) :
    Weight M 1 ((B:ℤ)^336*(M:ℤ)^2) (rows v i) := by
  rw [rows,dif_pos hi]
  have h := pencil_weight (v.1 ⟨i,hi⟩) (M:=M) (by rw [mul_assoc,sq])
  push_cast at h
  exact h

lemma tail_weight (v : Draw B M) (hm : M ≤ B^386) :
    Weight M 1 ((B:ℤ)^1108) (pencil v.2) := by
  have e : B^722*M ≤ B^1108 := by
    calc
      _ ≤ B^722*B^386 := Nat.mul_le_mul_left _ hm
      _ = _ := by rw [←pow_add]
  have h := pencil_weight v.2 e
  push_cast at h
  exact h

lemma unique_draw (x : ℕ → ℤ) (v w : Draw B M)
    (a : F x (rows v) 6 = F x (rows w) 6)
    (b : G x (rows v) (pencil v.2) 6 = G x (rows w) (pencil w.2) 6) : v = w := by
  have r := recover (fun _ j => (rows_weight v j).deg) (fun _ j => (rows_weight w j).deg) a
  refine Prod.ext ?_ (pencil_injective (recoverV r b))
  funext k
  apply pencil_injective
  simpa [rows,k.isLt] using r k.val k.isLt
end
end SigmaShortPin

/- A small multiple of the common denominator vanishes. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

lemma exact_zero (hr : 0 < r) (hd : r ≤ 4^6*z)
    (hf : 1000000 * |u| * b^965 ≤ 14*r)
    (hg : 1000000 * |v| ≤ 14*r)
    (hy : |y| ≤ b^965) (h : z ∣ u*y+v) : u*y+v = 0 := by
  by_contra he
  have ha : z ∣ |u*y+v| := by
    rcases le_total 0 (u*y+v) with e|e
    · rwa [abs_of_nonneg e]
    rw [abs_of_nonpos e]
    exact dvd_neg.mpr h
  have hz := Int.le_of_dvd (abs_pos.mpr he) ha
  have hl := abs_add_le (u*y) v
  rw [abs_mul] at hl
  have hp := mul_le_mul_of_nonneg_left hy (abs_nonneg u)
  linarith

structure Cell (B M : ℕ) (x : ℕ → ℤ) : Prop where
  large : 2000000*100000^6 < (B:ℤ)
  lo : B^192 ≤ M
  hi : M ≤ B^386
  row : ∀ i < 6, (M:ℤ) ≤ x i ∧ x i ≤ (B:ℤ)^386

lemma Cell.two (h : Cell B M x) : 2 ≤ (B:ℤ) := by
  have := h.large
  omega

lemma Cell.one (h : Cell B M x) : 1 ≤ (M:ℤ) := by
  have := h.two
  have hB : 0 < B := by omega
  have := h.lo
  have : 0 < B^192 := by positivity
  omega

lemma Cell.pos (h : Cell B M x) : 0 < mass x 6 :=
  mass_pos (fun i g => h.one.trans (h.row i g).1)

def lhs (x : ℕ → ℤ) (v : Draw B M) := F x (rows v) 6
def rhs (x : ℕ → ℤ) (v : Draw B M) := G x (rows v) (pencil v.2) 6

lemma Cell.weight (h : Cell B M x) (v : Draw B M) :
    Weight M 13 (100000^6 * mass x 6 * (B:ℤ)^336) (lhs x v) ∧
    Weight M 13 (100000^6 * mass x 6 * (B:ℤ)^1108) (rhs x v) :=
  formWeight le_rfl h.one (le_trans (by decide) h.two) h.row
    (fun _ g => rows_weight v g) (tail_weight v h.hi)

def Cell.encode (h : Cell B M x) (v : Draw B M) : Digits B 1301 × Digits B 1108 :=
  (code 965 (by positivity) h.large h.pos (h.weight v).1,
   code 0 (by positivity) h.large h.pos (h.weight v).2)

lemma Cell.same (h : Cell B M x) (v w : Draw B M) (eq : h.encode v = h.encode w)
    (ht : |t| * (B:ℤ)^186 ≤ M) (ha : Steps x a t 6)
    (hy : |a 0*(x 0+t)^2| ≤ (B:ℤ)^965) :
    (lhs x v-lhs x w).eval t * (a 0*(x 0+t)^2) + (rhs x v-rhs x w).eval t = 0 := by
  have e := code_eval (q:=965) (by positivity) h.large h.pos (h.weight v).1 (h.weight w).1
    (congrArg Prod.fst eq) ht
  have f := code_eval (q:=0) (by positivity) h.large h.pos (h.weight v).2 (h.weight w).2
    (congrArg Prod.snd eq) ht
  rw [pow_zero,mul_one] at f
  apply exact_zero h.pos (mass_eval h.two h.one (fun i j => (h.row i j).1) ht) e f hy
  rw [eval_sub,eval_sub,sub_mul,sub_add_sub_comm]
  exact dvd_sub (clear _ _ ha) (clear _ _ ha)
end
end SigmaShortPin

/- One bounded rational relation shared by every translated chain in the interval. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}

lemma Weight.sub (h : Weight s d u P) (g : Weight s d v Q) (a : 0 ≤ s) :
    Weight s d (u+v) (P-Q) := by
  rw [sub_eq_add_neg]
  refine h.add ⟨?_,g.nonneg,?_⟩ a
  · simpa using g.deg
  · intro k
    simpa using g.bound k

lemma Cell.small (h : Cell B M x) (hp : p ≤ 1108)
    (f : Weight M 13 (100000^6 * mass x 6 * (B:ℤ)^p) P)
    (g : Weight M 13 (100000^6 * mass x 6 * (B:ℤ)^p) Q) :
    Weight 1 13 ((B:ℤ)^5741) (P-Q) := by
  have v := f.sub g (by positivity)
  have a := h.large
  have j := h.one
  have w := h.two
  have z : 1 ≤ (B:ℤ) := by omega
  have m := h.pos
  have t := mass_upper z (n:=6) (x:=x)
    (fun i k => ⟨j.trans (h.row i k).1,(h.row i k).2⟩)
  refine ⟨v.deg,by positivity,?_⟩
  intro k
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one j k) (abs_nonneg _)).trans
  apply (v.bound k).trans
  calc
    _ = (2*100000^6)*mass x 6*(B:ℤ)^p := by ring
    _ ≤ (B:ℤ)*(B:ℤ)^(772*6)*(B:ℤ)^1108 := by
      exact mul_le_mul (mul_le_mul (by omega) t m.le (by positivity))
        (pow_le_pow_right₀ z hp) (by positivity) (by positivity)
    _ = _ := by ring

theorem Cell.relation (h : Cell B M x) :
    ∃ P Q : ℤ[X], Weight 1 13 ((B:ℤ)^5741) P ∧ Weight 1 13 ((B:ℤ)^5741) Q ∧
    (P ≠ 0 ∨ Q ≠ 0) ∧ ∀ (t : ℤ) (a : ℕ → ℤ), |t| * (B:ℤ)^186 ≤ M → Steps x a t 6 →
      |a 0*(x 0+t)^2| ≤ (B:ℤ)^965 → P.eval t * (a 0*(x 0+t)^2) = Q.eval t := by
  have a := h.two
  obtain ⟨v,w,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt h.encode
    (many (by omega) h.lo)
  refine ⟨lhs x v-lhs x w,rhs x w-rhs x v,
    h.small (by decide : 336 ≤ 1108) (h.weight v).1 (h.weight w).1,
    h.small le_rfl (h.weight w).2 (h.weight v).2,?_,?_⟩
  · by_contra! c
    exact ne (unique_draw x v w (sub_eq_zero.mp c.1) (sub_eq_zero.mp c.2).symm)
  intro t a ht ha hy
  have r := h.same v w e ht ha hy
  rw [eval_sub (p:=rhs x v)] at r
  rw [eval_sub (p:=rhs x w)]
  linarith only [r]
end
end SigmaShortPin

/- A single integral elimination step lowers the degree. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

def Height (b : ℤ) (k : ℕ) (P : ℤ[X]) : Prop := ∀ i, |P.coeff i| ≤ b^k

lemma Height.lc (h : Height b k P) : |P.leadingCoeff| ≤ b^k := h _

lemma Height.mono (h : Height b k P) (hb : 1 ≤ b) (hkl : k ≤ l) : Height b l P :=
  fun i => (h i).trans (pow_le_pow_right₀ hb hkl)

def shave (P Q : ℤ[X]) :=
  C Q.leadingCoeff * P - C P.leadingCoeff * Q * X^(P.natDegree-Q.natDegree)

lemma shave_drop (hp : P ≠ 0) (hq : Q ≠ 0) (g : Q.natDegree ≤ P.natDegree) :
    shave P Q = 0 ∨ (shave P Q).natDegree < P.natDegree := by
  have p := leadingCoeff_ne_zero.mpr hp
  have q := leadingCoeff_ne_zero.mpr hq
  have h := mul_ne_zero (C_ne_zero.mpr q) hp
  have j := mul_ne_zero (C_ne_zero.mpr p) hq
  have r := mul_ne_zero j (pow_ne_zero (P.natDegree-Q.natDegree) X_ne_zero)
  have e : (C Q.leadingCoeff * P).degree =
      (C P.leadingCoeff * Q * X^(P.natDegree-Q.natDegree)).degree := by
    rw [degree_eq_natDegree h,degree_eq_natDegree r,natDegree_mul_X_pow _ j,
      natDegree_C_mul p,natDegree_C_mul q,Nat.add_sub_of_le g]
  have v := degree_sub_lt_left e h (by simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,
    one_mul,mul_comm])
  by_cases t : shave P Q = 0
  · exact Or.inl t
  right
  unfold shave at *
  rw [degree_eq_natDegree t,degree_eq_natDegree h,natDegree_C_mul q] at v
  exact_mod_cast v

lemma shave_height (hb : 2 ≤ b) (hp : Height b k P) (hq : Height b k Q) :
    Height b (k+k+1) (shave P Q) := by
  have a : 0 ≤ b := by omega
  have f := pow_nonneg a k
  intro i
  rw [shave,coeff_sub,coeff_C_mul,coeff_mul_X_pow']
  apply (abs_sub _ _).trans
  have j : b^k*b^k+b^k*b^k ≤ b^(k+k+1) := by
    rw [pow_succ,pow_add]
    linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg f f)]
  apply le_trans _ j
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul hq.lc (hp _) (abs_nonneg _) f
  split
  · rw [coeff_C_mul,abs_mul]
    exact mul_le_mul hp.lc (hq _) (abs_nonneg _) f
  · rw [abs_zero]
    exact mul_nonneg f f
end
end SigmaShortPin

/- For bounded degree and height, integer pseudodivision has bounded cost. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

def Division (P Q T Z : ℤ[X]) (c : ℤ) : Prop :=
  C c * P = Q*T+Z ∧ (Z = 0 ∨ Z.natDegree < Q.natDegree)

lemma Division.lift (h : Division (shave P Q) Q T Z c) :
    Division P Q (T + C c * C P.leadingCoeff * X^(P.natDegree-Q.natDegree))
      Z (c*Q.leadingCoeff) := by
  obtain ⟨e,f⟩ := h
  refine ⟨?_,f⟩
  rw [map_mul]
  unfold shave at e
  linear_combination e

lemma pseudo (n H : ℕ) : ∃ K : ℕ, ∀ (b : ℤ), 2 ≤ b → ∀ P Q : ℤ[X],
    Q ≠ 0 → (P = 0 ∨ P.natDegree < n) → Height b H P → Height b H Q →
    ∃ (c : ℤ) (T Z : ℤ[X]), c ≠ 0 ∧ |c| ≤ b^K ∧ Height b K Z ∧ Division P Q T Z c := by
  induction n generalizing H with
  | zero =>
    refine ⟨0,fun b hb P Q _ hp _ _ => ?_⟩
    have p := hp.resolve_right (Nat.not_lt_zero _)
    subst P
    refine ⟨1,0,0,by decide,by simp,?_,?_⟩
    · intro i; simp
    · simp [Division]
  | succ n ih =>
    obtain ⟨K,j⟩ := ih (H+H+1)
    refine ⟨K+H,fun b hb P Q hq hp h g => ?_⟩
    have b1 : 1 ≤ b := by omega
    by_cases l : P = 0 ∨ P.natDegree < Q.natDegree
    · refine ⟨1,0,P,by decide,?_,h.mono b1 (by omega),?_,l⟩
      · rw [abs_one]
        exact one_le_pow₀ b1
      · simp
    push Not at l
    have p := hp.resolve_left l.1
    have u : shave P Q = 0 ∨ (shave P Q).natDegree < n :=
      (shave_drop l.1 hq l.2).imp_right (fun f => by omega)
    obtain ⟨c,T,Z,hc,cc,zz,dv⟩ := j b hb (shave P Q) Q hq u
      (shave_height hb h g) (g.mono b1 (by omega))
    refine ⟨_,_,_,mul_ne_zero hc (leadingCoeff_ne_zero.mpr hq),?_,
      zz.mono b1 (by omega),dv.lift⟩
    rw [abs_mul,pow_add]
    exact mul_le_mul cc g.lc (abs_nonneg _) (pow_nonneg (by omega) _)
end
end SigmaShortPin

/- The last exact division produces a nonconstant polynomial with few possible values. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

def Sparse (b : ℤ) (K d : ℕ) (P Q : ℤ[X]) : Prop :=
  ∃ (c : ℤ) (T Z : ℤ[X]), c ≠ 0 ∧ |c| ≤ b^K ∧ Z ≠ 0 ∧ Z.natDegree ≤ d ∧
    0 < T.natDegree ∧ T.natDegree ≤ d ∧
    ∀ t : ℤ, Q.eval t ∣ P.eval t → Z.eval t = 0 ∨ T.eval t ∣ c

lemma Sparse.pull (h : Sparse b K d P Q) (hb : 1 ≤ b) (le : K ≤ H)
    (g : ∀ t : ℤ, Q.eval t ∣ Z.eval t → Q.eval t ∣ P.eval t) : Sparse b H d Z Q := by
  obtain ⟨c,A,B,e,f,j,k,l,m,r⟩ := h
  exact ⟨c,A,B,e,f.trans (pow_le_pow_right₀ hb le),j,k,l,m,fun t ht => r t (g t ht)⟩

lemma Division.dvd (h : Division P Q T Z c) (t : ℤ) {v : ℤ}
    (p : v ∣ P.eval t) (q : v ∣ Q.eval t) : v ∣ Z.eval t := by
  have e := congrArg (eval t) h.1
  rw [eval_mul,eval_C,eval_add,eval_mul] at e
  rw [eq_sub_iff_add_eq'.mpr e.symm]
  exact dvd_sub (dvd_mul_of_dvd_right p _) (dvd_mul_of_dvd_left q _)

lemma lastDivision (hq : Q ≠ 0) (hp : P ≠ 0) (g : P.natDegree < Q.natDegree)
    (hd : Q.natDegree ≤ d) (hc : c ≠ 0) (h : |c| ≤ b^K)
    (he : C c * Q = P*T) : Sparse b K d P Q := by
  have n := mul_ne_zero (C_ne_zero.mpr hc) hq
  have u : T ≠ 0 := by
    intro f
    rw [he,f,mul_zero] at n
    contradiction
  have r := congrArg natDegree he
  rw [natDegree_C_mul hc,natDegree_mul hp u] at r
  refine ⟨c,T,P,hc,h,hp,by omega,by omega,by omega,?_⟩
  intro t ht
  by_cases p : P.eval t = 0
  · exact Or.inl p
  have q : Q.eval t ≠ 0 := by
    intro e
    rw [e,zero_dvd_iff] at ht
    contradiction
  right
  obtain ⟨z,hz⟩ := ht
  have e := congrArg (eval t) he
  rw [eval_mul,eval_C,eval_mul,hz] at e
  refine ⟨z,mul_left_cancel₀ q ?_⟩
  linear_combination e
end
end SigmaShortPin

/- Repeatedly divide the original denominator by a strictly smaller remainder. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

lemma descent (n d H : ℕ) : ∃ K : ℕ, ∀ (b : ℤ), 2 ≤ b → ∀ P Q : ℤ[X],
    Q ≠ 0 → P ≠ 0 → Q.natDegree ≤ d → P.natDegree < Q.natDegree → P.natDegree < n →
      Height b H P → Height b H Q → Sparse b K d P Q := by
  induction n generalizing H with
  | zero => exact ⟨0,fun _ _ _ _ _ _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨k,j⟩ := pseudo (d+1) H
    obtain ⟨l,r⟩ := ih (k+H)
    refine ⟨k+l,fun b hb P Q hq hp hd gh hn u v => ?_⟩
    have h1 : 1 ≤ b := by omega
    obtain ⟨c,T,Z,hc,cc,zz,dv⟩ := j b hb Q P hp (Or.inr (by omega)) v u
    by_cases ez : Z = 0
    · have e := dv.1
      rw [ez,add_zero] at e
      exact lastDivision hq hp gh hd hc (cc.trans (pow_le_pow_right₀ h1 (by omega))) e
    have h := dv.2.resolve_left ez
    have sp := r b hb Z Q hq ez hd (h.trans gh) (by omega) (zz.mono h1 (by omega))
      (v.mono h1 (by omega))
    exact sp.pull h1 (by omega) (fun t ht => dv.dvd t dvd_rfl ht)

def PolyCase (b : ℤ) (K : ℕ) (P Q : ℤ[X]) : Prop :=
  ∃ (c : ℤ) (T : ℤ[X]), c ≠ 0 ∧ |c| ≤ b^K ∧ C c * P = Q*T

lemma dichotomy (d H : ℕ) : ∃ K : ℕ, ∀ (b : ℤ), 2 ≤ b → ∀ P Q : ℤ[X],
    Q ≠ 0 → P.natDegree ≤ d → Q.natDegree ≤ d → Height b H P → Height b H Q →
      PolyCase b K P Q ∨ Sparse b K d P Q := by
  obtain ⟨k,j⟩ := pseudo (d+1) H
  obtain ⟨l,r⟩ := descent d d (k+H)
  refine ⟨k+l,fun b hb P Q hq pd qd u v => ?_⟩
  have h1 : 1 ≤ b := by omega
  obtain ⟨c,T,Z,hc,cc,zz,dv⟩ := j b hb P Q hq (Or.inr (by omega)) u v
  by_cases ez : Z = 0
  · have e := dv.1
    rw [ez,add_zero] at e
    exact Or.inl ⟨c,T,hc,cc.trans (pow_le_pow_right₀ h1 (by omega)),e⟩
  have g := dv.2.resolve_left ez
  have sp := r b hb Z Q hq ez qd g (by omega) (zz.mono h1 (by omega)) (v.mono h1 (by omega))
  exact Or.inr (sp.pull h1 (by omega) (fun t ht => dv.dvd t ht dvd_rfl))
end
end SigmaShortPin

/- A uniform divisor estimate at a fixed height exponent. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

namespace FactorCounting
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · simp only [filter_singleton, hsmall, ↓reduceIte, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/oeis-a384336.R1.H1.lean#L3551-L3603 (via LTS Wiki)
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

end FactorCounting
lemma tau_limit (K : ℕ) : ∃ b : ℕ, ∀ B ≥ b, ∀ m ≤ B^K, m.divisors.card ≤ B := by
  obtain ⟨c,hc,g⟩ := FactorCounting.exists_card_divisors_pow_le (show 1 ≤ K+1 by omega)
  refine ⟨c,fun B h m hm => ?_⟩
  have e : m.divisors.card ^ (K+1) ≤ B^(K+1) := by
    rw [pow_succ B K,mul_comm (B^K)]
    exact (g m).trans (Nat.mul_le_mul h hm)
  exact le_of_pow_le_pow_left₀ (by omega : K+1 ≠ 0) (by omega) e
end
end SigmaShortPin

/- A nonpolynomial quotient has few integral values at integral arguments. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

def signed (a : ℤ) : Finset ℤ :=
  a.natAbs.divisors.image (fun m : ℕ => (m:ℤ)) ∪
    a.natAbs.divisors.image (fun m : ℕ => -(m:ℤ))

lemma signed_mem {a b : ℤ} (e : a∣b) (n : b≠0) : a∈signed b := by
  have h := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr e,Int.natAbs_ne_zero.mpr n⟩
  rcases Int.natAbs_eq a with u|u
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,u.symm⟩)
  exact mem_union_right _ (mem_image.mpr ⟨_,h,u.symm⟩)
lemma roots_le (P : ℤ[X]) : P.roots.toFinset.card ≤ P.natDegree :=
  P.roots.toFinset_card_le.trans (card_roots' P)

lemma root_of (h : P ≠ 0) (e : P.eval t = 0) : t ∈ P.roots.toFinset :=
  Multiset.mem_toFinset.mpr ((mem_roots h).mpr e)

lemma Sparse.cover (h : Sparse B K d P Q) (g : ∀ m ≤ B^K, m.divisors.card ≤ B) :
    ∃ X : Finset ℤ, X.card ≤ d+2*B*d ∧ ∀ t : ℤ, Q.eval t ∣ P.eval t → t ∈ X := by
  obtain ⟨c,T,Z,hc,cc,ez,dz,pt,dt,u⟩ := h
  have f : c.natAbs ≤ B^K := by
    rw [←Int.natCast_natAbs] at cc
    exact_mod_cast cc
  have w : (signed c).card ≤ 2*B := by
    rw [two_mul]
    exact (card_union_le _ _).trans
      (Nat.add_le_add (card_image_le.trans (g _ f)) (card_image_le.trans (g _ f)))
  let L := fun a : ℤ => (T-C a).roots.toFinset
  refine ⟨Z.roots.toFinset ∪ (signed c).biUnion L,?_,?_⟩
  · have j := card_biUnion_le_card_mul (signed c) L d (fun a _ => by
      exact (roots_le _).trans (by rwa [natDegree_sub_C]))
    exact (card_union_le _ _).trans
      (Nat.add_le_add ((roots_le _).trans dz) (j.trans (Nat.mul_le_mul_right _ w)))
  intro t ht
  rcases u t ht with e|e
  · exact mem_union_left _ (root_of ez e)
  have n : T-C (T.eval t) ≠ 0 := by
    intro s
    rw [sub_eq_zero.mp s,natDegree_C] at pt
    contradiction
  exact mem_union_right _ (mem_biUnion.mpr ⟨_,signed_mem e hc,root_of n (by simp)⟩)

theorem point_alternative (d H : ℕ) : ∃ K L : ℕ, ∀ B ≥ L, ∀ P Q : ℤ[X],
    Q ≠ 0 → P.natDegree ≤ d → Q.natDegree ≤ d → Height B H P → Height B H Q →
      PolyCase B K P Q ∨
      ∃ X : Finset ℤ, X.card ≤ d+2*B*d ∧ ∀ t : ℤ, Q.eval t ∣ P.eval t → t ∈ X := by
  obtain ⟨K,g⟩ := dichotomy d H
  obtain ⟨L,e⟩ := tau_limit K
  refine ⟨K,L+2,fun B h P Q n p q u v => ?_⟩
  exact (g B (by omega) P Q n p q u v).imp_right fun s => s.cover (e B (by omega))
end
end SigmaShortPin

namespace SigmaAffineLift
open Polynomial
def Matches (A B : ℚ[X]) (q r : ℤ) (l : ℚ) :=
  ∀ t : ℚ,(A.eval t+1)*(t^2+t+1)-1 = B.eval (l*(t-q)+r)*(l*(t-q)+r)^2
end SigmaAffineLift


/- Measure deviations from the exact formal solution P(T) = -T. A coefficient identity is valid without height bounds. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}

structure Delta where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

def delta (P : ℚ[X]) : Delta := ⟨P.coeff 0,P.coeff 1+1,P.coeff 2,P.coeff 3⟩

def Delta.val (u : Delta) (t : ℚ) := u.a + (u.b-1)*t + u.c*t^2 + u.d*t^3

lemma delta_eval (p : A.natDegree ≤ 3) (t : ℚ) : (delta A).val t=A.eval t := by
  rw [eval_eq_sum_range' (by omega : A.natDegree < 4)]
  simp [Delta.val,delta,sum_range_succ]

lemma six {a b c d e f : ℚ} (p : ∀ i : ℚ,a+b*i+c*i^2+d*i^3+e*i^4+f*i^5=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have h := p 0
  have i := p 1
  have j := p (-1)
  have k := p 2
  have l := p (-2)
  have m := p 3
  clear p
  norm_num at *
  constructor
  · exact h
  all_goals repeat' first | constructor | linarith
end
end SigmaOffset

/- Compare the six coefficients around the even rational translation. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

structure Jump (u v : Delta) (w : ℚ) : Prop where
  tiny : padicNorm 2 w < 1
  cons : u.a = w^2*v.a-w^3*(v.b-1)+w^4*v.c-w^5*v.d
  lin : u.a+u.b = -2*w*v.a+3*w^2*(v.b-1)-4*w^3*v.c+5*w^4*v.d
  quad : u.a+u.b+u.c = v.a-3*w*(v.b-1)+6*w^2*v.c-10*w^3*v.d
  cub : u.b+u.c+u.d = v.b-4*w*v.c+10*w^2*v.d
  quart : u.c+u.d = v.c-5*w*v.d
  top : u.d=v.d

theorem jump (p : padicNorm 2 w < 1)
    (e : ∀ t : ℚ,(u.val t+1)*(t^2+t+1)-1=v.val (t-w)*(t-w)^2) : Jump u v w := by
  have a (t : ℚ) :
      (u.a-(w^2*v.a-w^3*(v.b-1)+w^4*v.c-w^5*v.d))+
      (u.a+u.b-(-2*w*v.a+3*w^2*(v.b-1)-4*w^3*v.c+5*w^4*v.d))*t+
      (u.a+u.b+u.c-(v.a-3*w*(v.b-1)+6*w^2*v.c-10*w^3*v.d))*t^2+
      (u.b+u.c+u.d-(v.b-4*w*v.c+10*w^2*v.d))*t^3+
      (u.c+u.d-(v.c-5*w*v.d))*t^4+(u.d-v.d)*t^5=0 := by
    have m := e t
    unfold Delta.val at m
    linear_combination m
  obtain ⟨i,j,k,l,m,n⟩ := six a
  exact ⟨p,sub_eq_zero.mp i,sub_eq_zero.mp j,sub_eq_zero.mp k,sub_eq_zero.mp l,
    sub_eq_zero.mp m,sub_eq_zero.mp n⟩
end
end SigmaOffset

/- Closed and open balls at a common scale for the two-adic absolute value on rationals. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

def Box (M x : ℚ) := padicNorm 2 x ≤ M
def Low (M x : ℚ) := padicNorm 2 x < M

lemma Box.add (a : Box M x) (b : Box M y) : Box M (x+y) :=
  padicNorm.nonarchimedean.trans (max_le a b)

lemma Low.add (a : Low M x) (b : Low M y) : Low M (x+y) :=
  lt_of_le_of_lt padicNorm.nonarchimedean (max_lt a b)

lemma Low.sub (a : Low M x) (b : Low M y) : Low M (x-y) :=
  lt_of_le_of_lt padicNorm.sub (max_lt a b)

lemma Box.times (a : Box M x) (n : ℕ) : Box M (n*x) := by
  unfold Box
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat n)).trans a

lemma Low.times (a : Low M x) (n : ℕ) : Low M (n*x) := by
  unfold Low
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_nat n)) a

lemma Box.shrink (a : Box M x) (p : 0 < M) (t : padicNorm 2 w < 1) : Low M (w*x) := by
  unfold Low
  rw [padicNorm.mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left a (padicNorm.nonneg _))
    (mul_lt_of_lt_one_left p t)

lemma Box.keep (a : Box M x) (t : padicNorm 2 w < 1) : Box M (w*x) := by
  unfold Box
  rw [padicNorm.mul]
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) t.le).trans a

lemma Low.three (a : Low M (3*x)) : Low M x := by
  have h : padicNorm 2 (3:ℚ)=1 := by
    simpa using (padicNorm.int_eq_one_iff (p:=2) 3).mpr (by norm_num)
  unfold Low at a
  rwa [padicNorm.mul,h,one_mul] at a
end
end SigmaOffset

/- A single size for all four deviations of a polynomial from the negative identity. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

def Delta.mass (u : Delta) :=
  max (max (padicNorm 2 u.a) (padicNorm 2 u.b)) (max (padicNorm 2 u.c) (padicNorm 2 u.d))

structure Bounds (M : ℚ) (u : Delta) : Prop where
  a : Box M u.a
  b : Box M u.b
  c : Box M u.c
  d : Box M u.d

lemma bounds (p : u.mass ≤ M) : Bounds M u := by
  simp only [Delta.mass,max_le_iff] at p
  exact ⟨p.1.1,p.1.2,p.2.1,p.2.2⟩

lemma mass_lt (a : Low M u.a) (b : Low M u.b) (c : Low M u.c) (d : Low M u.d) :
    u.mass < M := max_lt (max_lt a b) (max_lt c d)

lemma mass_zero (p : u.mass ≤ 0) : ∀ t : ℚ,u.val t= -t := by
  have z {x : ℚ} (a : Box 0 x) : x=0 :=
    padicNorm.zero_of_padicNorm_eq_zero (le_antisymm a (padicNorm.nonneg _))
  obtain ⟨a,b,c,d⟩ := bounds p
  intro t
  simp [Delta.val,z a,z b,z c,z d]
end
end SigmaOffset

/- Two eliminations remove the inhomogeneous cubic term, including at the right endpoint. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma Jump.eliminate (e : Jump u v w) :
    3*u.a = w*(w*(w*(w*((u.c+u.d)+w*(2*u.d))))-
      (2*(u.a+u.b)+w*(u.a+u.b+u.c))) := by
  linear_combination 3*e.cons+2*w*e.lin+w^2*e.quad-w^4*e.quart-2*w^5*e.top

lemma Jump.low_a (e : Jump u v w) (p : 0 < M) (a : Bounds M u) : Low M u.a := by
  apply Low.three
  rw [e.eliminate,mul_sub]
  have t := e.tiny
  have d : Box M (2*u.d) := by simpa using a.d.times 2
  have b : Box M (2*(u.a+u.b)) := by simpa using (a.a.add a.b).times 2
  have l := (a.c.add a.d).add (d.keep t)
  exact (((l.keep t).keep t).keep t |>.shrink p t).sub
    ((b.add (((a.a.add a.b).add a.c).keep t)).shrink p t)

lemma Jump.eliminate_b (e : Jump u v w) :
    u.b = w*(w*(w*(2*v.c)))-(w*(v.a+w*(w*(w*(5*v.d))))+w*(u.a+u.b+u.c)+u.a) := by
  linear_combination e.lin+w*e.quad

lemma Jump.low_b (e : Jump u v w) (p : 0 < M) (a : Bounds M u) (b : Bounds M v) :
    Low M u.b := by
  rw [e.eliminate_b]
  have t := e.tiny
  have d : Box M (5*v.d) := by simpa using b.d.times 5
  have c : Box M (2*v.c) := by simpa using b.c.times 2
  exact (((c.keep t).keep t).shrink p t).sub
    ((((b.a.add (((d.keep t).keep t).keep t)).shrink p t).add
      (((a.a.add a.b).add a.c).shrink p t)).add (e.low_a p a))
end
end SigmaOffset

/- The high coefficients recur linearly modulo the open ball. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma Jump.high_b (e : Jump u v w) (p : 0 < M) (b : Bounds M v) :
    Low M ((u.b+u.c+u.d)-v.b) := by
  have t := e.tiny
  have d : Box M (10*v.d) := by simpa using b.d.times 10
  have c : Box M (4*v.c) := by simpa using b.c.times 4
  rw [e.cub,show v.b-4*w*v.c+10*w^2*v.d-v.b=w*(w*(10*v.d))-w*(4*v.c) by ring]
  exact ((d.keep t).shrink p t).sub (c.shrink p t)

lemma Jump.high_c (e : Jump u v w) (p : 0 < M) (b : Bounds M v) :
    Low M (v.c-(u.c+u.d)) := by
  have d : Box M (5*v.d) := by simpa using b.d.times 5
  rw [e.quart,show v.c-(v.c-5*w*v.d)=w*(5*v.d) by ring]
  exact d.shrink p e.tiny

lemma Jump.pair (e : Jump u v w) (p : 0 < M) (a : Bounds M u) (b : Bounds M v)
    (l : Low M v.b) : Low M (u.c+u.d) := by
  have r := ((e.high_b p b).add l).sub (e.low_b p a b)
  rwa [sub_add_cancel,add_assoc,add_sub_cancel_left] at r

lemma Jump.forward (e : Jump u v w) (p : 0 < M) (b : Bounds M v)
    (i : Low M u.b) (j : Low M (u.c+u.d)) : Low M v.b ∧ Low M v.c := by
  have r := (i.add j).sub (e.high_b p b)
  have s := (e.high_c p b).add j
  rw [←add_assoc,sub_sub_cancel] at r
  rw [sub_add_cancel] at s
  exact ⟨r,s⟩
end
end SigmaOffset

/- Any positive common bound for the first four inputs is a strict bound. No bound is imposed on the fifth polynomial. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}
variable {t : Delta} {w₀ w₁ w₂ w₃ : ℚ}

lemma strict (e : Jump u v w₀) (f : Jump v g w₁) (j : Jump g h w₂) (k : Jump h t w₃)
    (p : 0 < M) (a : Bounds M u) (b : Bounds M v) (c : Bounds M g) (d : Bounds M h) :
    u.mass < M ∧ v.mass < M ∧ g.mass < M ∧ h.mass < M := by
  have l := e.low_b p a b
  have m := f.low_b p b c
  have n := j.low_b p c d
  have x := e.pair p a b m
  have y := f.pair p b c n
  have s := (e.forward p b l x).2
  have u₁ : Low M v.d := by simpa only [add_sub_cancel_left] using y.sub s
  have u₀ : Low M u.d := e.top.symm ▸ u₁
  have c₀ : Low M u.c := by simpa using x.sub u₀
  have c₂ := (f.forward p c m y).2
  have u₂ : Low M g.d := f.top ▸ u₁
  have u₃ : Low M h.d := j.top ▸ u₂
  have z := j.forward p d n (c₂.add u₂)
  exact ⟨mass_lt (e.low_a p a) l c₀ u₀,mass_lt (f.low_a p b) m s u₁,
    mass_lt (j.low_a p c) n c₂ u₂,mass_lt (k.low_a p d) z.1 z.2 u₃⟩

theorem four (e : Jump u v w₀) (f : Jump v g w₁) (j : Jump g h w₂) (k : Jump h t w₃)
    (x : ℚ) : u.val x = -x := by
  let l := max (max u.mass v.mass) (max g.mass h.mass)
  have m : max (max u.mass v.mass) (max g.mass h.mass) ≤ l := le_rfl
  simp only [max_le_iff] at m
  apply mass_zero (le_trans m.1.1 _) x
  by_contra! p
  obtain ⟨a,b,c,d⟩ := strict e f j k p (bounds m.1.1) (bounds m.1.2)
    (bounds m.2.1) (bounds m.2.2)
  exact lt_irrefl l (max_lt (max_lt a b) (max_lt c d))
end
end SigmaOffset

/- Four identities with even integral translations force the first polynomial to be exactly the negative identity. -/

namespace SigmaOffset
noncomputable section
open Finset Polynomial SigmaAffineLift
open scoped Classical
variable {A B : ℚ[X]} {q r : ℤ} {w x y z M : ℚ}
variable {u v g h : Delta}

lemma at_odd (p : A.natDegree ≤ 3) (s : B.natDegree ≤ 3) (o : Odd q) (l : Odd r)
    (h : Matches A B q r 1) : Jump (delta A) (delta B) ((q:ℚ)-r) := by
  apply jump
  · have n : 2 ∣ q-r := by
      rw [Int.odd_iff] at o l
      omega
    obtain ⟨d,e⟩ := n
    rw [←Int.cast_sub,e,Int.cast_mul,padicNorm.mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _))
      (by simpa using (padicNorm.padicNorm_p_lt_one_of_prime (p:=2)))
  intro z
  rw [delta_eval p,delta_eval s,show z-((q:ℚ)-r)=1*(z-q)+r by ring]
  exact h _

theorem rigid (F : ℕ → ℚ[X]) (U : ℕ → ℤ) (d : ∀ i ≤ 4,(F i).natDegree ≤ 3)
    (o : ∀ i ≤ 4,Odd (U i)) (h : ∀ i < 4,Matches (F i) (F (i+1)) (U i) (U (i+1)) 1) :
    F 0 = -X := by
  have t (i : ℕ) (e : i < 4) := at_odd (d _ e.le) (d _ e) (o _ e.le) (o _ e) (h i e)
  apply Polynomial.funext
  intro x
  rw [eval_neg,eval_X,←delta_eval (d 0 (by decide))]
  exact four (t 0 (by decide)) (t 1 (by decide)) (t 2 (by decide)) (t 3 (by decide)) x
end
end SigmaOffset

/- Reduce each column by the monic product of its evaluation points, even when some points repeat. The Vandermonde determinant records all common prime factors. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
def weight (n : ℕ) := n*(n-1)/2

lemma reduce (hn : 0< n) (t : Fin n → ℤ) (F : ℤ[X]) :
    ∃ G : ℤ[X],G.natDegree< n ∧ ∀ i, G.eval (t i)=F.eval (t i) := by
  let H := ∏ i, (X-C (t i))
  have m : H.Monic := monic_prod_X_sub_C _ _
  have d : H.degree=n := by
    rw [degree_eq_natDegree m.ne_zero]
    unfold H
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  refine ⟨F %ₘ H,?_,fun i => ?_⟩
  · have b := degree_modByMonic_lt F m
    rw [d] at b
    by_cases z : F %ₘ H=0
    · simpa [z] using hn
    exact (natDegree_lt_iff_degree_lt z).mpr b
  have z : H.eval (t i)=0 := by
    unfold H
    rw [eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have e := congrArg (eval (t i)) (modByMonic_add_div F H)
  simpa [z] using e

lemma van (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) :
    (p:ℤ)^(weight n)∣(vandermonde t).det := by
  choose u e using h
  have k : vandermonde t=Matrix.of
      (fun i j : Fin n => (p:ℤ)^j.val * vandermonde u i j) := by
    ext i j
    simp [vandermonde_apply,e,mul_pow]
  rw [k,det_mul_row,Finset.prod_pow_eq_pow_sum]
  have z : (∑ i : Fin n,i.val)=weight n :=
    (Fin.sum_univ_eq_sum_range id n).trans (sum_range_id n)
  rw [z]
  exact dvd_mul_right _ _

lemma evaluation (hn : 0< n) (t : Fin n → ℤ) (h : ∀ i,(p:ℤ)∣t i) (F : Fin n → ℤ[X]) :
    (p:ℤ)^(weight n)∣(Matrix.of fun i j => (F j).eval (t i)).det := by
  choose G d e using fun j => reduce hn t (F j)
  let A := Matrix.of fun i j : Fin n => (G j).coeff i.val
  have k : (Matrix.of fun i j => (F j).eval (t i))=vandermonde t*A := by
    ext i j
    rw [of_apply,←e j i,eval_eq_sum_range' (d j),←Fin.sum_univ_eq_sum_range,mul_apply]
    apply sum_congr rfl
    intro l _
    simp [A,vandermonde_apply,mul_comm]
  rw [k,det_mul]
  exact dvd_mul_of_dvd_left (van t h) _
end
end SigmaArc

/- A single residue class on a polynomial graph gives a large prime power in every evaluation determinant, even if the graph is only known modulo that power. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma transfer {d : ℕ} {A B : Matrix ι ι ℤ}
    (e : ∀ i j,(d:ℤ)∣A i j-B i j) (w : (d:ℤ)∣B.det) : (d:ℤ)∣A.det := by
  let f := Int.castRingHom (ZMod d)
  have m : f.mapMatrix A=f.mapMatrix B := by
    ext i j
    change (A i j : ZMod d)=B i j
    have q := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (e i j)
    rwa [Int.cast_sub,sub_eq_zero] at q
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change f A.det=0
  rw [f.map_det,m,←f.map_det]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr w

theorem local_det (hn : 0< Fintype.card ι) (M : Matrix ι ι ℤ)
    (t : ι → ℤ) (r : ℤ) (F : ι → ℤ[X]) (h : ∀ i,(p:ℤ)∣t i-r)
    (e : ∀ i j,(p:ℤ)^(weight (Fintype.card ι))∣M i j-(F j).eval (t i)) :
    (p:ℤ)^(weight (Fintype.card ι))∣M.det := by
  let A : Matrix ι ι ℤ := Matrix.of fun i j => (F j).eval (t i)
  have w : (p:ℤ)^(weight (Fintype.card ι))∣A.det := by
    let f := (Fintype.equivFin ι).symm
    have z := evaluation hn (fun i => t (f i)-r) (fun i => h (f i))
      (fun j => (F (f j)).comp (X+C r))
    have y : (Matrix.of fun i j =>
        ((F (f j)).comp (X+C r)).eval (t (f i)-r))=A.submatrix f f := by
      ext i j
      simp [A,eval_comp]
    rw [y,det_submatrix_equiv_self] at z
    exact z
  rw [←Nat.cast_pow] at e w ⊢
  exact transfer e w
end
end SigmaArc

/- The real absolute value of a determinant is controlled by the product of individual column bounds, with the factorial accounting for permutations. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

lemma compare_products {α R : Type} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {s : Finset α} {f g : α → R}
    (u : ∀ i∈s,0≤ f i) (v : ∀ i∈s,f i≤ g i) :
    ∏ i∈s,f i≤ ∏ i∈s,g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h e =>
    rw [prod_insert h,prod_insert h]
    have a := u i (mem_insert_self ..)
    have b := v i (mem_insert_self ..)
    have k : ∀ j∈s,0≤ f j := fun _ t => u _ (mem_insert_of_mem t)
    exact mul_le_mul b (e k (fun _ t => v _ (mem_insert_of_mem t)))
      (Finset.prod_nonneg k) (a.trans b)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n p : ℕ}
lemma arch {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) :
    |M.det|≤((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by
  have z (s : Equiv.Perm ι) : |((s.sign:ℤˣ):ℤ)|=1 := by
    rcases Int.units_eq_one_or s.sign with e|e <;> simp [e]
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  have m : ∑ _s : Equiv.Perm ι, (B:ℤ)^(∑ j,w j) =
      ((Fintype.card ι).factorial:ℤ)*(B:ℤ)^(∑ j,w j) := by simp [Fintype.card_perm]
  rw [←m]
  apply sum_le_sum
  intro s _
  rw [abs_mul,Int.cast_id,z,one_mul,abs_prod,←Finset.prod_pow_eq_pow_sum]
  exact compare_products (fun _ _ => abs_nonneg _) (fun j _ => h (s j) j)

theorem force {B : ℕ} (M : Matrix ι ι ℤ) (w : ι → ℕ)
    (h : ∀ i j, |M i j|≤(B:ℤ)^w j) (hb : 1< B)
    (c : (Fintype.card ι).factorial< B) (s : B^22≤ p)
    (v : (∑ j,w j)<22*weight (Fintype.card ι))
    (e : (p:ℤ)^(weight (Fintype.card ι))∣M.det) : M.det=0 := by
  by_contra n
  have b : 1<(B:ℤ) := by omega
  have q : |M.det|<(p:ℤ)^(weight (Fintype.card ι)) := by
    calc
      _ ≤ _ := arch M w h
      _ < (B:ℤ)*(B:ℤ)^(∑ j,w j) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast c) (by positivity)
      _ = (B:ℤ)^((∑ j,w j)+1) := (pow_succ' _ _).symm
      _ ≤ (B:ℤ)^(22*weight (Fintype.card ι)) := pow_le_pow_right₀ b.le v
      _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast s) _
  have d := Int.le_of_dvd (abs_pos.mpr n) ((dvd_abs _ _).mpr e)
  exact q.not_ge d
end
end SigmaArc

/- A coordinate on a common residue class is tracked to arbitrary fixed precision by a polynomial in the local parameter. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Trace (p : ℕ) (t x : α → ℤ) : Prop :=
  ∀ n : ℕ, ∃ F : ℤ[X],∀ i,(F.eval (t i)) ≡ x i [ZMOD (p:ℤ)^n]

namespace Trace

lemma param (p : ℕ) (t : α → ℤ) : Trace p t t :=
  fun _ => ⟨X,by intro;rw [eval_X]⟩

lemma const (p : ℕ) (t : α → ℤ) (c : ℤ) : Trace p t (fun _ => c) :=
  fun _ => ⟨C c,by intro;rw [eval_C]⟩

lemma add (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i+y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F+G,fun i => by rw [eval_add];exact (h i).add (k i)⟩

lemma sub (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i-y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F-G,fun i => by rw [eval_sub];exact (h i).sub (k i)⟩

lemma mul (a : Trace p t x) (b : Trace p t y) : Trace p t (fun i => x i*y i) := by
  intro n
  obtain ⟨F,h⟩ := a n
  obtain ⟨G,k⟩ := b n
  exact ⟨F*G,fun i => by rw [eval_mul];exact (h i).mul (k i)⟩

lemma power (a : Trace p t x) (m : ℕ) : Trace p t (fun i => x i^m) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F^m,fun i => by rw [eval_pow];exact (h i).pow m⟩

lemma pull {β : Type} (a : Trace p t x) (f : β → α) :
    Trace p (t ∘ f) (x ∘ f) := by
  intro n
  obtain ⟨F,h⟩ := a n
  exact ⟨F,fun i => h (f i)⟩

end Trace
end
end SigmaArc

/- Rectangular monomial sets, with their exact weight and the divisibility of every square minor. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
abbrev Slots (n m : ℕ) := Fin n × Fin m

def cost (u v : ℕ) (j : Slots n m) : ℕ := u*j.1.val+v*j.2.val

lemma cost_sum (u v n m : ℕ) :
    (∑ j : Slots n m,cost u v j)=u*m*weight n+v*n*weight m := by
  have w (k : ℕ) : (∑ i : Fin k,i.val)=weight k :=
    (Fin.sum_univ_eq_sum_range id k).trans (sum_range_id k)
  rw [Fintype.sum_prod_type]
  simp only [cost,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,←Finset.mul_sum,w]
  ring

def sample (x y : α → ℤ) (f : Slots n m → α) : Matrix (Slots n m) (Slots n m) ℤ :=
  Matrix.of fun i j => x (f i)^j.1.val*y (f i)^j.2.val

lemma sample_dvd {r : ℤ} (a : Trace p t x) (b : Trace p t y)
    (c : ∀ i,(p:ℤ)∣t i-r) (h : 0< n*m) (f : Slots n m → α) :
    (p:ℤ)^(weight (Fintype.card (Slots n m)))∣(sample x y f).det := by
  let l := weight (Fintype.card (Slots n m))
  have g (j : Slots n m) := ((a.power j.1.val).mul (b.power j.2.val)) l
  choose F w using g
  refine local_det (by simpa [Slots] using h) _ (t ∘ f) r F (fun i => c (f i)) ?_
  exact fun i j => (w j (f i)).dvd

lemma sample_le {u v : ℕ} (a : ∀ i,|x i|≤(B:ℤ)^u)
    (b : ∀ i,|y i|≤(B:ℤ)^v) (f : Slots n m → α) (i j : Slots n m) :
    |sample x y f i j|≤(B:ℤ)^(cost u v j) := by
  unfold sample cost
  rw [of_apply,abs_mul,abs_pow,abs_pow,pow_add,pow_mul,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (a (f i)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (b (f i)) _) (by positivity) (by positivity)
end
end SigmaArc

/- Two column widths for the quintic box. The hypotheses permit parameters of cubic height and the inequalities have slack after the factorial cost. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {α : Type} {n m p B : ℕ} {t x y : α → ℤ}
def Vanish (n m : ℕ) (x y : α → ℤ) : Prop :=
  ∀ f : Slots n m → α,(sample x y f).det=0

structure Patch (B p : ℕ) (t : α → ℤ) : Prop where
  large : 1< B
  fact : Nat.factorial 120< B
  size : B^22≤ p
  same : ∃ r : ℤ,∀ i,(p:ℤ)∣t i-r

lemma Patch.test (s : Patch B p t) (a : Trace p t x) (b : Trace p t y)
    {u v : ℕ} (w : ∀ i,|x i|≤(B:ℤ)^u) (z : ∀ i,|y i|≤(B:ℤ)^v)
    (pos : 0< n*m) (lim : n*m≤120) (coeff : u*m*weight n+v*n*weight m<22*weight (n*m)) :
    Vanish n m x y := by
  intro f
  obtain ⟨_,k⟩ := s.same
  have d : Fintype.card (Slots n m)=n*m := by simp [Slots]
  refine force _ _ (sample_le w z f) s.large ?_ s.size ?_ (sample_dvd a b k pos f)
  · rw [d]
    exact (Nat.factorial_le lim).trans_lt s.fact
  rw [d,cost_sum]
  exact coeff
end
end SigmaArc

/- Choose at most one row per column to span the entire row space. Padding allows a square determinant even at smaller rank. -/

namespace SigmaArc
noncomputable section
open Finset Polynomial Matrix
open scoped Classical BigOperators

variable {ι α E : Type} [Fintype ι] [DecidableEq ι] [Field E]
omit [DecidableEq ι] in
lemma rows [Fintype α] [Nonempty α] (M : α → ι → E) :
    ∃ f : ι → α, ∀ a : α, ∃ c : ι → E, ∀ j, ∑ i,c i*M (f i) j=M a j := by
  obtain ⟨κ,g,inj,h,lin⟩ := exists_linearIndependent' E M
  let _ := Fintype.ofInjective g inj
  have b : Fintype.card κ≤ Fintype.card ι := by
    simpa [Module.finrank_pi] using lin.fintype_card_le_finrank
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le b
  let f := Function.extend u g (fun _ => Classical.arbitrary α)
  refine ⟨f,fun a => ?_⟩
  have e : M a∈Submodule.span E (Set.range (M ∘ f)) := by
    have sub : Set.range (M ∘ g)⊆Set.range (M ∘ f) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,by simp [f,u.injective.extend_apply]⟩
    apply Submodule.span_mono sub
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨c,k⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp e
  exact ⟨c,fun j => by simpa [Finset.sum_apply] using congrFun k j⟩
variable {m : ℕ}
lemma disjoint_degrees {k : Type} [Field k] (P : k[X]) (F : Fin m → k[X])
    (ne : F≠0) (b : m≤ P.natDegree) :
    (∑ j,(F j).comp P*X^j.val)≠0 := by
  let f (j : Fin m) := (F j).comp P*X^j.val
  have mod (j : Fin m) (n : f j≠0) : (f j).natDegree%P.natDegree=j.val := by
    have a : (F j).comp P≠0 := left_ne_zero_of_mul n
    rw [show f j=(F j).comp P*X^j.val from rfl,natDegree_mul a
      (pow_ne_zero _ X_ne_zero),natDegree_comp,natDegree_X_pow,
      mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt (j.isLt.trans_le b)]
  have h : {i | i ∈ (univ : Finset (Fin m)) ∧ f i≠0}.Pairwise
      (Function.onFun Ne (degree ∘ f)) := by
    intro i hi j hj n e
    have eq : (f i).degree=(f j).degree := e
    have a : (f i).natDegree=(f j).natDegree := by
      rw [degree_eq_natDegree hi.2,degree_eq_natDegree hj.2] at eq
      exact_mod_cast eq
    exact n (Fin.ext (by rw [←mod i hi.2,←mod j hj.2,a]))
  intro z
  have d := degree_sum_eq_of_disjoint f univ h
  rw [show ∑ i,f i=0 from z,degree_zero] at d
  have v := (Finset.sup_eq_bot_iff _ _).mp d.symm
  apply ne
  funext i
  have q := degree_eq_bot.mp (v i (mem_univ i))
  have g := (mul_eq_zero.mp (show (F i).comp P*X^i.val=0 from q)).resolve_right
    (pow_ne_zero _ X_ne_zero)
  rcases comp_eq_zero_iff.mp g with e|⟨_,e⟩
  · exact e
  have y : P.natDegree=0 := natDegree_eq_zero.mpr ⟨_,e.symm⟩
  exact ((i.isLt.trans_le b).not_ge (by omega)).elim
end
end SigmaArc

namespace SigmaLinear
noncomputable section
open Finset
open scoped Classical
open MvPolynomial

variable {d t p h m n l k r a b : ℕ} {I : Type}

def Batch (s : Finset ℕ) (b k : ℕ) :=
  s.card=k ∧ ∀ p∈s, p.Prime ∧ b< p ∧ p≤2^k*b

lemma batch (k : ℕ) (hp : 0< b) : ∃ s : Finset ℕ, Batch s b k := by
  induction k with
  | zero => exact ⟨∅,card_empty,by simp⟩
  | succ k ih =>
    obtain ⟨s,c,g⟩ := ih
    obtain ⟨p,u,e,y⟩ := Nat.exists_prime_lt_and_le_two_mul (2^k*b) (by positivity)
    have ne : p∉s := fun h => (not_le.mpr e) (g p h).2.2
    have q : 2^(k+1)*b=2*(2^k*b) := by rw [pow_succ];ring
    refine ⟨insert p s,(card_insert_of_notMem ne).trans (congrArg Nat.succ c),?_⟩
    intro a l
    rw [q]
    rcases mem_insert.mp l with rfl|h
    · exact ⟨u,(Nat.le_mul_of_pos_left _ (by positivity : 0<2^k)).trans_lt e,y⟩
    obtain ⟨z,v,f⟩ := g a h
    exact ⟨z,v,f.trans (Nat.le_mul_of_pos_left _ (by decide))⟩

lemma prime_divisors (s : Finset ℕ)
    (h : ∀ p∈s,p.Prime) (v : ∀ p∈s,p∣n) : (∏ p∈s,p)∣n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s ne ih =>
    rw [prod_insert ne]
    have g : ∀ q∈s,q.Prime := fun q y => h q (mem_insert_of_mem y)
    have co : p.Coprime (∏ q∈s,q) := Nat.Coprime.prod_right fun q y =>
      (Nat.coprime_primes (h p (mem_insert_self ..)) (g q y)).mpr
        (fun e => ne (e ▸ y))
    exact co.mul_dvd_of_dvd_of_dvd (v p (mem_insert_self ..))
      (ih g fun q y => v q (mem_insert_of_mem y))

lemma avoid {s : Finset ℕ} (t : Batch s b (k+1)) (g : 1< b) (u : 0< n) (l : n≤ b^k) :
    ∃ p∈s,¬p∣n := by
  by_contra! bad
  have h := Nat.le_of_dvd u (prime_divisors s (fun p a => (t.2 p a).1) bad)
  have z := SigmaArc.compare_products (s:=s) (f:=fun _ => b) (g:=fun p => p)
    (fun _ _ => Nat.zero_le _) (fun p a => (t.2 p a).2.1.le)
  rw [prod_const,t.1] at z
  exact not_lt_of_ge (z.trans (h.trans l)) (Nat.pow_lt_pow_right g (Nat.lt_succ_self _))
end
end SigmaLinear

/- One rational relation holds on every row of a singular family. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial SigmaArc
open scoped Classical
variable {α : Type} {n m p B K d : ℕ} {x y : α → ℤ} {P : ℚ[X]} {c : ℤ}

lemma vanish_kernel [Fintype α] [Nonempty α] (h : Vanish n m x y) :
    ∃ v : Slots n m → ℚ, v ≠ 0 ∧
    ∀ a : α, ∑ j, (x a:ℚ)^j.1.val * (y a:ℚ)^j.2.val * v j = 0 := by
  let M (a : α) (j : Slots n m) := (x a:ℚ)^j.1.val * (y a:ℚ)^j.2.val
  obtain ⟨f,g⟩ := SigmaArc.rows M
  let A := (Int.castRingHom ℚ).mapMatrix (sample x y f)
  have hz : A.det = 0 := by rw [show A = _ from rfl,←RingHom.map_det,h,map_zero]
  obtain ⟨v,hv,kv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have z (i : Slots n m) : ∑ j, M (f i) j * v j = 0 := by
    have e := congrFun kv i
    simpa [A,Matrix.mulVec,dotProduct,sample,M] using e
  refine ⟨v,hv,fun a => ?_⟩
  obtain ⟨c,e⟩ := g a
  change ∑ j, M a j * v j = 0
  simp_rw [←e,Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←Finset.mul_sum,z,mul_zero]
  exact sum_const_zero

def layer (v : Slots n m → ℚ) (j : Fin m) : ℚ[X] :=
  ∑ i : Fin n, C (v (i,j))*X^i.val

lemma layer_ne (v : Slots n m → ℚ) (h : v ≠ 0) : layer v ≠ 0 := by
  intro e
  apply h
  funext j
  obtain ⟨i,k⟩ := j
  have f : (layer v k).coeff i.val = v (i,k) := by
    rw [layer,finsetSum_coeff]
    simp only [coeff_C_mul_X_pow,Fin.val_inj]
    simp
  rw [←f,e]
  simp

def curve (P : ℚ[X]) (v : Slots n m → ℚ) : ℚ[X] :=
  ∑ j, (layer v j).comp P * X^j.val

lemma curve_eval (P : ℚ[X]) (v : Slots n m → ℚ) (t : ℚ) :
    (curve P v).eval t = ∑ j, (P.eval t)^j.1.val * t^j.2.val * v j := by
  rw [curve,eval_finsetSum,Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro j _
  rw [eval_mul,eval_comp,eval_pow,eval_X,layer,eval_finsetSum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X]
  ring
end
end SigmaShortPin

/- Independence of twelve by four monomials on a graph of degree at least four. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial SigmaArc
open scoped Classical
variable {α : Type} {n m p B K d : ℕ} {x y : α → ℤ} {P : ℚ[X]} {c : ℤ}

lemma curve_le (v : Slots n m → ℚ) (h : P.natDegree ≤ d) :
    (curve P v).natDegree ≤ n*d+m := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  have k : (layer v j).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by rw [natDegree_C,natDegree_X_pow,zero_add]; exact i.isLt.le)
  apply natDegree_mul_le.trans
  rw [natDegree_comp,natDegree_X_pow]
  exact Nat.add_le_add (Nat.mul_le_mul k h) j.isLt.le

lemma vanish_bound [Fintype α] (g : Function.Injective y)
    (e : ∀ i, P.eval (y i:ℚ) = (x i:ℚ))
    (h : Vanish n m x y) (l : m ≤ P.natDegree) (u : P.natDegree ≤ d) :
    Fintype.card α ≤ n*d+m := by
  cases isEmpty_or_nonempty α with
  | inl t => simp
  | inr t =>
    obtain ⟨v,ne,hv⟩ := vanish_kernel h
    have z : curve P v ≠ 0 := disjoint_degrees P _ (layer_ne v ne) l
    have a : (univ : Finset α).card ≤ (curve P v).roots.toFinset.card := by
      apply card_le_card_of_injOn (fun i => (y i:ℚ))
      · intro i _
        apply Multiset.mem_toFinset.mpr
        apply (mem_roots z).mpr
        rw [IsRoot.def,curve_eval,e]
        exact hv i
      · intro i _ j _ eq
        exact g (Int.cast_injective (α:=ℚ) eq)
    rw [card_univ] at a
    exact a.trans ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (curve_le v u)))

lemma one_residue [Fintype α] (g : Function.Injective y) (e : ∀ i, P.eval (y i:ℚ) = (x i:ℚ))
    (l : 4 ≤ P.natDegree) (u : P.natDegree ≤ 11)
    (w : ∀ i,|x i| ≤ (B:ℤ)^579) (z : ∀ i,|y i| ≤ (B:ℤ)^386)
    (hb : 2 ≤ B) (hf : Nat.factorial 120 < B) (hp : B^176 ≤ p)
    (same : ∃ r : ℤ,∀ i,(p:ℤ)∣y i-r) (t : Trace p y x) : Fintype.card α ≤ 136 := by
  have h1 : 1 < B^8 := lt_of_lt_of_le hb (le_self_pow₀ (by omega) (by decide))
  have h2 : Nat.factorial 120 < B^8 := hf.trans_le (le_self_pow₀ (by omega) (by decide))
  have pa : Patch (B^8) p y := ⟨h1,h2,by rw [←pow_mul]; exact hp,same⟩
  apply vanish_bound (n:=12) g e _ l u
  refine pa.test t (Trace.param _ _) (u:=73) (v:=49) ?_ ?_ (by decide) (by decide) (by decide)
  · intro i
    rw [Nat.cast_pow,←pow_mul]
    exact (w i).trans (pow_le_pow_right₀ (by omega) (by decide))
  · intro i
    rw [Nat.cast_pow,←pow_mul]
    exact (z i).trans (pow_le_pow_right₀ (by omega) (by decide))
end
end SigmaShortPin

/- Choose one prime that does not divide the common denominator. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial SigmaArc
open scoped Classical
variable {α : Type} {n m p B K d : ℕ} {x y : α → ℤ} {P : ℚ[X]} {c : ℤ}

lemma good_prime (h : c ≠ 0) (k : |c| ≤ (B:ℤ)^K) (b : 2 ≤ B)
    (w : 2^(K+1) ≤ B) :
    ∃ p : ℕ, B^176 ≤ p ∧ p ≤ B^177 ∧ IsCoprime c (p:ℤ) := by
  have e : 1 < B^176 := lt_of_lt_of_le b (le_self_pow₀ (by omega) (by decide))
  have a : c.natAbs ≤ (B^176)^K := by
    rw [←Int.natCast_natAbs] at k
    exact (show c.natAbs ≤ B^K by exact_mod_cast k).trans
      (Nat.pow_le_pow_left (le_self_pow₀ (by omega) (by decide)) _)
  obtain ⟨S,g⟩ := SigmaLinear.batch (K+1) (by omega : 0 < B^176)
  obtain ⟨p,r,i⟩ := SigmaLinear.avoid g e (Int.natAbs_pos.mpr h) a
  obtain ⟨j,l,u⟩ := g.2 p r
  refine ⟨p,l.le,?_,?_⟩
  · rw [show B^177 = B*B^176 by ring]
    exact u.trans (Nat.mul_le_mul_right _ w)
  · rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast]
    exact (j.coprime_iff_not_dvd.mpr i).symm

lemma fraction_trace (h : IsCoprime c (p:ℤ)) {A : ℤ[X]}
    (e : ∀ i, A.eval (y i) = c*x i) : Trace p y x := by
  intro n
  obtain ⟨a,b,g⟩ := h.pow_right (n:=n)
  refine ⟨C a*A,fun i => ?_⟩
  rw [eval_mul,eval_C,e,Int.modEq_iff_dvd]
  refine ⟨b*x i,?_⟩
  linear_combination -(x i)*g

lemma graph_bound (s : Finset α) (inj : Set.InjOn y ↑s)
    (e : ∀ i ∈ s, P.eval (y i:ℚ) = (x i:ℚ))
    (l : 4 ≤ P.natDegree) (u : P.natDegree ≤ 11)
    (w : ∀ i ∈ s,|x i| ≤ (B:ℤ)^579) (z : ∀ i ∈ s,|y i| ≤ (B:ℤ)^386)
    (hb : 2 ≤ B) (hf : Nat.factorial 120 < B) (hk : 2^(K+1) ≤ B)
    (hc : c ≠ 0) (cc : |c| ≤ (B:ℤ)^K)
    (a : ∃ A : ℤ[X], ∀ i ∈ s, A.eval (y i) = c*x i) :
    s.card ≤ 136*B^177 := by
  obtain ⟨p,r,j,co⟩ := good_prime hc cc hb hk
  obtain ⟨A,ha⟩ := a
  have po : 0 < (p:ℤ) := by
    have hb' : 0 < B := by omega
    have : 0 < B^176 := by positivity
    omega
  let f := fun i => (y i % (p:ℤ)).toNat
  have m : ∀ i ∈ s, f i ∈ range p := by
    intro i _
    rw [mem_range]
    exact (Int.toNat_lt (Int.emod_nonneg _ po.ne')).mpr (Int.emod_lt_of_pos _ po)
  refine le_trans (card_le_mul_card_image_of_maps_to m 136 ?_) ?_
  · intro b _
    let T := s.filter (fun i => f i = b)
    have mem (i : T) : i.val ∈ s := (mem_filter.mp i.property).1
    have same (i : T) : (p:ℤ) ∣ y i.val - (b:ℤ) := by
      have v : f i.val = b := (mem_filter.mp i.property).2
      rw [←v,show f i.val = _ from rfl,Int.toNat_of_nonneg (Int.emod_nonneg _ po.ne')]
      exact ⟨y i.val/p,by linarith only [Int.emod_add_mul_ediv (y i.val) (p:ℤ)]⟩
    have g : Function.Injective (fun i : T => y i.val) :=
      fun i j g => Subtype.ext (inj (mem i) (mem j) g)
    have q := one_residue (x:=fun i : T => x i.val) g (fun i => e _ (mem i)) l u
      (fun i => w _ (mem i)) (fun i => z _ (mem i)) hb hf r ⟨b,same⟩
      (fraction_trace co (A:=A) (fun i => ha _ (mem i)))
    rwa [Fintype.card_coe] at q
  · rw [card_range]
    exact Nat.mul_le_mul_left _ j
end
end SigmaShortPin

/- Propagate one relation to a rational formula for every row. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

def den (x : ℕ → ℤ) (P : ℤ[X]) : ℕ → ℤ[X]
  | 0 => D (x 0)*P
  | i+1 => D (x (i+1))*den x P i

def num (x : ℕ → ℤ) (P Q : ℤ[X]) : ℕ → ℤ[X]
  | 0 => Q
  | i+1 => R (x i)*num x P Q i + S (x i)*den x P i

lemma den_ne (hp : P ≠ 0) (x : ℕ → ℤ) (n : ℕ) : den x P n ≠ 0 := by
  induction n with
  | zero => exact mul_ne_zero (D_ne _) hp
  | succ n ih => exact mul_ne_zero (D_ne _) ih

lemma den_degree (hp : P ≠ 0) (x : ℕ → ℤ) (n : ℕ) :
    (den x P n).natDegree = 2+2*n+P.natDegree := by
  induction n with
  | zero => rw [den,natDegree_mul (D_ne _) hp,degreeD]
  | succ n ih =>
    rw [den,natDegree_mul (D_ne _) (den_ne hp _ _),degreeD,ih]
    omega

lemma formulas (h : Steps x a t 6) (e : P.eval t * (a 0*(x 0+t)^2) = Q.eval t)
    (hn : n ≤ 6) :
    (den x P n).eval t * a n = (num x P Q n).eval t := by
  induction n with
  | zero =>
    rw [den,num,eval_mul,D,eval_pow,L_eval,←e]
    ring
  | succ n ih =>
    specialize ih (by omega)
    rw [den,num,eval_mul,eval_add,eval_mul,eval_mul,←ih]
    simp only [R,S,D,eval_add,eval_pow,L_eval,eval_one]
    linear_combination (den x P n).eval t * h n hn

lemma den_eval_ne (h : P.eval t ≠ 0) (e : ∀ i ≤ n, x i+t ≠ 0) :
    (den x P n).eval t ≠ 0 := by
  induction n with
  | zero =>
    rw [den,eval_mul,D,eval_pow,L_eval]
    exact mul_ne_zero (pow_ne_zero _ (e 0 le_rfl)) h
  | succ n ih =>
    rw [den,eval_mul,D,eval_pow,L_eval]
    exact mul_ne_zero (pow_ne_zero _ (e _ le_rfl)) (ih (fun i h => e i (by omega)))
end
end SigmaShortPin

/- Bound all numerator and denominator coefficients with one exponent. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}

lemma grow (hb : 300 ≤ b) (hu : 1 ≤ u ∧ u ≤ b^386)
    (f : Weight 1 2 (5*u^2) P) (h : Weight 1 d (b^k) Q) (hd : d ≤ 25) :
    Weight 1 (2+d) (150*b^(k+772)) (P*Q) := by
  have a : 0 ≤ b := by omega
  have v : u^2 ≤ b^772 := by
    rw [show 772=386*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (by omega) hu.2 _
  apply (f.mul h zero_le_one).weaken le_rfl
  calc
    _ ≤ 30*(5*b^772*b^k) := by
      apply mul_le_mul _ _ (by positivity) (by decide)
      · omega
      · gcongr
    _ = _ := by rw [pow_add]; ring

lemma room (hb : 300 ≤ b) :
    150*b^(k+772)+150*b^(k+772) ≤ b^(k+800) := by
  have p : 1 ≤ b := by omega
  have e := hb.trans (le_self_pow₀ p (by decide : (28:ℕ) ≠ 0))
  rw [show k+800 = 28+(k+772) by omega,pow_add b 28 (k+772)]
  linarith only [mul_le_mul_of_nonneg_right e (pow_nonneg (by omega : 0 ≤ b) (k+772))]

lemma less_room (hb : 300 ≤ b) : 150*b^(k+772) ≤ b^(k+800) := by
  have v : 0 ≤ b := by omega
  exact (le_add_of_nonneg_right (by positivity)).trans (room hb)

lemma fraction_weights (hb : 300 ≤ b) (hP : Weight 1 13 (b^5741) P)
    (hQ : Weight 1 13 (b^5741) Q) (h : ∀ i ≤ 6, 1 ≤ x i ∧ x i ≤ b^386)
    (hn : n ≤ 6) :
    Weight 1 (15+2*n) (b^(6541+800*n)) (den x P n) ∧
    Weight 1 (15+2*n) (b^(6541+800*n)) (num x P Q n) := by
  induction n with
  | zero =>
    have w := h 0 (by decide)
    have r := grow hb w (factors le_rfl w.1).1 hP (by decide)
    exact ⟨r.weaken le_rfl (less_room hb),
      hQ.weaken (by decide) (pow_le_pow_right₀ (by omega) (by decide))⟩
  | succ n ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    have v := h (n+1) hn
    have w := h n (by omega)
    have a := grow hb v (factors le_rfl v.1).1 p (by omega)
    have f := grow hb w (factors le_rfl w.1).2.2 q (by omega)
    have g := grow hb w (factors le_rfl w.1).2.1 p (by omega)
    rw [den,num,show 6541+800*(n+1) = 6541+800*n+800 by omega]
    exact ⟨a.weaken (by omega) (less_room hb),
      (f.add g zero_le_one).weaken (by omega) (room hb)⟩

lemma Weight.height (hb : 1 ≤ b) (h : Weight 1 d (b^k) P) (g : k ≤ H) : Height b H P := by
  intro i
  simpa using (h.bound i).trans (pow_le_pow_right₀ hb g)
end
end SigmaShortPin

/- Represent the polynomial branch over the rationals with a controlled common denominator. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}

def liftPoly : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)

lemma liftPoly_deg : (liftPoly P).natDegree = P.natDegree :=
  natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) Int.cast_injective _

lemma liftPoly_inj : Function.Injective liftPoly :=
  Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

lemma liftPoly_ne (h : P ≠ 0) : liftPoly P ≠ 0 :=
  (map_ne_zero_iff liftPoly liftPoly_inj).mpr h

lemma liftPoly_C (t : ℤ) : liftPoly (C t) = C (t:ℚ) :=
  Polynomial.map_C (Int.castRingHom ℚ)

lemma liftPoly_X : liftPoly X = X := Polynomial.map_X (Int.castRingHom ℚ)

lemma liftPoly_eval (t : ℤ) (P : ℤ[X]) :
    (liftPoly P).eval (t:ℚ) = ((P.eval t:ℤ):ℚ) :=
  eval_map_apply (Int.castRingHom ℚ) t

def IntegralForm (b : ℤ) (K : ℕ) (f : ℚ[X]) : Prop :=
  ∃ c : ℤ, c ≠ 0 ∧ |c| ≤ b^K ∧ ∃ A : ℤ[X], ∀ t : ℤ, ((A.eval t:ℤ):ℚ) = c*f.eval (t:ℚ)

lemma PolyCase.lift (h : PolyCase b K P Q) :
    ∃ f : ℚ[X], liftPoly Q * f = liftPoly P ∧ IntegralForm b K f := by
  obtain ⟨c,T,hc,cc,e⟩ := h
  have n : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have m := congrArg liftPoly e
  rw [map_mul,liftPoly_C,map_mul] at m
  refine ⟨C (c:ℚ)⁻¹*liftPoly T,?_,c,hc,cc,T,?_⟩
  · rw [mul_left_comm,←m,←mul_assoc,←map_mul,inv_mul_cancel₀ n,map_one,one_mul]
  intro t
  rw [eval_mul,eval_C,liftPoly_eval,←mul_assoc,mul_inv_cancel₀ n,one_mul]

def shift (f : ℚ[X]) (z : ℤ) := f.comp (X - C (z:ℚ))

lemma shift_eval (f : ℚ[X]) (z : ℤ) (u : ℚ) : (shift f z).eval u = f.eval (u-z) := by
  simp [shift]

lemma shift_degree (f : ℚ[X]) (z : ℤ) : (shift f z).natDegree = f.natDegree := by
  rw [shift,natDegree_comp,natDegree_X_sub_C,mul_one]

lemma IntegralForm.shifted (h : IntegralForm b K f) (z : ℤ) : IntegralForm b K (shift f z) := by
  obtain ⟨c,hc,cc,A,e⟩ := h
  refine ⟨c,hc,cc,A.comp (X-C z),fun t => ?_⟩
  rw [eval_comp,eval_sub,eval_X,eval_C,e,Int.cast_sub,shift_eval]
end
end SigmaShortPin

/- Consecutive rational quotients that reduce to polynomials satisfy polynomial identities. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}

def Path (x : ℕ → ℤ) (J : ℕ → ℚ[X]) : Prop :=
  ∀ i < 6, liftPoly (D (x (i+1)))*J (i+1) =
    liftPoly (R (x i))*J i + liftPoly (S (x i))

def Fits (x : ℕ → ℤ) (P Q : ℤ[X]) (J : ℕ → ℚ[X]) : Prop :=
  ∀ i ≤ 6, liftPoly (den x P i)*J i = liftPoly (num x P Q i)

lemma Fits.path (hp : P ≠ 0) (h : Fits x P Q J) : Path x J := by
  intro i k
  have e := h (i+1) k
  rw [den,num,map_mul,map_add,map_mul,map_mul,←h i k.le] at e
  apply mul_left_cancel₀ (liftPoly_ne (den_ne hp x i))
  linear_combination e

lemma Fits.first_degree (hp : P ≠ 0) (h : Fits x P Q J)
    (q : Q.natDegree ≤ 13) : (J 0).natDegree ≤ 11 := by
  by_cases g : J 0 = 0
  · simp [g]
  have e := congrArg natDegree (h 0 (by decide))
  rw [natDegree_mul (liftPoly_ne (den_ne hp _ _)) g,liftPoly_deg,den_degree hp,
    liftPoly_deg,num] at e
  omega

lemma Fits.first_value (h : Fits x P Q J) (ht : P.eval t ≠ 0)
    (e : P.eval t * (a 0*(x 0+t)^2) = Q.eval t) (hz : x 0+t ≠ 0) :
    (J 0).eval (t:ℚ) = (a 0:ℚ) := by
  have eq := congrArg (eval (t:ℚ)) (h 0 (by decide))
  rw [eval_mul,liftPoly_eval,liftPoly_eval,den,num,eval_mul,D,eval_pow,L_eval,←e] at eq
  apply mul_left_cancel₀ (show (((x 0+t)^2*P.eval t:ℤ):ℚ) ≠ 0 by
    exact_mod_cast mul_ne_zero (pow_ne_zero 2 hz) ht)
  rw [eq]
  push_cast
  ring

lemma poly_path (h : ∀ i ≤ 6, PolyCase b K (num x P Q i) (den x P i)) :
    ∃ J, Fits x P Q J ∧ IntegralForm b K (J 0) := by
  choose! J hJ using fun i (hi : i ≤ 6) => (h i hi).lift
  exact ⟨J,fun i e => (hJ i e).1,(hJ 0 (by decide)).2⟩
end
end SigmaShortPin

/- Translate the polynomial identities between any anchor and absolute first coordinate. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}

lemma path_iff : Path x J ↔ ∀ i < 6, ∀ z : ℚ,
    (z+x (i+1))^2*(J (i+1)).eval z =
      ((z+x i)^2+(z+x i)+1)*(J i).eval z + ((z+x i)^2+(z+x i)) := by
  have e (u : ℤ) : liftPoly (L u) = C (u:ℚ) + X := by
    simp only [L,lin,map_add,liftPoly_C,liftPoly_X,map_one,one_mul]
  constructor
  · intro h i hi z
    have r := congrArg (eval z) (h i hi)
    simpa only [R,S,D,map_pow,map_add,map_one,e,eval_mul,eval_add,eval_pow,eval_one,
      eval_X,eval_C,add_comm (x i:ℚ) z,add_comm (x (i+1):ℚ) z] using r
  intro h i hi
  apply Polynomial.funext
  intro z
  simpa only [R,S,D,map_pow,map_add,map_one,e,eval_mul,eval_add,eval_pow,eval_one,
    eval_X,eval_C,add_comm (x i:ℚ) z,add_comm (x (i+1):ℚ) z] using h i hi z

lemma Path.rebase (h : Path x J) (e : ∀ i ≤ 6, x i = x 0 + o i) :
    Path o (fun i => shift (J i) (x 0)) := by
  apply path_iff.mpr
  intro i k z
  have f (j : ℕ) (u : j ≤ 6) : z-x 0+x j = z+o j := by
    rw [e j u,Int.cast_add]
    ring
  have r := path_iff.mp h i k (z-x 0)
  rw [f _ k,f _ k.le] at r
  simpa only [shift_eval] using r

lemma Path.matches (h : Path x J) (k : i < 6) :
    SigmaAffineLift.Matches (shift (J i) (x i)) (shift (J (i+1)) (x (i+1)))
      (x i) (x (i+1)) 1 := by
  intro z
  have e := path_iff.mp h i k (z-x i)
  rw [sub_add_cancel] at e
  rw [one_mul,shift_eval,shift_eval,add_sub_cancel_right]
  linear_combination -e
end
end SigmaShortPin

/- At odd anchors a low-degree path has negative first cofactor. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}

lemma Path.low (h : Path x J) (v : ∀ i ≤ 6, 1 ≤ x i) (d : (J 0).natDegree ≤ 3)
    (k : n ≤ 6) : (J n).natDegree ≤ 3 := by
  induction n with
  | zero => exact d
  | succ n ih =>
    specialize ih (by omega)
    by_cases e : J (n+1) = 0
    · simp [e]
    have a := factors le_rfl (v n (by omega))
    have r : (liftPoly (R (x n))).natDegree ≤ 2 := by rw [liftPoly_deg]; exact a.2.2.deg
    have s : (liftPoly (S (x n))).natDegree ≤ 2 := by rw [liftPoly_deg]; exact a.2.1.deg
    have j : (liftPoly (D (x (n+1)))*J (n+1)).natDegree ≤ 5 := by
      rw [h n k]
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (Nat.add_le_add r ih)) (by omega))
    rw [natDegree_mul (liftPoly_ne (D_ne _)) e,liftPoly_deg,degreeD] at j
    omega

lemma Path.negative (h : Path x J) (v : ∀ i ≤ 6, 1 ≤ x i) (o : ∀ i ≤ 6, Odd (x i))
    (d : (J 0).natDegree ≤ 3) : shift (J 0) (x 0) = -X := by
  apply SigmaOffset.rigid (fun i => shift (J i) (x i)) x
  · intro i k
    rw [shift_degree]
    exact h.low v d (by omega)
  · exact fun i k => o i (by omega)
  · exact fun i k => h.matches (by omega)
end
end SigmaShortPin

/- The last transition makes the global first polynomial unique. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}
variable {I : ℕ → ℚ[X]}

lemma coprimePrefix (x o : ℕ → ℤ) (n m : ℕ) :
    IsCoprime (liftPoly (E x n)) (liftPoly (A o m)) := by
  induction n with
  | zero => rw [E,map_one]; exact isCoprime_one_left
  | succ n ih =>
    rw [E,map_mul,D,map_pow]
    apply IsCoprime.mul_left _ ih
    apply IsCoprime.pow_left
    have z : liftPoly (L (x n)) = X-C (-(x n:ℚ)) := by
      simp [L,lin,map_add,liftPoly_X,add_comm]
    rw [z,(prime_X_sub_C _).irreducible.coprime_iff_not_dvd]
    rintro ⟨W,hW⟩
    have e := congrArg (eval ((↑(-x n:ℤ)):ℚ)) hW
    rw [liftPoly_eval,eval_mul,eval_sub,eval_X,eval_C,Int.cast_neg,sub_self,zero_mul] at e
    exact (A_pos o m (-x n)).ne' (by exact_mod_cast e)

lemma product_degree (x : ℕ → ℤ) (n : ℕ) :
    E x n ≠ 0 ∧ (E x n).natDegree = 2*n := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [E,natDegree_mul (D_ne _) ih.1,degreeD,ih.2]
    exact ⟨mul_ne_zero (D_ne _) ih.1,by omega⟩

lemma Path.difference (h : Path o J) (g : Path o I) (k : n ≤ 6) :
    liftPoly (A o n)*(J 0-I 0) =
      liftPoly (E (fun i => o (i+1)) n)*(J n-I n) := by
  induction n with
  | zero => rw [A,E]
  | succ n ih =>
    specialize ih (by omega)
    rw [A,E,map_mul,map_mul,mul_assoc,ih]
    linear_combination liftPoly (E (fun i => o (i+1)) n) * (g n k - h n k)

theorem Path.unique (h : Path o J) (g : Path o I)
    (p : (J 0).natDegree ≤ 11) (q : (I 0).natDegree ≤ 11) :
    J 0 = I 0 := by
  by_contra m
  have a := h.difference g (n:=6) le_rfl
  have b := (coprimePrefix (fun i => o (i+1)) o 6 6).dvd_of_dvd_mul_left
    (show liftPoly (E (fun i => o (i+1)) 6) ∣ liftPoly (A o 6)*(J 0-I 0) from ⟨_,a⟩)
  have e := natDegree_le_of_dvd b (sub_ne_zero.mpr m)
  rw [liftPoly_deg,(product_degree _ _).2] at e
  have f := (natDegree_sub_le _ _).trans (max_le p q)
  omega
end
end SigmaShortPin

/- Every regular point lies on the same graph in the absolute first coordinate. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}
variable {I : ℕ → ℚ[X]}

def Common (B K : ℕ) (o : ℕ → ℤ) (z y : ℤ) :=
  ∃ J : ℕ → ℚ[X], Path o J ∧ 4 ≤ (J 0).natDegree ∧ (J 0).natDegree ≤ 11 ∧
    IntegralForm B K (J 0) ∧ (J 0).eval (z:ℚ) = (y:ℚ)

lemma Fits.common (h : Fits x P Q J) (hp : P ≠ 0) (u : Q.natDegree ≤ 13)
    (g : IntegralForm B K (J 0)) (v : ∀ i ≤ 6, 1 ≤ x i) (odd : ∀ i ≤ 6, Odd (x i))
    (e : ∀ i ≤ 6, x i = x 0 + o i)
    (ht : P.eval t ≠ 0) (r : P.eval t * (a 0*(x 0+t)^2) = Q.eval t)
    (p : 0 < x 0+t) (q : 0 < a 0) : Common B K o (x 0+t) (a 0) := by
  have path := h.path hp
  have y : (shift (J 0) (x 0)).eval ((x 0+t:ℤ):ℚ) = (a 0:ℚ) := by
    rw [shift_eval,Int.cast_add,add_sub_cancel_left]
    exact h.first_value ht r p.ne'
  refine ⟨_,path.rebase e,?_,?_,g.shifted _,y⟩
  · rw [shift_degree]
    by_contra! d
    rw [path.negative v odd (by omega),eval_neg,eval_X] at y
    have i : -(x 0+t) = a 0 := by exact_mod_cast y
    omega
  · rw [shift_degree]
    exact h.first_degree hp u

lemma common_count {α : Type} (s : Finset α) (z y : α → ℤ) (inj : Set.InjOn z ↑s)
    (w : ∀ i ∈ s, |y i| ≤ (B:ℤ)^579) (v : ∀ i ∈ s, |z i| ≤ (B:ℤ)^386)
    (hb : 2 ≤ B) (hf : Nat.factorial 120 < B) (hk : 2^(K+1) ≤ B)
    (a : ∀ i ∈ s, Common B K o (z i) (y i)) :
    s.card ≤ 136*B^177 := by
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · simp
  obtain ⟨J,path,l,u,⟨c,hc,cc,A,r⟩,_⟩ := a i hi
  have agree (j : α) (hj : j ∈ s) : (J 0).eval (z j:ℚ) = (y j:ℚ) := by
    obtain ⟨I,g,_,p,_,e⟩ := a j hj
    rwa [path.unique g u p]
  refine graph_bound s inj agree l u w v hb hf hk hc cc ⟨A,?_⟩
  intro j hj
  have e := r (z j)
  rw [agree j hj] at e
  exact_mod_cast e
end
end SigmaShortPin

/- The constants in the counting estimates are uniform in the offsets. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}
variable {I : ℕ → ℚ[X]}

structure Ready (B K : ℕ) : Prop where
  big : 2000000*100000^6 < (B:ℤ)
  wide : 1000000 ≤ B
  fact : Nat.factorial 120 < B
  prime : 2^(K+1) ≤ B
  split : ∀ P Q : ℤ[X], Q ≠ 0 → P.natDegree ≤ 27 → Q.natDegree ≤ 27 →
    Height B 11341 P → Height B 11341 Q →
      PolyCase B K P Q ∨
      ∃ X : Finset ℤ, X.card ≤ 27+2*B*27 ∧ ∀ t : ℤ, Q.eval t ∣ P.eval t → t ∈ X

lemma eventually_ready : ∃ K L : ℕ, ∀ B ≥ L, Ready B K := by
  obtain ⟨K,L,g⟩ := point_alternative 27 11341
  refine ⟨K,L+2000000*100000^6+1000000+Nat.factorial 120+2^(K+1)+1,fun B h => ?_⟩
  have p : (0:ℤ) ≤ ((2:ℕ):ℤ)^K := by positivity
  exact ⟨by omega,by omega,by omega,by omega,g B (by omega)⟩

lemma Ready.alternative (s : Ready B K) (hp : P ≠ 0) (hP : Weight 1 13 ((B:ℤ)^5741) P)
    (hQ : Weight 1 13 ((B:ℤ)^5741) Q) (h : ∀ i ≤ 6, 1 ≤ x i ∧ x i ≤ (B:ℤ)^386)
    (n : ℕ) (hn : n ≤ 6) :
    PolyCase B K (num x P Q n) (den x P n) ∨ ∃ X : Finset ℤ, X.card ≤ 27+2*B*27 ∧
    ∀ t : ℤ, (den x P n).eval t ∣ (num x P Q n).eval t → t ∈ X := by
  have := s.wide
  obtain ⟨f,g⟩ := fraction_weights (by omega) hP hQ h hn
  exact s.split _ _ (den_ne hp _ _) (g.deg.trans (by omega)) (f.deg.trans (by omega))
    (g.height (by omega) (by omega)) (f.height (by omega) (by omega))
end
end SigmaShortPin

/- Outside one global graph each short interval contributes at most 27 plus 54 times B points. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {i j k l n d e N M B : ℕ} {P Q : ℤ[X]}
variable {s t u v w y z : ℤ}
variable {x a : ℕ → ℤ} {U W : ℕ → ℤ[X]} {V V' : ℤ[X]}
variable {b c : ℤ}
variable {p q : ℕ} {r : ℤ}
variable {H K : ℕ} {T Z : ℤ[X]}
variable {f g : ℚ[X]} {J : ℕ → ℚ[X]} {o : ℕ → ℤ}
variable {I : ℕ → ℚ[X]}

theorem Cell.cover (h : Cell B M x) (s : Ready B K)
    (v : ∀ i ≤ 6, 1 ≤ x i ∧ x i ≤ (B:ℤ)^386)
    (odd : ∀ i ≤ 6, Odd (x i)) (e : ∀ i ≤ 6, x i = x 0 + o i) :
    ∃ T : Finset ℤ, T.card ≤ 27+2*B*27 ∧
      ∀ (t : ℤ) (a : ℕ → ℤ), |t| * (B:ℤ)^186 ≤ M → Steps x a t 6 →
        0 < x 0+t → 0 < a 0 → |a 0*(x 0+t)^2| ≤ (B:ℤ)^965 →
        t ∈ T ∨ Common B K o (x 0+t) (a 0) := by
  obtain ⟨P,Q,hP,hQ,ne,r⟩ := h.relation
  have j : 13 ≤ 27+2*B*27 := by omega
  by_cases hp : P = 0
  · have n := ne.resolve_left (not_not.mpr hp)
    refine ⟨_,(roots_le _).trans (hQ.deg.trans j),?_⟩
    intro t a ht ha _ _ hy
    left
    apply root_of n
    simpa [hp] using (r t a ht ha hy).symm
  by_cases z : ∀ i ≤ 6, PolyCase B K (num x P Q i) (den x P i)
  · obtain ⟨J,g,u⟩ := poly_path z
    refine ⟨_,(roots_le _).trans (hP.deg.trans j),?_⟩
    intro t a ht ha p q hy
    by_cases pt : P.eval t = 0
    · exact Or.inl (root_of hp pt)
    exact Or.inr (g.common hp hQ.deg u (fun i k => (v i k).1) odd e pt (r t a ht ha hy) p q)
  push Not at z
  obtain ⟨i,hi,f⟩ := z
  obtain ⟨T,c,g⟩ := (s.alternative hp hP hQ v i hi).resolve_left f
  refine ⟨T,c,fun t a ht ha _ _ hy => Or.inl (g t ?_)⟩
  exact ⟨a i,(formulas ha (r t a ht ha hy) hi).symm⟩
end
end SigmaShortPin

/- A chain segment determines an exact congruence for the initial cofactor. -/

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
end
end SigmaShape
namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}

def Chain (N L : ℕ) (a q : ℕ → ℕ) :=
  (∀ i ≤ L, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
    a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) ∧
  (∀ i < L, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
def Offsets (K : ℕ) (H : ℕ → ℤ) (q : ℕ → ℕ) :=
  ∀ i ≤ K,(q i:ℤ)=(q 0:ℤ)+H i
lemma Chain.unique {b r : ℕ → ℕ} (h : Chain N 6 a q) (g : Chain N 6 b r)
    (u : Offsets 6 o q) (v : Offsets 6 o r) (l : q 0=r 0) : a 0=b 0 ∧ a 1=b 1 := by
  have e (i : ℕ) (t : i ≤ 6) : q i=r i := by
    have := u i t
    have := v i t
    omega
  obtain ⟨_,_,_,_,_,_,x,w⟩ := h.1 0 (by decide)
  obtain ⟨_,p,_,_,s,_,y,_⟩ := h.1 1 (by decide)
  obtain ⟨_,f,_,_,m,_,z,_⟩ := h.1 2 (by decide)
  have i := (g.1 0 (by decide)).2.2.2.2.2.2.2
  have j := g.2 0 (by decide)
  have k := g.2 1 (by decide)
  norm_num at j k
  rw [←l] at i
  rw [←l,←e 1 (by decide)] at j
  rw [←e 1 (by decide),←e 2 (by decide)] at k
  have same := SigmaShape.recover_unique x y z p s f m w i
    (h.2 0 (by decide)) (h.2 1 (by decide)) j k
  refine ⟨same,?_⟩
  have t := h.2 0 (by decide)
  rw [same,←j] at t
  exact Nat.eq_of_mul_eq_mul_right (pow_pos p.pos 2) (Nat.add_right_cancel t)
end
end SigmaShortPin

/- Choose an integer scale and bound each coordinate of a chain. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}

lemma scale_exists (h : (L+2^192+2)^192 ≤ N) :
    ∃ B ≥ L, 2 ≤ B ∧ B^192 ≤ N ∧ N ≤ B^193 := by
  let B := Nat.findGreatest (fun b => b^192 ≤ N) N
  have l : L+2^192+2 ≤ N := (le_self_pow₀ (by omega) (by decide : (192:ℕ) ≠ 0)).trans h
  have v : L+2^192+2 ≤ B := Nat.le_findGreatest (P:=fun b => b^192 ≤ N) l h
  have u : B^192 ≤ N := Nat.findGreatest_spec (P:=fun b => b^192 ≤ N) l h
  refine ⟨B,by omega,by omega,u,?_⟩
  have r : N < (B+1)^192 := by
    by_contra! e
    have x : B+1 ≤ N := (le_self_pow₀ (by omega) (by decide : (192:ℕ) ≠ 0)).trans e
    have y : B+1 ≤ B := Nat.le_findGreatest (P:=fun b => b^192 ≤ N) x e
    omega
  calc
    _ ≤ (B+1)^192 := r.le
    _ ≤ (2*B)^192 := Nat.pow_le_pow_left (by omega) _
    _ = 2^192*B^192 := mul_pow _ _ _
    _ ≤ B*B^192 := Nat.mul_le_mul_right _ (by omega)
    _ = B^193 := (pow_succ' _ _).symm

structure Scale (B N : ℕ) : Prop where
  two : 2 ≤ B
  low : B^192 ≤ N
  high : N ≤ B^193

lemma Scale.lowN (h : Scale B N) : 2 ≤ N :=
  h.two.trans ((le_self_pow₀ (h.two.trans' (by decide)) (by decide)).trans h.low)

lemma Scale.mass (h : Scale B N) : N^5 ≤ B^965 := by
  exact (Nat.pow_le_pow_left h.high 5).trans (by rw [←pow_mul])

lemma Scale.rows (h : Scale B N) (c : Chain N 6 a q) (hi : i ≤ 6) :
    B^192 ≤ q i ∧ q i ≤ B^386 ∧ a i ≤ B^579 := by
  obtain ⟨_,_,_,_,_,u,v,l⟩ := c.1 i hi
  have p := h.lowN
  have t : a i ≤ N^3 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < N^2)
    rw [show N^3 * N^2 = N^5 by ring]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v.le _)).trans l
  have w : q i ≤ N^2 := by
    have f : (q i)^2 ≤ (N^2)^2 := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < N)
      rw [show N*(N^2)^2 = N^5 by ring]
      exact (Nat.mul_le_mul_right _ u.le).trans l
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) f
  exact ⟨h.low.trans v.le,w.trans ((Nat.pow_le_pow_left h.high 2).trans (by rw [←pow_mul])),
    t.trans ((Nat.pow_le_pow_left h.high 3).trans (by rw [←pow_mul]))⟩
end
end SigmaShortPin

/- Label the least base by its power band and a short subinterval. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}

def width (B n : ℕ) := B^(Nat.log B n)
def label (B n : ℕ) := (Nat.log B n,n*B^186/width B n)

lemma width_range (hb : 2 ≤ B) (l : B^192 ≤ n) (u : n ≤ B^386) :
    B^192 ≤ width B n ∧ width B n ≤ n ∧ width B n ≤ B^386 := by
  have a : 0 < B := by omega
  have p := Nat.pow_log_le_self B (ne_of_gt ((pow_pos a _).trans_le l))
  refine ⟨?_,p,p.trans u⟩
  exact Nat.pow_le_pow_right a ((Nat.le_log_iff_pow_le hb
    (ne_of_gt ((pow_pos a _).trans_le l))).mpr l)

lemma log_index {d : ℕ} (hb : 1 < B) (u : n ≤ B^d) : Nat.log B n ≤ d :=
  (Nat.log_mono_right (b:=B) u).trans_eq (Nat.log_pow hb d)

lemma label_mem (hb : 2 ≤ B) (u : n ≤ B^386) :
    label B n ∈ (range 387) ×ˢ (range (B^187)) := by
  have p : 0 < B := by omega
  have g := log_index hb u
  have a : 0 < width B n := pow_pos p _
  rw [label,mem_product,mem_range,mem_range]
  refine ⟨by omega,(Nat.div_lt_iff_lt_mul a).mpr ?_⟩
  calc
    _ < B^(Nat.log B n+1)*B^186 :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self hb n) (by positivity)
    _ = _ := by rw [pow_succ]; unfold width; ring

lemma floor_close (p : 0 < M) (g : n/M = m/M) :
    |(n:ℤ)-m| ≤ M := by
  have a := Nat.div_mul_le_self n M
  have b := Nat.div_mul_le_self m M
  have c := Nat.lt_div_mul_add (a:=n) p
  have d := Nat.lt_div_mul_add (a:=m) p
  rw [g] at a c
  rw [abs_sub_le_iff]
  omega

lemma label_close (hb : 2 ≤ B) (e : label B n = label B m) :
    |(n:ℤ)-m| * (B:ℤ)^186 ≤ width B n := by
  obtain ⟨u,v⟩ := Prod.mk.inj e
  have j : width B m = width B n := by rw [width,width,u]
  rw [j] at v
  have a : 0 < B := by omega
  have r := floor_close (pow_pos a _) v
  push_cast at r
  rwa [←sub_mul,abs_mul,abs_of_nonneg (pow_nonneg (Int.natCast_nonneg B) _)] at r
end
end SigmaShortPin

/- Choose the least offset and verify the hypotheses of the interval lemma. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}
variable {a' q' : ℕ → ℕ}

structure Sample (N : ℕ) (o : ℕ → ℤ) (n : ℕ) (a q : ℕ → ℕ) : Prop where
  chain : Chain N 6 a q
  fixed : Offsets 6 o q
  start : q 0 = n

def Least (o : ℕ → ℤ) (j : ℕ) := j < 6 ∧ ∀ i < 6, o j ≤ o i

lemma least_exists (o : ℕ → ℤ) : ∃ j, Least o j := by
  obtain ⟨j,h,e⟩ := exists_min_image (range 6) o (by simp)
  exact ⟨j,mem_range.mp h,fun i k => e i (mem_range.mpr k)⟩

def ints (q : ℕ → ℕ) (i : ℕ) := (q i:ℤ)

lemma Sample.eq (s : Sample N o n a q) (h : i ≤ 6) : ints q i = n + o i := by
  rw [ints,s.fixed i h,s.start]

lemma Sample.cast_bounds (s : Sample N o n a q) (r : Scale B N) (h : i ≤ 6) :
    1 ≤ ints q i ∧ ints q i ≤ (B:ℤ)^386 := by
  have j := (s.chain.1 i h).2.1.pos
  unfold ints
  exact ⟨by omega,by exact_mod_cast (r.rows s.chain h).2.1⟩

lemma Sample.odd (s : Sample N o n a q) (r : Scale B N) (h : i ≤ 6) : Odd (ints q i) := by
  obtain ⟨_,p,_,_,_,_,e,_⟩ := s.chain.1 i h
  have := r.lowN
  obtain ⟨w,hw⟩ := p.odd_of_ne_two (by omega)
  refine ⟨w,?_⟩
  unfold ints
  exact_mod_cast hw

lemma Sample.cell (s : Sample N o n a q) (r : Scale B N) (u : Ready B K) (p : Least o j) :
    Cell B (width B (q j)) (ints q) := by
  have e := r.rows s.chain p.1.le
  obtain ⟨l,h,m⟩ := width_range r.two e.1 e.2.1
  refine ⟨u.big,l,m,fun i k => ⟨?_,(s.cast_bounds r k.le).2⟩⟩
  have f : ints q j ≤ ints q i := by
    rw [s.eq p.1.le,s.eq k.le]
    exact add_le_add_right (p.2 i k) _
  exact le_trans (by unfold ints; exact_mod_cast h) f

lemma Sample.shift_equal (s : Sample N o n a q) (t : Sample N o m a' q') (h : i ≤ 6) :
    ints q i + ((m:ℤ)-n) = ints q' i := by
  rw [s.eq h,t.eq h]
  ring
end
end SigmaShortPin

/- A chain in the same interval is a permitted translate of the anchor. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}
variable {a' q' : ℕ → ℕ}

lemma Sample.close (s : Sample N o n a q) (t : Sample N o m a' q')
    (r : Scale B N) (h : j ≤ 6) (e : label B (q j) = label B (q' j)) :
    |(m:ℤ)-n| * (B:ℤ)^186 ≤ width B (q j) := by
  have k := label_close r.two e
  have l : (q j:ℤ)-q' j = -((m:ℤ)-n) := by
    change ints q j - ints q' j = _
    rw [s.eq h,t.eq h]
    ring
  rwa [l,abs_neg] at k

lemma Sample.steps (s : Sample N o n a q) (t : Sample N o m a' q') :
    Steps (ints q) (ints a') ((m:ℤ)-n) 6 := by
  intro i h
  rw [s.shift_equal t h,s.shift_equal t h.le]
  have e : ints a' (i+1)*ints q' (i+1)^2+1 =
      (ints a' i+1)*(ints q' i^2+ints q' i+1) := by
    unfold ints
    exact_mod_cast t.chain.2 i h
  linear_combination e

lemma Sample.cover (s : Sample N o n a q) (r : Scale B N) (u : Ready B K) (p : Least o j) :
    ∃ T : Finset ℤ, T.card ≤ 27+2*B*27 ∧
      ∀ (m : ℕ) (a' q' : ℕ → ℕ), Sample N o m a' q' →
        label B (q j) = label B (q' j) →
        (m:ℤ)-n ∈ T ∨ Common B K o m (a' 0) := by
  obtain ⟨Z,c,g⟩ := (s.cell r u p).cover u (fun _ k => s.cast_bounds r k)
    (fun _ k => s.odd r k) s.fixed
  refine ⟨Z,c,fun m a' q' t e => ?_⟩
  have h := g ((m:ℤ)-n) (ints a') (s.close t r p.1.le e) (s.steps t)
  rw [s.shift_equal t (by decide)] at h
  obtain ⟨a0,q0,_,_,_,_,_,w⟩ := t.chain.1 0 (by decide)
  have k : |ints a' 0*ints q' 0^2| ≤ (B:ℤ)^965 := by
    unfold ints
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast w.trans r.mass
  have f := h (by unfold ints; exact_mod_cast q0.pos) (by unfold ints; exact_mod_cast a0.pos) k
  unfold ints at f
  rwa [t.start] at f
end
end SigmaShortPin

/- Count exceptional starts in one interval by translation from an arbitrary member. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}
variable {a' q' : ℕ → ℕ}

def Exceptional (B K : ℕ) (o : ℕ → ℤ) (f : ℕ → ℕ → ℕ) (n : ℕ) :=
  ¬Common B K o n (f n 0)

lemma one_interval (r : Scale B N) (u : Ready B K) (p : Least o j)
    (h : ∀ n ∈ T, Sample N o n (f n) (g n))
    (b : ∀ n ∈ T, Exceptional B K o f n)
    (y : ℕ × ℕ) (l : ∀ n ∈ T, label B (g n j) = y) :
    T.card ≤ 27+2*B*27 := by
  rcases T.eq_empty_or_nonempty with e|⟨n,hn⟩
  · simp [e]
  obtain ⟨X,w,c⟩ := (h n hn).cover r u p
  apply le_trans _ w
  apply card_le_card_of_injOn (fun m : ℕ => (m:ℤ)-n)
  · intro m hm
    exact (c m (f m) (g m) (h m hm) ((l n hn).trans (l m hm).symm)).resolve_right (b m hm)
  · intro i _ k _ e
    exact Int.ofNat_inj.mp (sub_left_inj.mp e)

set_option maxRecDepth 4096 in
lemma exceptional_count (r : Scale B N) (u : Ready B K)
    (h : ∀ n ∈ T, Sample N o n (f n) (g n))
    (b : ∀ n ∈ T, Exceptional B K o f n) :
    T.card ≤ (27+2*B*27)*(387*B^187) := by
  obtain ⟨j,p⟩ := least_exists o
  let l (n : ℕ) := label B (g n j)
  have e : ∀ n ∈ T, l n ∈ (range 387) ×ˢ (range (B^187)) :=
    by
      intro n hn
      unfold l
      exact label_mem (n:=g n j) (B:=B) r.two (r.rows (h n hn).chain p.1.le).2.1
  have a := card_le_mul_card_image_of_maps_to e (27+2*B*27) (fun y _ =>
    one_interval (f:=f) (g:=g) r u p (fun n hn => h n (mem_filter.mp hn).1)
      (fun n hn => b n (mem_filter.mp hn).1) y (fun _ hn => (mem_filter.mp hn).2))
  rwa [card_product,card_range,card_range] at a
end
end SigmaShortPin

/- Add the global graph once and sum the exceptional fibres over all intervals. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}
variable {a' q' : ℕ → ℕ}

lemma cost_le (b : 1000000 ≤ B) :
    (27+2*B*27)*(387*B^187) + 136*B^177 ≤ B^189 := by
  calc
    _ ≤ 81*B*(387*B^187)+136*B^188 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))
    _ = 31483*B^188 := by ring
    _ ≤ B*B^188 := Nat.mul_le_mul_right _ (by omega)
    _ = B^189 := (pow_succ' _ _).symm

lemma Scale.exponent (r : Scale B N) (v : n ≤ B^189) : n^96 ≤ N^95 := by
  apply (Nat.pow_le_pow_left v 96).trans
  apply le_trans _ (Nat.pow_le_pow_left r.low 95)
  have h (a b c d : ℕ) (l : a*b ≤ c*d) : (B^a)^b ≤ (B^c)^d := by
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by have := r.two; omega) l
  exact h _ _ _ _ (by decide)

lemma samples_count (r : Scale B N) (u : Ready B K)
    (h : ∀ n ∈ T, Sample N o n (f n) (g n)) : T.card^96 ≤ N^95 := by
  let b := Exceptional B K o f
  let U := T.filter b
  let V := T.filter (fun n => ¬b n)
  have a : U.card ≤ (27+2*B*27)*(387*B^187) :=
    exceptional_count (f:=f) (g:=g) (o:=o) r u (fun n hn => h n (mem_filter.mp hn).1)
      (fun _ hn => (mem_filter.mp hn).2)
  have p (n : ℕ) (hn : n ∈ V) := h n (mem_filter.mp hn).1
  have c : V.card ≤ 136*B^177 := by
    apply common_count (o:=o) V (fun n => (n:ℤ)) (fun n => (f n 0:ℤ))
      (fun i _ j _ e => Int.ofNat_inj.mp e) _ _ r.two u.fact u.prime
    · intro n hn
      exact not_not.mp (mem_filter.mp hn).2
    · intro n hn
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast (r.rows (p n hn).chain (by decide : 0 ≤ 6)).2.2
    · intro n hn
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      have k := (r.rows (p n hn).chain (by decide : 0 ≤ 6)).2.1
      rw [(p n hn).start] at k
      exact_mod_cast k
  have e : U.card+V.card = T.card := card_filter_add_card_filter_not b
  exact r.exponent (e ▸ (Nat.add_le_add a c).trans (cost_le u.wide))
end
end SigmaShortPin

/- Count one gap pair per starting prime, using the first two transitions for uniqueness. -/

namespace SigmaShortPin
noncomputable section
open Finset Polynomial
open scoped Classical
variable {B K N L M n m i j k z w : ℕ} {a q : ℕ → ℕ} {o : ℕ → ℤ}
variable {T : Finset ℕ} {f g : ℕ → ℕ → ℕ}
variable {a' q' : ℕ → ℕ}

theorem fixed_offsets :
    ∃ T : ℕ, ∀ N ≥ T, ∀ H : ℕ → ℤ, ∃ S : Finset (ℤ × ℤ), S.card^96 ≤ N^95 ∧
      ∀ a q : ℕ → ℕ,
      (∀ i ≤ 6, (a i).Prime ∧ (q i).Prime ∧ a i ≠ q i ∧
        a i % 12 = 1 ∧ q i % 3 = 2 ∧ N < a i ∧ N < q i ∧ a i * q i^2 ≤ N^5) →
      (∀ i < 6, a (i+1) * q (i+1)^2+1 = (a i+1)*(q i^2+q i+1)) →
      (∀ t ≤ 6, (q t:ℤ) = (q 0:ℤ) + H t) →
        ((q 1:ℤ)-q 0, (a 1:ℤ)-a 0) ∈ S := by
  obtain ⟨K,L,k⟩ := eventually_ready
  refine ⟨(L+2^192+2)^192,fun N h o => ?_⟩
  obtain ⟨B,b,p,l,r⟩ := scale_exists h
  have u := k B b
  have s : Scale B N := ⟨p,l,r⟩
  let T := (range (B^386+1)).filter (fun n => ∃ a q, Sample N o n a q)
  have sel (n : ℕ) : ∃ a q, n ∈ T → Sample N o n a q := by
    by_cases e : n ∈ T
    · obtain ⟨a,q,w⟩ := (mem_filter.mp e).2
      exact ⟨a,q,fun _ => w⟩
    exact ⟨0,0,fun g => (e g).elim⟩
  choose f g hg using sel
  let pair (n : ℕ) := (o 1,(f n 1:ℤ)-f n 0)
  refine ⟨T.image pair,(Nat.pow_le_pow_left card_image_le 96).trans (samples_count s u hg),?_⟩
  intro a q ha hq ho
  have ch : Chain N 6 a q := ⟨ha,hq⟩
  have e : q 0 ∈ T := mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (s.rows ch (by decide : 0 ≤ 6)).2.1),
      a,q,ch,ho,rfl⟩
  have t := hg _ e
  obtain ⟨v,w⟩ := t.chain.unique ch t.fixed ho t.start
  apply mem_image.mpr
  refine ⟨q 0,e,?_⟩
  unfold pair
  rw [v,w,ho 1 (by decide),add_sub_cancel_left]
end
end SigmaShortPin

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R2_H2_R3_H2_R1_H3_R1.H1 := by
  exact SigmaShortPin.fixed_offsets
