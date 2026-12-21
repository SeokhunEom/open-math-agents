import SigmaWingAll

/-! Small affine links force a logarithmic bound on integer prime chains. Theorems SigmaSnipe.recover, SigmaSnipe.escape and SigmaSnipe.quintic. -/

/- Height estimates for integer evaluations, independent of the coefficients of the affine changes. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}

structure Size (R : ℤ) (d : ℕ) (a : ℤ) : Prop where
  big : 8 ≤ R
  bound : |a| ≤ R^d

lemma Size.lo (p : Size R k x) : 1 ≤ R := by have := p.big;omega
lemma Size.pos (p : Size R k x) : 0 < R := p.lo

lemma Size.raise (p : Size R k x) (g : k ≤ j) : Size R j x :=
  ⟨p.big,p.bound.trans (pow_le_pow_right₀ p.lo g)⟩

lemma Size.mul (p : Size R j x) (g : Size R k y) : Size R (j+k) (x*y) := by
  refine ⟨p.big,?_⟩
  rw [abs_mul,pow_add]
  exact mul_le_mul p.bound g.bound (abs_nonneg _) ((abs_nonneg _).trans p.bound)

lemma Size.pow (p : Size R j x) (k : ℕ) : Size R (j*k) (x^k) := by
  refine ⟨p.big,?_⟩
  rw [abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) p.bound k

lemma Size.add (p : Size R j x) (g : Size R k y) : Size R (max j k+1) (x+y) := by
  refine ⟨p.big,(abs_add_le ..).trans ?_⟩
  have h := (p.raise (le_max_left j k)).bound
  have i := (g.raise (le_max_right j k)).bound
  apply (add_le_add h i).trans
  rw [←mul_two,pow_succ]
  exact mul_le_mul_of_nonneg_left (by have := p.big;omega) ((abs_nonneg _).trans h)

lemma Size.neg (p : Size R k x) : Size R k (-x) := ⟨p.big,by rw [abs_neg];exact p.bound⟩

lemma Size.sub (p : Size R j x) (g : Size R k y) : Size R (max j k+1) (x-y) := by
  rw [sub_eq_add_neg];exact p.add g.neg

lemma Size.one (p : 8 ≤ R) : Size R 0 1 := ⟨p,by simp⟩

#print axioms Size.raise
#print axioms Size.mul
#print axioms Size.pow
#print axioms Size.add
#print axioms Size.sub

end
end SigmaSnipe

/- An integer root far beyond a short table of small values forces a polynomial identity. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}
variable {P Q T V W : ℤ[X]}

lemma grid (P : ℤ[X]) (d : P.natDegree < k)
    (e : ∀ i : Fin k, P.eval (i.val:ℤ)=0) : P=0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P _ e (by simpa using d)
  intro a b h
  change (a.val:ℤ)=(b.val:ℤ) at h
  exact Fin.ext (by exact_mod_cast h)

lemma far_root (d : P.natDegree < k) (z : P.eval q=0)
    (e : ∀ i : Fin k, |P.eval (i.val:ℤ)| + (i.val:ℤ) < q) : P=0 := by
  apply grid P d
  intro i
  have v := sub_dvd_eval_sub q (i.val:ℤ) P
  rw [z,zero_sub,dvd_neg] at v
  apply Int.eq_zero_of_abs_lt_dvd v
  have := e i
  omega

#print axioms grid
#print axioms far_root
end
end SigmaSnipe

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R a b c q r s u v d x y z : ℤ} {j k l : ℕ}

abbrev Digit (R : ℤ) (k : ℕ) := Fin (R^k).toNat
lemma digit_lt (i : Digit R k) : (i.val:ℤ)<R^k := by
  have b := i.isLt
  omega

lemma digit_size (p : 8 ≤ R) (i : Digit R k) : Size R k (i.val:ℤ) := by
  refine ⟨p,?_⟩
  rw [abs_of_nonneg (by omega)]
  exact (digit_lt i).le

lemma digit_diff (p : 8 ≤ R) (i j : Digit R k) : Size R k ((i.val:ℤ)-j.val) := by
  have a := digit_lt i
  have b := digit_lt j
  exact ⟨p,abs_le.mpr (by omega)⟩

def encode (h : Size R k x) : Digit R (k+1) := by
  refine ⟨(x+R^k).toNat,?_⟩
  have u := h.bound
  have t : 0 < R^k := pow_pos h.pos _
  have v : 3*R^k ≤ R^(k+1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by have := h.big;omega) t.le
  have := le_abs_self x
  omega

lemma enc_eq (h : Size R k x) (g : Size R k y) (c : encode h = encode g) : x=y := by
  have a := (abs_le.mp h.bound).1
  have b := (abs_le.mp g.bound).1
  have t : (x+R^k).toNat = (y+R^k).toNat := congrArg Fin.val c
  omega


#print axioms digit_diff
#print axioms enc_eq
end
end SigmaSnipe

/- A short integral polynomial from a vector of bounded coefficients. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}

abbrev VectorZ (l : ℕ) := Fin l → ℤ

def form (f : VectorZ l) : ℤ[X] := ∑ i, C (f i) * X^i.val

def small (R : ℤ) (k : ℕ) (f : VectorZ l) : Prop := ∀ i, Size R k (f i)

lemma form_coeff (f : VectorZ l) (i : Fin l) : (form f).coeff i.val = f i := by
  rw [form,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    have h : i.val ≠ j.val := fun v => hj (Fin.ext v.symm)
    simp [h]

lemma form_sub (f g : VectorZ l) : form (fun i => f i - g i) = form f - form g := by
  simp only [form,map_sub,sub_mul,Finset.sum_sub_distrib]

lemma form_le (f : VectorZ l) : (form f).natDegree ≤ l-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_sub_one_of_lt i.isLt

lemma form_abs {f : VectorZ l} (s : small R k f) (t : (l:ℤ) ≤ R)
    (p : 8 ≤ R) (b : 1 ≤ x) (w : |y| ≤ x) :
    |(form f).eval y| ≤ R^(k+1)*x^(l-1) := by
  rw [form,eval_finsetSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (R^k*x^(l-1)) ?_).trans
  · rw [card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc]
    apply mul_le_mul_of_nonneg_right t
    have : 0 < R := by omega
    positivity
  · intro i _
    rw [eval_mul,eval_C,eval_pow,eval_X,abs_mul,abs_pow]
    apply mul_le_mul (s i).bound
    · exact (pow_le_pow_left₀ (abs_nonneg _) w _).trans
        (pow_le_pow_right₀ b (Nat.le_sub_one_of_lt i.isLt))
    · positivity
    · exact (abs_nonneg _).trans (s i).bound

lemma small.eval {f : VectorZ l} (s : small R k f) (t : (l:ℤ) ≤ R) (b : Size R m x) :
    Size R (k+1+m*l) ((form f).eval x) := by
  refine ⟨b.big, ?_⟩
  rw [pow_add,pow_mul]
  have v := one_le_pow₀ (n:=m) b.lo
  exact (form_abs s t b.big v b.bound).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ v (Nat.sub_le _ _)) (pow_nonneg b.pos.le _))

lemma small.ident {f : VectorZ l} (s : small R k f) (t : (l:ℤ) ≤ R)
    (p : 8 ≤ R) (g : R^(k+1+l+1) ≤ q) (z : (form f).eval q=0) : ∀ i, f i = 0 := by
  intro i
  have d := form_le f
  have j := far_root (d.trans_lt (by have := i.isLt; omega : l-1 < l)) z (by
    intro y
    have m : (y.val:ℤ) < l := by exact_mod_cast y.isLt
    have e := s.eval t (show Size R 1 (y.val:ℤ) from
      ⟨p,by rw [pow_one,abs_of_nonneg (by omega)];omega⟩)
    have v := e.bound
    rw [one_mul] at v
    have a : R ≤ R^(k+1+l) := le_self_pow₀ (by omega) (by omega)
    rw [pow_succ'] at g
    nlinarith)
  rw [← form_coeff f i,j,coeff_zero]

#print axioms form_coeff
#print axioms form_sub
#print axioms form_le
#print axioms form_abs
#print axioms small.eval
#print axioms small.ident
end
end SigmaSnipe

/- Choose a short integer interpolation grid on an affine line using one known integer point. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}

structure Change where
  mul : ℤ
  add : ℤ
  den : ℤ

structure Link (e : Change) (R q r : ℤ) : Prop where
  sm : Size R 1 e.mul
  sa : Size R 1 e.add
  sd : Size R 1 e.den
  nm : e.mul ≠ 0
  nd : e.den ≠ 0
  at_q : e.den*r=e.mul*q+e.add

namespace Change

def left (e : Change) (q : ℤ) (i : ℕ) : ℤ := q % e.den + e.den*i
def right (e : Change) (q r : ℤ) (i : ℕ) : ℤ := r+e.mul*(i-q/e.den)
def slope (e : Change) : ℚ := e.mul / (e.den : ℚ)
def lin (e : Change) : ℚ[X] := (C (e.mul:ℚ)*X + C (e.add:ℚ))*C ((e.den:ℚ)⁻¹)

end Change

variable {e : Change}

lemma Link.grid (h : Link e R q r) (i : ℕ) :
    e.den * e.right q r i = e.mul * e.left q i + e.add := by
  unfold Change.right Change.left
  linear_combination h.at_q - e.mul * (Int.ediv_mul_add_emod q e.den)

lemma Link.inject (h : Link e R q r) :
    Function.Injective (fun i : Fin l => (e.left q i.val:ℚ)) := by
  intro i j g
  have v : e.left q i.val = e.left q j.val := Int.cast_injective (α:=ℚ) g
  have u := mul_left_cancel₀ h.nd (add_left_cancel v)
  exact Fin.ext (by exact_mod_cast u)

lemma Link.point (h : Link e R q r) (u : e.den * y = e.mul * x + e.add) :
    e.lin.eval (x:ℚ) = y := by
  have d : (e.den:ℚ) ≠ 0 := by exact_mod_cast h.nd
  have v : (e.den:ℚ)*y = (e.mul:ℚ)*x+e.add := by exact_mod_cast u
  rw [Change.lin,eval_mul,eval_C,eval_add,eval_mul,eval_C,eval_X,eval_C,← v]
  field_simp

lemma Link.small (h : Link e R q r) (l : (i:ℤ) < R) :
    Size R 5 (e.left q i) ∧ Size R 5 (e.right q r i) := by
  have b := h.sd.big
  have v := Int.emod_lt q h.nd
  rw [Int.natCast_natAbs] at v
  have w := Int.emod_nonneg q h.nd
  have a : Size R 1 (q%e.den) := by
    refine ⟨b,?_⟩
    rw [abs_of_nonneg w]
    exact v.le.trans h.sd.bound
  have p : Size R 1 (i:ℤ) := ⟨b,by rw [pow_one,Int.abs_natCast];omega⟩
  have u : Size R 3 (e.left q i) := a.add (h.sd.mul p)
  refine ⟨u.raise (by decide), b, ?_⟩
  apply (le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h.nd)).trans
  rw [← abs_mul,h.grid]
  exact ((h.sm.mul u).add h.sa).bound

lemma Link.ratio (h : Link e R q r) (p : 1 ≤ r) : q ≤ R^2*r := by
  have y := h.sd.bound
  have z := h.sa.bound
  have b := h.sd.big
  rw [pow_one] at y z
  calc
    q ≤ |q| := le_abs_self _
    _ ≤ |e.mul| * |q| := le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs h.nm)
    _ = |e.den*r-e.add| := by rw [← abs_mul,h.at_q,add_sub_cancel_right]
    _ ≤ |e.den*r|+|e.add| := abs_sub _ _
    _ ≤ R*r+R := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ r)]
      exact add_le_add (mul_le_mul_of_nonneg_right y (by omega)) z
    _ ≤ R^2*r := by
      have g : R+R ≤ R^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right g (by omega : 0 ≤ r)]

#print axioms Link.grid
#print axioms Link.inject
#print axioms Link.point
#print axioms Link.small
#print axioms Link.ratio
end
end SigmaSnipe

/- A window of h transitions gives one fewer linear constraint than unknowns. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}

def slack (h : ℕ) := 10*h + 16
def weight (h : ℕ) := slack h * (h * (2*h+2)) + 1

abbrev Input (h : ℕ) (R : ℤ) :=
  Digit R (weight h) × (Fin (h+1) → Fin (2*h) → Digit R (weight h))

abbrev Output (h : ℕ) (R : ℤ) :=
  Fin h → Fin (2*h+2) → Digit R (weight h + 10*h + 15 + 1)

lemma more (h : ℕ) (g : 8 ≤ R) :
    Fintype.card (Output h R) < Fintype.card (Input h R) := by
  have d : 1 < R.toNat := by omega
  have eq (i : ℕ) : (R^i).toNat = R.toNat^i := by
    apply Int.natCast_inj.mp
    rw [Int.toNat_of_nonneg (pow_nonneg (by omega : (0:ℤ) ≤ R) i),Int.natCast_pow,
      Int.toNat_of_nonneg (by omega : (0:ℤ) ≤ R)]
  simp only [Input,Output,Digit,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    eq,← pow_mul,← pow_add]
  apply Nat.pow_lt_pow_right d
  unfold weight slack
  nlinarith

def cycleZ (x : ℤ) := x^2+x+1

def error (f g : VectorZ l) (z x y : ℤ) :=
  (form g).eval y * y^2 + z - ((form f).eval x + z) * cycleZ x

lemma error_size {f g : VectorZ (2*h)}
    (u : small R k f) (v : small R k g) (w : Size R k z)
    (t : ((2*h : ℕ) : ℤ) ≤ R) (a : Size R 5 x) (b : Size R 5 y) :
    Size R (k + 10*h + 15) (error f g z x y) := by
  have s := ((a.pow 2).add a).add (Size.one w.big)
  apply ((((v.eval t b).mul (b.pow 2)).add w).sub (((u.eval t a).add w).mul s)).raise
  omega

lemma error_sub {f g F G : VectorZ l} (e : error f g z x y = error F G w x y) :
    error (fun j => f j - F j) (fun j => g j - G j) (z-w) x y = 0 := by
  unfold error at *
  rw [form_sub,form_sub,eval_sub,eval_sub]
  linear_combination e

def scalar (p : Input h R) : ℤ := p.1.val
def row (p : Input h R) (i : Fin (h+1)) : VectorZ (2*h) := fun j => (p.2 i j).val

lemma row_small (g : 8 ≤ R) (p : Input h R) (i : Fin (h+1)) :
    small R (weight h) (row p i) := fun _ => digit_size g _

#print axioms more
#print axioms error_size
#print axioms error_sub
#print axioms row_small
end
end SigmaSnipe

/- Use a collision on the grids of all h lines to construct a simultaneous integral solution. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

structure Lines (R : ℤ) (h : ℕ) (E : ℕ → Change) (Y : ℕ → ℤ) : Prop where
  big : 8 ≤ R
  room : ((2*h+2 : ℕ):ℤ) ≤ R
  links : ∀ i < h, Link (E i) R (Y i) (Y (i+1))

def test (e : Change) (q r : ℤ) (f g : VectorZ l) (z : ℤ) (j : ℕ) :=
  error f g z (e.left q j) (e.right q r j)

structure Pencil (R : ℤ) (h : ℕ) (E : ℕ → Change) (Y : ℕ → ℤ)
    (z : ℤ) (F : Fin (h+1) → VectorZ (2*h)) : Prop where
  den : Size R (weight h) z
  coeff : ∀ i, small R (weight h) (F i)
  ne : z = 0 → (∀ i j, F i j = 0) → False
  eqn : ∀ i : Fin h, ∀ j : Fin (2*h+2),
    test (E i) (Y i) (Y (i.val+1)) (F i.castSucc) (F i.succ) z j = 0

lemma Lines.box (g : Lines R h E Y) (p : Input h R) (i : Fin h) (j : Fin (2*h+2)) :
    Size R (weight h + 10*h + 15)
      (test (E i) (Y i) (Y (i.val+1)) (row p i.castSucc) (row p i.succ) (scalar p) j) := by
  have u := (g.links _ i.isLt).small (i:=j.val)
    ((show (j.val:ℤ) < ((2*h+2:ℕ):ℤ) by exact_mod_cast j.isLt).trans_le g.room)
  exact error_size (row_small g.big _ _) (row_small g.big _ _)
    (digit_size g.big _) (by have := g.room; omega) u.1 u.2

def Lines.code (g : Lines R h E Y) (p : Input h R) : Output h R :=
  fun i j => encode (g.box p i j)

lemma Lines.pencil (g : Lines R h E Y) :
    ∃ z F, Pencil R h E Y z F := by
  have c : ¬ Function.Injective g.code :=
    fun v => (more h g.big).not_ge (Fintype.card_le_of_injective _ v)
  unfold Function.Injective at c
  push Not at c
  obtain ⟨p,s,e,n⟩ := c
  refine ⟨scalar p-scalar s,fun i j => row p i j-row s i j,
    digit_diff g.big _ _,fun _ _ => digit_diff g.big _ _,?_,?_⟩
  · intro d m
    apply n
    apply Prod.ext
    · apply Fin.ext
      exact_mod_cast (show (p.1.val:ℤ)=s.1.val from sub_eq_zero.mp d)
    · funext i j
      apply Fin.ext
      exact_mod_cast (show ((p.2 i j).val:ℤ)=(s.2 i j).val from sub_eq_zero.mp (m i j))
  · intro i j
    exact error_sub (enc_eq (g.box p i j) (g.box s i j) (congrFun (congrFun e i) j))

#print axioms Lines.box
#print axioms Lines.pencil
end
end SigmaSnipe

/- The sampled constraints are rational polynomial identities. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

def liftZ (P : ℤ[X]) : ℚ[X] := P.map (Int.castRingHom ℚ)

lemma evalZ (P : ℤ[X]) (x : ℤ) : (liftZ P).eval (x:ℚ) = P.eval x := by
  rw [liftZ,eval_map]
  exact eval₂_at_apply (Int.castRingHom ℚ) x

def defect (e : Change) (P Q : ℤ[X]) (z : ℤ) :=
  (liftZ Q).comp e.lin * e.lin^2 + C (z:ℚ) -
    (liftZ P + C (z:ℚ)) * (X^2+X+1)

variable {e : Change} {f g : VectorZ l}

lemma defect_eval (w : e.lin.eval (x:ℚ) = y) :
    (defect e (form f) (form g) z).eval (x:ℚ) = (error f g z x y:ℚ) := by
  simp only [defect,eval_sub,eval_add,eval_mul,eval_comp,eval_pow,eval_one,eval_X,
    eval_C,w,evalZ,error,cycleZ,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one]

lemma Change.lin_deg (e : Change) : e.lin.natDegree ≤ 1 := by
  unfold Change.lin
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero,natDegree_add_C]
  exact (natDegree_C_mul_le _ _).trans natDegree_X.le

lemma defect_deg (e : Change) (f g : VectorZ l) (z : ℤ) (p : 0 < l) :
    (defect e (form f) (form g) z).natDegree < l+2 := by
  have d : (liftZ (form f)).natDegree ≤ l-1 := natDegree_map_le.trans (form_le _)
  have v : (liftZ (form g)).natDegree ≤ l-1 := natDegree_map_le.trans (form_le _)
  have a : ((X:ℚ[X])^2+X+1).natDegree ≤ 2 := by
    apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le <;> simp
    · simp
  unfold defect
  apply lt_of_le_of_lt (natDegree_sub_le _ _)
  apply max_lt
  · rw [natDegree_add_C]
    apply natDegree_mul_le.trans_lt
    rw [natDegree_comp,natDegree_pow]
    have k := Nat.mul_le_mul v e.lin_deg
    have t := e.lin_deg
    omega
  · apply natDegree_mul_le.trans_lt
    rw [natDegree_add_C]; omega

lemma identity (h : Link e R q r) (p : 0 < l)
    (v : ∀ i : Fin (l+2), test e q r f g z i = 0) :
    defect e (form f) (form g) z = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h.inject (fun i : Fin (l+2) => ?_)
  · simpa only [Fintype.card_fin] using defect_deg e f g z p
  · rw [defect_eval (h.point (h.grid i.val))]
    exact_mod_cast v i

lemma applies (h : Link e R q r) (v : defect e (form f) (form g) z = 0) :
    error f g z q r = 0 := by
  have u := defect_eval (z:=z) (f:=f) (g:=g) (h.point h.at_q)
  rw [v,eval_zero] at u
  exact_mod_cast u.symm

#print axioms evalZ
#print axioms defect_eval
#print axioms Change.lin_deg
#print axioms defect_deg
#print axioms identity
#print axioms applies
end
end SigmaSnipe

/- A homogeneous discrepancy is divisible by the full product of the future squares, with multiplicities. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

def cost (h : ℕ) := 2*weight h + (2*h)*(2*h) + 2*h + 10

structure Box (R : ℤ) (h : ℕ) (E : ℕ → Change) (Y W : ℕ → ℤ) extends
    Lines R h E Y where
  pos : 0 < h
  high : ∀ i ≤ h, R^(cost h) < Y i
  size : |W 0| ≤ Y 0 ^ (2*h-1)
  rule : ∀ i < h, W (i+1) * Y (i+1)^2+1 = (W i+1)*cycleZ (Y i)
  cop : ∀ i < h, ∀ j < h, IsCoprime (Y (i+1)) (cycleZ (Y j))

def modulus (Y : ℕ → ℤ) (h : ℕ) := ∏ i ∈ range h, (Y (i+1))^2

lemma Box.min (g : Box R h E Y W) (l : i ≤ h) : 1 ≤ Y i := by
  have p : 1 ≤ R := by have := g.big; omega
  exact (one_le_pow₀ p).trans (g.high i l).le

lemma Box.tel (g : Box R h E Y W) {f : ℕ → ℤ}
    (u : ∀ i < h, f (i+1)*Y (i+1)^2=f i*cycleZ (Y i)) :
    modulus Y h ∣ f 0 := by
  have eq (k : ℕ) (l : k ≤ h) :
      f k * modulus Y k = f 0 * ∏ i ∈ range k, cycleZ (Y i) := by
    induction k with
    | zero => simp [modulus]
    | succ k ih =>
      rw [prod_range_succ,← mul_assoc,← ih (by omega)]
      rw [modulus,prod_range_succ,mul_left_comm,u k l,modulus]
      ring
  have a : IsCoprime (modulus Y h) (∏ i ∈ range h, cycleZ (Y i)) :=
    IsCoprime.prod_left fun i hi => IsCoprime.pow_left
      (IsCoprime.prod_right fun j hj => g.cop i (mem_range.mp hi) j (mem_range.mp hj))
  exact a.dvd_of_dvd_mul_right ⟨f h,by rw [← eq h le_rfl,mul_comm]⟩

lemma Box.spread (g : Box R h E Y W) (l : i ≤ h) : Y 0 ≤ R^(2*i) * Y i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have p := (g.links i l).ratio (g.min l)
    rw [Nat.mul_succ,pow_add,mul_assoc]
    exact (ih (by omega)).trans (mul_le_mul_of_nonneg_left p (by
      exact pow_nonneg (by have := g.big; omega) _))

lemma sq_product (f g : ℕ → ℤ) (s : Finset ℕ)
    (v : ∀ i ∈ s, (f i)^2 ≤ (g i)^2) :
    ∏ i ∈ s, (f i)^2 ≤ ∏ i ∈ s, (g i)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s u ih =>
    rw [prod_insert u,prod_insert u]
    exact mul_le_mul (v i (mem_insert_self _ _))
      (ih (fun j w => v j (mem_insert_of_mem w)))
      (prod_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)

lemma Box.mass (g : Box R h E Y W) :
    Y 0 ^ (2*h) ≤ R^((2*h)*(2*h)) * modulus Y h := by
  have u : 1 ≤ R := by have := g.big; omega
  calc
    _ = ∏ _i ∈ range h, Y 0 ^ 2 := by rw [prod_const,card_range,pow_mul]
    _ ≤ ∏ i ∈ range h, (R^(2*h)*Y (i+1))^2 := by
      apply sq_product (fun _ => Y 0) (fun i => R^(2*h)*Y (i+1))
      intro i hi
      have v : i+1 ≤ h := mem_range.mp hi
      refine pow_le_pow_left₀ (zero_le_one.trans (g.min (Nat.zero_le _))) ((g.spread v).trans ?_) _
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u (by omega)) (zero_le_one.trans (g.min v))
    _ = _ := by
      simp only [mul_pow,prod_mul_distrib,prod_const,card_range,modulus,← pow_mul,mul_assoc]

#print axioms Box.min
#print axioms Box.tel
#print axioms Box.spread
#print axioms Box.mass
end
end SigmaSnipe

/- The coefficient bound and the product modulus force agreement at each integer sample. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

def delta (F : Fin (h+1) → VectorZ (2*h)) (Y W : ℕ → ℤ) (z : ℤ) (i : ℕ) :=
  if e : i ≤ h then (form (F ⟨i,Nat.lt_succ_of_le e⟩)).eval (Y i) - z*W i else 0

lemma delta_at (u : i ≤ h) :
    delta F Y W z i = (form (F ⟨i,Nat.lt_succ_of_le u⟩)).eval (Y i) - z*W i := by
  unfold delta
  split
  · rfl
  · contradiction

lemma Pencil.defect (p : Pencil R h E Y z F) (g : Box R h E Y W) (i : Fin h) :
    SigmaSnipe.defect (E i) (form (F i.castSucc)) (form (F i.succ)) z = 0 :=
  identity (g.links _ i.isLt) (by have := g.pos; omega) (p.eqn i)

lemma Pencil.tel (p : Pencil R h E Y z F) (g : Box R h E Y W) (u : i < h) :
    delta F Y W z (i+1)*Y (i+1)^2 = delta F Y W z i * cycleZ (Y i) := by
  have e := applies (g.links _ u) (p.defect g ⟨i,u⟩)
  simp only [error,Fin.succ,Fin.castSucc,Fin.castAdd,Fin.castLE] at e
  rw [delta_at (show i+1 ≤ h from u),delta_at u.le]
  linear_combination e - z * (g.rule i u)

lemma Pencil.close (p : Pencil R h E Y z F) (g : Box R h E Y W) :
    |delta F Y W z 0| < modulus Y h := by
  let k := weight h
  let d := (2*h)*(2*h)
  have r : 1 ≤ R := by have := g.big; omega
  have s := g.min (i:=0) (by omega)
  have y : 0 < Y 0 := by omega
  have u : |delta F Y W z 0| ≤ R^(k+2)*Y 0 ^ (2*h-1) := by
    rw [delta_at (Nat.zero_le _)]
    apply (abs_sub _ _).trans
    have e := form_abs (p.coeff ⟨0,Nat.succ_pos _⟩) (by have := g.room; omega)
      g.big s (le_of_eq (abs_of_pos y))
    rw [abs_mul]
    apply (add_le_add e (mul_le_mul p.den.bound g.size (abs_nonneg _) (pow_nonneg (by omega) _))).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg y.le _)
    change R^(k+1) + R^k ≤ R^(k+2)
    have b : R^k ≤ R^(k+1) := pow_le_pow_right₀ r (Nat.le_succ k)
    rw [pow_succ R (k+1)]
    exact (add_le_add le_rfl b).trans (by
      rw [← mul_two]
      exact mul_le_mul_of_nonneg_left (by have := g.big; omega) (pow_nonneg (by omega) _))
  have t : R^(d+(k+2)) < Y 0 := (pow_le_pow_right₀ r
    (show d+(k+2) ≤ cost h by unfold d k cost; omega)).trans_lt (g.high 0 (Nat.zero_le _))
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (show 0 ≤ R by omega) d)
  apply (mul_le_mul_of_nonneg_left u (pow_nonneg (by omega) d)).trans_lt
  rw [← mul_assoc,← pow_add]
  apply (mul_lt_mul_of_pos_right t (pow_pos y (2*h-1))).trans_le
  rw [← pow_succ',Nat.sub_add_cancel (by have := g.pos; omega)]
  exact g.mass

lemma Pencil.values (p : Pencil R h E Y z F) (g : Box R h E Y W) (i : Fin (h+1)) :
    (form (F i)).eval (Y i) = z*W i := by
  have e := Int.eq_zero_of_abs_lt_dvd (g.tel fun _ v => p.tel g v) (p.close g)
  have v (k : ℕ) (l : k ≤ h) : delta F Y W z k = 0 := by
    induction k with
    | zero => exact e
    | succ k ih =>
      have a := p.tel g (i:=k) l
      rw [ih (by omega),zero_mul] at a
      have b := g.min l
      exact (mul_eq_zero.mp a).resolve_right (pow_ne_zero 2 (by omega))
  have r := v _ (Nat.le_of_lt_succ i.isLt)
  rw [delta_at (Nat.le_of_lt_succ i.isLt)] at r
  exact sub_eq_zero.mp r

#print axioms Pencil.defect
#print axioms Pencil.tel
#print axioms Pencil.close
#print axioms Pencil.values
end
end SigmaSnipe

/- The denominator is nonzero and overlapping windows give exactly the same rational chart. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

lemma Pencil.nonzero (p : Pencil R h E Y z F) (g : Box R h E Y W) : z ≠ 0 := by
  intro v
  apply p.ne v
  intro i
  have s := p.values g i
  rw [v,zero_mul] at s
  apply (p.coeff i).ident (by have := g.room; omega) g.big _ s
  exact (pow_le_pow_right₀ (show 1 ≤ R by have := g.big; omega)
    (by unfold cost; omega : weight h+1+2*h+1 ≤ cost h)).trans
      (g.high _ (Nat.le_of_lt_succ i.isLt)).le

lemma form_mul (f : VectorZ l) (z : ℤ) : form (fun j => z*f j) = C z * form f := by
  simp only [form,map_mul,mul_assoc,Finset.mul_sum]

def norm (f : VectorZ l) (z : ℤ) := liftZ (form f) * C ((z:ℚ)⁻¹)

def Model (R : ℤ) (h : ℕ) (q a : ℤ) (U : ℚ[X]) : Prop :=
  ∃ (f : VectorZ (2*h)) (z : ℤ), z ≠ 0 ∧ Size R (weight h) z ∧
    small R (weight h) f ∧ (form f).eval q = z*a ∧ U = norm f z

variable {U V : ℚ[X]}

lemma Model.value (p : Model R h q a U) : U.eval (q:ℚ) = a := by
  obtain ⟨f,z,nz,-,-,e,rfl⟩ := p
  have y : (z:ℚ) ≠ 0 := by exact_mod_cast nz
  rw [norm,eval_mul,eval_C,evalZ,e,Int.cast_mul]
  field_simp

lemma Model.degree (p : Model R h q a U) : U.natDegree ≤ 2*h-1 := by
  obtain ⟨f,z,-,-,-,-,rfl⟩ := p
  apply natDegree_mul_le.trans
  rw [natDegree_C,add_zero]
  exact natDegree_map_le.trans (form_le _)

lemma Model.unique (p : Model R h q a U) (s : Model R h q a V)
    (l : ((2*h : ℕ):ℤ) ≤ R) (u : R^(cost h) < q) : U = V := by
  obtain ⟨f,z,nz,hz,b,e,rfl⟩ := p
  obtain ⟨g,w,nw,hw,c,d,rfl⟩ := s
  let M := fun j => w*f j-z*g j
  let k := weight h + weight h + 1
  have y : small R k M := by
    intro j
    simpa only [max_self] using ((hw.mul (b j)).sub (hz.mul (c j)))
  have v : (form M).eval q = 0 := by
    unfold M
    rw [form_sub,form_mul,form_mul,eval_sub,eval_mul,eval_mul,eval_C,eval_C,e,d]
    ring
  have x := y.ident l hz.big ((pow_le_pow_right₀ hz.lo
    (by unfold k cost; omega : k+1+2*h+1 ≤ cost h)).trans u.le) v
  have m : C w * form f = C z * form g := by
    rw [← form_mul,← form_mul]
    exact congrArg form (funext fun j => sub_eq_zero.mp (x j))
  have r := congrArg liftZ m
  simp only [liftZ,Polynomial.map_mul,Polynomial.map_C,Int.coe_castRingHom] at r
  have a0 : (w:ℚ) ≠ 0 := by exact_mod_cast nw
  have b0 : (z:ℚ) ≠ 0 := by exact_mod_cast nz
  unfold norm liftZ
  apply mul_right_cancel₀ (show C (w:ℚ) * C (z:ℚ) ≠ 0 by
    exact mul_ne_zero (C_ne_zero.mpr a0) (C_ne_zero.mpr b0))
  rw [mul_assoc,mul_assoc]
  rw [mul_left_comm (C ((z:ℚ)⁻¹)),← map_mul,inv_mul_cancel₀ b0,map_one,mul_one,
    ← mul_assoc (C ((w:ℚ)⁻¹)),← map_mul,inv_mul_cancel₀ a0,map_one,one_mul]
  exact (mul_comm _ _).trans (r.trans (mul_comm _ _))

#print axioms Pencil.nonzero
#print axioms form_mul
#print axioms Model.value
#print axioms Model.degree
#print axioms Model.unique
end
end SigmaSnipe

/- Small affine relations force coprimality on each short block even for primes congruent to one modulo three. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

def Rel (R : ℤ) (k : ℕ) (q r : ℤ) :=
  ∃ u v d : ℤ, u ≠ 0 ∧ d ≠ 0 ∧ Size R k u ∧ Size R k v ∧ Size R k d ∧ d*r = u*q+v

lemma Rel.same (p : 8 ≤ R) (q : ℤ) : Rel R 0 q q :=
  ⟨1,0,1,one_ne_zero,one_ne_zero,.one p,⟨p,by simp⟩,.one p,by ring⟩

lemma Rel.symm (p : Rel R k q r) : Rel R k r q := by
  obtain ⟨u,v,d,nu,nd,a,b,c,e⟩ := p
  exact ⟨d,-v,u,nd,nu,c,b.neg,a,by linarith⟩

lemma Rel.after (p : Rel R k q r) {e : Change} (g : Link e R r t) : Rel R (k+2) q t := by
  obtain ⟨u,v,d,nu,nd,a,b,c,x⟩ := p
  refine ⟨u*e.mul,v*e.mul+d*e.add,d*e.den,mul_ne_zero nu g.nm,mul_ne_zero nd g.nd,
    (a.mul g.sm).raise (by omega),?_,(c.mul g.sd).raise (by omega),?_⟩
  · simpa only [max_self] using (b.mul g.sm).add (c.mul g.sa)
  · linear_combination d*g.at_q+e.mul*x

lemma Rel.coprime (p : Rel R k q r) (a : Prime r) (b : R^(2*k+2) < r) :
    IsCoprime r (cycleZ q) := by
  obtain ⟨u,v,d,nu,nd,g,h,j,e⟩ := p
  rw [Int.isCoprime_iff_nat_coprime,(Int.prime_iff_natAbs_prime.mp a).coprime_iff_not_dvd]
  intro y
  have z : r ∣ cycleZ q := Int.natAbs_dvd_natAbs.mp y
  obtain ⟨w,hw⟩ := z
  have t : r ∣ v^2-u*v+u^2 := by
    refine ⟨u^2*w-d*(u*q+u-v),?_⟩
    unfold cycleZ at hw
    linear_combination u^2 * hw + (u*q+u-v)*e
  have c : Size R (2*k+2) (v^2-u*v+u^2) :=
    (((h.pow 2).sub (g.mul h)).add (g.pow 2)).raise (by omega)
  have m := Int.eq_zero_of_abs_lt_dvd t (c.bound.trans_lt b)
  nlinarith [sq_nonneg (2*v-u),sq_pos_of_ne_zero nu]

lemma Lines.gap (g : Lines R h E Y) (u : j+k ≤ h) :
    Rel R (2*k) (Y j) (Y (j+k)) := by
  induction k with
  | zero => rw [Nat.add_zero,mul_zero]; exact Rel.same g.big _
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (ih (by omega)).after (g.links (j+k) (by omega))

lemma Lines.coprime (g : Lines R h E Y) (m : ∀ i ≤ h, R^(cost h) < Y i)
    (p : ∀ i ≤ h, Prime (Y i)) (u : i ≤ h) (v : j ≤ h) : IsCoprime (Y i) (cycleZ (Y j)) := by
  have r : 1 ≤ R := by have := g.big; omega
  have h₂ : 2*h ≤ (2*h)*(2*h) := by
    rcases Nat.eq_zero_or_pos h with k|k
    · simp [k]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  rcases le_total j i with e|e
  · have a := g.gap (j:=j) (k:=i-j) (by omega)
    rw [Nat.add_sub_of_le e] at a
    exact a.coprime (p i u) ((pow_le_pow_right₀ r (by unfold cost; omega)).trans_lt (m i u))
  · have a := g.gap (j:=i) (k:=j-i) (by omega)
    rw [Nat.add_sub_of_le e] at a
    exact a.symm.coprime (p i u) ((pow_le_pow_right₀ r (by unfold cost; omega)).trans_lt (m i u))

#print axioms Rel.same
#print axioms Rel.symm
#print axioms Rel.after
#print axioms Rel.coprime
#print axioms Lines.gap
#print axioms Lines.coprime
end
end SigmaSnipe

/- Two adjacent cofactor polynomials can be read off from any enclosing window. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}

def Fits (e : Change) (U V : ℚ[X]) : Prop :=
  V.comp e.lin * e.lin^2 + 1 = (U+1)*(X^2+X+1)

lemma Pencil.fits (p : Pencil R h E Y z F) (g : Box R h E Y W) (i : Fin h) :
    Fits (E i) (norm (F i.castSucc) z) (norm (F i.succ) z) := by
  have w := p.defect g i
  unfold SigmaSnipe.defect at w
  have y : (z : ℚ) ≠ 0 := by exact_mod_cast p.nonzero g
  have r : C (z:ℚ) * C ((z:ℚ)⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel₀ y,map_one]
  unfold Fits norm
  rw [mul_comp,C_comp]
  linear_combination C ((z:ℚ)⁻¹) * w + (X^2+X)*r

lemma Pencil.model (p : Pencil R h E Y z F) (g : Box R h E Y W) (i : Fin (h+1)) :
    Model R h (Y i) (W i) (norm (F i) z) :=
  ⟨F i,z,p.nonzero g,p.den,p.coeff i,p.values g i,rfl⟩

lemma Box.pair (g : Box R h E Y W) (l : i < h) :
    ∃ U V, Model R h (Y i) (W i) U ∧ Model R h (Y (i+1)) (W (i+1)) V ∧ Fits (E i) U V := by
  obtain ⟨z,F,f⟩ := g.toLines.pencil
  let j : Fin h := ⟨i,l⟩
  exact ⟨_,_,f.model g j.castSucc,f.model g j.succ,f.fits g j⟩

structure Strip (R : ℤ) (h n : ℕ) (E : ℕ → Change) (Y W : ℕ → ℤ) : Prop where
  pos : 0 < h
  long : h ≤ n
  big : 8 ≤ R
  room : ((2*h+2:ℕ):ℤ) ≤ R
  high : ∀ i ≤ n, R^(cost h) < Y i
  size : ∀ i ≤ n, |W i| ≤ Y i ^ (2*h-1)
  links : ∀ i < n, Link (E i) R (Y i) (Y (i+1))
  rule : ∀ i < n, W (i+1)*Y (i+1)^2+1 = (W i+1)*cycleZ (Y i)
  prime : ∀ i ≤ n, Prime (Y i)

lemma Strip.window (g : Strip R h n E Y W) (e : j+h ≤ n) :
    Box R h (fun k => E (j+k)) (fun k => Y (j+k)) (fun k => W (j+k)) := by
  have f : Lines R h (fun k => E (j+k)) (fun k => Y (j+k)) :=
    ⟨g.big,g.room,fun i l => g.links (j+i) (by omega)⟩
  have u (i : ℕ) (l : i ≤ h) := g.high (j+i) (by omega)
  exact ⟨f,g.pos,u,g.size (j+0) (by omega),fun i l => g.rule (j+i) (by omega),
    fun i v k w => f.coprime u (fun s l => g.prime (j+s) (by omega)) (i:=i+1) (j:=k) v w.le⟩

lemma Strip.pair (g : Strip R h n E Y W) (l : i < n) :
    ∃ U V, Model R h (Y i) (W i) U ∧ Model R h (Y (i+1)) (W (i+1)) V ∧ Fits (E i) U V := by
  have e := g.long
  have y := g.pos
  let j := min i (n-h)
  have m := (g.window (j:=j) (by unfold j; omega)).pair (i:=i-j) (by unfold j; omega)
  rw [← Nat.add_assoc, show j+(i-j)=i by unfold j; omega] at m
  exact m

#print axioms Pencil.fits
#print axioms Pencil.model
#print axioms Box.pair
#print axioms Strip.window
#print axioms Strip.pair
end
end SigmaSnipe

/- Unique local charts glue to a single affine polynomial trajectory over the rationals. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
variable {R x y z t u v w q r a b c : ℤ} {h n k i j m l d D N : ℕ} {P Q : ℤ[X]}
variable {E : ℕ → Change} {Y W : ℕ → ℤ} {F : Fin (h+1) → VectorZ (2*h)}
open SigmaGlide (line phi)
variable {b₀ : ℕ → ℚ} {U V : ℚ[X]} {e : Change}

lemma Strip.glue (g : Strip R h n E Y W) :
    ∃ A : ℕ → ℚ[X], (∀ i ≤ n, Model R h (Y i) (W i) (A i)) ∧
      ∀ i < n, Fits (E i) (A i) (A (i+1)) := by
  have p (i : ℕ) : ∃ U, i ≤ n → Model R h (Y i) (W i) U := by
    by_cases u : i ≤ n
    · cases i with
      | zero =>
        obtain ⟨U,_,v,-⟩ := g.pair (i:=0) (g.pos.trans_le g.long)
        exact ⟨U,fun _ => v⟩
      | succ i =>
        obtain ⟨_,V,-,v,-⟩ := g.pair (i:=i) u
        exact ⟨V,fun _ => v⟩
    · exact ⟨0,fun l => (u l).elim⟩
  choose A a using p
  refine ⟨A,a,fun i l => ?_⟩
  obtain ⟨U,V,v,w,k⟩ := g.pair l
  have t : ((2*h:ℕ):ℤ) ≤ R := by have := g.room; omega
  rw [(a i l.le).unique v t (g.high _ l.le),(a (i+1) l).unique w t (g.high _ l)]
  exact k

lemma Link.trans (h : Link e R q r) (d : ℚ) :
    e.lin.comp (line q d) = line r (d*e.slope) := by
  have y : ((e.mul:ℚ) * q + e.add) * (e.den:ℚ)⁻¹ = r := by
    have m := h.point h.at_q
    simpa only [Change.lin,eval_mul,eval_add,eval_C,eval_X] using m
  simp only [Change.lin,line,mul_comp,add_comp,C_comp,X_comp,Change.slope]
  rw [← y]
  simp only [map_mul,map_add,div_eq_mul_inv]
  ring

lemma Link.slope (h : Link e R q r) : e.slope ≠ 0 :=
  div_ne_zero (by exact_mod_cast h.nm) (by exact_mod_cast h.nd)

def speed (E : ℕ → Change) (i : ℕ) : ℚ := ∏ j ∈ range i, (E j).slope

lemma Strip.speed_ne (g : Strip R h n E Y W) (l : i ≤ n) : speed E i ≠ 0 :=
  prod_ne_zero_iff.mpr fun j hj => (g.links j ((mem_range.mp hj).trans_le l)).slope

lemma Fits.follow (v : Fits e U V) (h : Link e R q r) (d : ℚ) :
    V.comp (line r (d*e.slope)) * (line r (d*e.slope))^2 + 1 =
      (U.comp (line q d)+1) * phi (line q d) := by
  unfold Fits at v
  have a := congrArg (fun P : ℚ[X] => P.comp (line q d)) v
  simpa only [phi,mul_comp,add_comp,pow_comp,X_comp,one_comp,comp_assoc,h.trans] using a

theorem Strip.lift (g : Strip R h n E Y W) :
    ∃ A : ℕ → ℚ[X], (A 0).natDegree ≤ 2*h-1 ∧
      (∀ i ≤ n, (A i).coeff 0 = W i) ∧
      ∀ i < n, A (i+1) * line (Y (i+1)) (speed E (i+1)) ^ 2 + 1 =
        (A i+1)*phi (line (Y i) (speed E i)) := by
  obtain ⟨B,b,c⟩ := g.glue
  refine ⟨fun i => (B i).comp (line (Y i) (speed E i)),?_,?_,?_⟩
  · rw [natDegree_comp,SigmaGlide.line_deg _ (g.speed_ne (Nat.zero_le _)),mul_one]
    exact (b _ (Nat.zero_le _)).degree
  · intro i hi
    rw [coeff_zero_eq_eval_zero,eval_comp]
    simpa [line] using (b i hi).value
  · intro i hi
    simpa only [speed,prod_range_succ] using (c i hi).follow (g.links i hi) (speed E i)

#print axioms Strip.glue
#print axioms Link.trans
#print axioms Link.slope
#print axioms Strip.speed_ne
#print axioms Fits.follow
#print axioms Strip.lift
end
end SigmaSnipe

/- A small affine link on every edge of an integer prime chain produces identities with one common rational parameter. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaGlide (line phi)
variable {h n i j k R N D : ℕ} {a q : ℕ → ℕ}

def Related (R q r : ℕ) : Prop :=
  ∃ u v d : ℤ, u ≠ 0 ∧ d ≠ 0 ∧ |u| ≤ R ∧ |v| ≤ R ∧ |d| ≤ R ∧ d*r = u*q+v

lemma Related.get (g : 8 ≤ R) (h : Related R i j) : ∃ e, Link e R i j := by
  obtain ⟨u,v,d,a,b,c,s,t,z⟩ := h
  have p : (8:ℤ) ≤ R := by omega
  exact ⟨⟨u,v,d⟩,⟨p,by simpa only [pow_one] using c⟩,
    ⟨p,by simpa only [pow_one] using s⟩,⟨p,by simpa only [pow_one] using t⟩,a,b,z⟩

theorem recover
    (hp : 0 < h) (hr : 8 ≤ R) (hk : 2*h+2 ≤ R) (hn : h ≤ n)
    (size : ∀ i ≤ n, (q i).Prime ∧ R^(cost h) < q i ∧ a i ≤ q i^(2*h-1))
    (step : ∀ i < n, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
    (aff : ∀ i < n, Related R (q i) (q (i+1))) :
    ∃ (A : ℕ → ℚ[X]) (b : ℕ → ℚ), (A 0).natDegree ≤ 2*h-1 ∧
      (∀ i ≤ n, b i ≠ 0 ∧ (A i).coeff 0 = a i) ∧
      ∀ i < n, A (i+1)*line (q (i+1)) (b (i+1))^2 + 1 =
        (A i+1)*phi (line (q i) (b i)) := by
  have s (i : ℕ) : ∃ e, i < n → Link e (R:ℤ) (q i) (q (i+1)) := by
    by_cases u : i < n
    · obtain ⟨e,t⟩ := (aff i u).get hr
      exact ⟨e,fun _ => t⟩
    · exact ⟨⟨0,0,0⟩,fun v => (u v).elim⟩
  choose E e using s
  have g : Strip R h n E (fun i => (q i:ℤ)) (fun i => (a i:ℤ)) := by
    refine ⟨hp,hn,by omega,by omega,?_,?_,e,?_,?_⟩
    · intro i hi
      exact_mod_cast (size i hi).2.1
    · intro i hi
      rw [Int.abs_natCast]
      exact_mod_cast (size i hi).2.2
    · intro i hi
      unfold cycleZ
      exact_mod_cast step i hi
    · intro i hi
      exact Nat.prime_iff_prime_int.mp (size i hi).1
  obtain ⟨A,v,w,g'⟩ := g.lift
  refine ⟨A,speed E,v,fun i hi => ⟨g.speed_ne hi,?_⟩,?_⟩
  · simpa only [Int.cast_natCast] using w _ hi
  · intro i hi
    simpa only [Int.cast_natCast] using g' i hi

theorem logarithmic
    (hp : 0 < h) (hr : 8 ≤ R) (hk : 2*h+2 ≤ R)
    (data : ∀ i ≤ n, (q i).Prime ∧ R^(cost h) < q i ∧ a i ≤ q i^(2*h-1) ∧
      (a i).Prime ∧ a i % 4 = 1 ∧ a i ≤ N ∧ q i ≤ N)
    (step : ∀ i < n, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
    (aff : ∀ i < n, Related R (q i) (q (i+1))) :
    n+1 ≤ max h (SigmaWing.rate (2*h+1) * (Nat.log 2 N + 2)) := by
  rcases lt_or_ge n h with y|y
  · exact Nat.le_trans y (le_max_left _ _)
  obtain ⟨A,b,d,v,w⟩ := recover hp hr hk y (fun i hi =>
    ⟨(data i hi).1,(data i hi).2.1,(data i hi).2.2.1⟩) step aff
  apply le_max_of_le_right
  apply SigmaWing.logarithmic (A:=A) (b:=b) (q:=q) (a:=a) (by omega) _ w
  intro i u
  have hi : i ≤ n := Nat.le_of_lt_succ u
  obtain ⟨p,l,-,z,r,s,t⟩ := data i hi
  have e : R ≤ R^(cost h) := le_self_pow₀ (by omega) (by unfold cost;omega)
  exact ⟨(v i hi).2,z,p,r,by omega,(v i hi).1,s,t⟩

#print axioms Related.get
#print axioms recover
#print axioms logarithmic
end
end SigmaSnipe

/- In a polynomial size box some early edge has no small affine relation, even with varying coefficients. -/

namespace SigmaSnipe
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaGlide (line phi)
variable {h n i j k R N D : ℕ} {a q : ℕ → ℕ}

def span (h N : ℕ) := max h (SigmaWing.rate (2*h+1) *
  ((Nat.log 2 N + 1)*(2*h-1)+2))

lemma bit_upper (N D : ℕ) :
    Nat.log 2 (N^D) ≤ (Nat.log 2 N + 1)*D := by
  have u := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (b:=2) (by decide) N).le D
  rw [← pow_mul] at u
  exact (Nat.log_mono_right (b:=2) u).trans_eq (Nat.log_pow (by decide) _)

theorem escape (hp : 0 < h) (hr : 8 ≤ R) (hk : 2*h+2 ≤ R) (hz : R^(cost h) ≤ N)
    (data : ∀ i ≤ n, (q i).Prime ∧ N < q i ∧ (a i).Prime ∧ a i % 4 = 1 ∧
      a i ≤ N^(2*h-1) ∧ q i ≤ N^(2*h-1))
    (step : ∀ i < n, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
    (l : span h N ≤ n) :
    ∃ i < span h N, ¬Related R (q i) (q (i+1)) := by
  by_contra! all
  have w := logarithmic (n:=span h N) (N:=N^(2*h-1)) hp hr hk (fun i hi => by
    obtain ⟨p,v,u,s,x,y⟩ := data i (hi.trans l)
    exact ⟨p,hz.trans_lt v,x.trans (Nat.pow_le_pow_left v.le _),u,s,x,y⟩)
    (fun i hi => step i (hi.trans_le l)) all
  have t : span h N + 1 ≤ span h N :=
    w.trans (max_le_max_left h (Nat.mul_le_mul_left _ (Nat.add_le_add_right (bit_upper _ _) 2)))
  omega

set_option exponentiation.threshold 900 in
theorem quintic (hr : 8 ≤ R) (hz : R^896 ≤ N)
    (data : ∀ i ≤ n, (q i).Prime ∧ N < q i ∧ (a i).Prime ∧ a i % 4 = 1 ∧
      a i*q i^2 ≤ N^5)
    (step : ∀ i < n, a (i+1)*q (i+1)^2+1 = (a i+1)*(q i^2+q i+1))
    (l : span 2 N ≤ n) :
    ∃ i < span 2 N, ¬Related R (q i) (q (i+1)) := by
  apply escape (by decide) hr (by omega) hz _ step l
  have g : 0 < N := (pow_pos (by omega : 0 < R) 896).trans_le hz
  intro i hi
  obtain ⟨p,v,u,s,x⟩ := data i hi
  refine ⟨p,v,u,s,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos g 2)
    apply (Nat.mul_le_mul_left (a i) (Nat.pow_le_pow_left v.le 2)).trans
    rw [← pow_add]
    exact x
  · have y := (Nat.le_mul_of_pos_left (q i^2) u.pos).trans x
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul]
    exact y.trans (pow_le_pow_right₀ g (by decide))

#print axioms bit_upper
#print axioms escape
#print axioms quintic
end
end SigmaSnipe
