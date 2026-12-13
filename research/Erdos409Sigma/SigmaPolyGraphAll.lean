import SigmaDriftAll

/-! Remainders modulo the third cyclotomic polynomial over the integers. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def phi : ℤ[X] := X^2 + X + 1

lemma phi_deg : phi.natDegree = 2 := by
  unfold phi
  rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
    simp

lemma reduce (F : ℤ[X]) :
    ∃ W : ℤ[X], ∃ x y : ℤ, F = phi*W + C x*X + C y := by
  induction F using Polynomial.induction_on with
  | C c => exact ⟨0,0,c,by simp⟩
  | add F G i j =>
    obtain ⟨W,x,y,e⟩ := i
    obtain ⟨V,u,v,f⟩ := j
    refine ⟨W+V,x+u,y+v,?_⟩
    rw [e,f,map_add,map_add]
    ring
  | monomial n c i =>
    obtain ⟨W,x,y,e⟩ := i
    refine ⟨W*X+C x,y-x,-x,?_⟩
    rw [pow_succ, ← mul_assoc, e, map_sub, map_neg]
    unfold phi
    ring

lemma independent (W : ℤ[X]) (e : C x*X + C y = phi*W) : x = 0 ∧ y = 0 := by
  have w : W = 0 := by
    by_contra o
    have z : phi ≠ 0 := by
      intro l
      have h := phi_deg
      simp [l] at h
    have b : (C x*X + C y).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by simp)) (by simp)
    rw [e,natDegree_mul z o,phi_deg] at b
    omega
  rw [w,mul_zero] at e
  have u := congrArg (fun p => coeff p 1) e
  have v := congrArg (fun p => coeff p 0) e
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at u v
  norm_num at u v
  exact ⟨u,v⟩

#print axioms phi_deg
#print axioms reduce
#print axioms independent
end
end SigmaPolyGraph

/-! The only units among linear remainders have Eisenstein norm one. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma norm_unit (e : x*v+y*u-x*u=0) (f : y*v-x*u+1=0) :
    x^2-x*y+y^2=1 := by
  have j : (x^2-x*y+y^2)*(u^2-u*v+v^2) = 1 := by
    calc
      _ = (x*v+y*u-x*u)^2-(x*v+y*u-x*u)*(y*v-x*u)+(y*v-x*u)^2 := by ring
      _ = 1 := by rw [e,show y*v-x*u = -1 by omega]; norm_num
  have b : 0 ≤ x^2-x*y+y^2 := by nlinarith [sq_nonneg (x-y)]
  have c : 0 ≤ u^2-u*v+v^2 := by nlinarith [sq_nonneg (u-v)]
  have d : u^2-u*v+v^2 ≠ 0 := by intro h;rw [h,mul_zero] at j;omega
  have r : x^2-x*y+y^2 ≠ 0 := by intro h;rw [h,zero_mul] at j;omega
  nlinarith [mul_nonneg b (show 0 ≤ u^2-u*v+v^2-1 by omega)]

theorem unit (e : phi ∣ G*H+1) :
    ∃ W : ℤ[X], ∃ x y : ℤ, G = phi*W + C x*X + C y ∧ x^2-x*y+y^2=1 := by
  obtain ⟨W,x,y,p⟩ := reduce G
  obtain ⟨V,u,v,r⟩ := reduce H
  obtain ⟨T,j⟩ := e
  refine ⟨W,x,y,p,?_⟩
  have g : C (x*v+y*u-x*u)*X+C (y*v-x*u+1) =
      phi*(T-W*H-(C x*X+C y)*V-C x*C u) := by
    rw [p,r] at j
    rw [r]
    simp only [map_add,map_sub,map_mul,map_one]
    unfold phi at *
    linear_combination j
  exact norm_unit (independent _ g).1 (independent _ g).2

lemma unit_abs (e : x^2-x*y+y^2=1) (t : ℤ) :
    |x*t+y|=1 ∨ |x*t+y|=|t| ∨ |x*t+y|=|t+1| := by
  have a : x^2 ≤ 1 := by
    have : 3*x^2 ≤ 4 := by nlinarith [sq_nonneg (2*y-x)]
    omega
  have b : y^2 ≤ 1 := by
    have : 3*y^2 ≤ 4 := by nlinarith [sq_nonneg (2*x-y)]
    omega
  have l : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith
  have h : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith
  obtain ⟨l₁,l₂⟩ := l
  obtain ⟨h₁,h₂⟩ := h
  interval_cases x <;> interval_cases y <;> norm_num at e <;> norm_num
  rw [show -t + -1 = -(t+1) by ring,abs_neg]
  tauto

#print axioms norm_unit
#print axioms unit
#print axioms unit_abs
end
end SigmaPolyGraph

/-! No integral polynomial divisor can take the value of the next square base up to sign. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma changed (e : Step N q a r b) (n : 2 ≤ N) : r ≠ q ∧ r ≠ q+1 := by
  have l := e.src.lq
  have p := e.dst.lq
  constructor
  · rintro rfl
    have j := e.eq
    unfold SigmaThreeMin.phi at j
    have u : r ∣ a := ⟨b*r-(a+1)*(r+1),by
      rw [Nat.mul_sub]
      have k : b*r*r=a+(a+1)*(r+1)*r := by nlinarith
      rw [Nat.mul_left_comm,← mul_assoc,k,mul_comm r ((a+1)*(r+1)),Nat.add_sub_cancel]⟩
    have f := (Nat.prime_dvd_prime_iff_eq e.src.qp e.src.ap).mp u
    subst a
    have w : b*r = r^2+2*r+2 := by
      apply Nat.eq_of_mul_eq_mul_left e.src.qp.pos
      nlinarith
    have d : r ∣ 2 := by
      have v : r ∣ r^2+2*r+2 := w ▸ dvd_mul_left _ _
      exact (Nat.dvd_add_right (dvd_add (dvd_pow_self _ (by decide : 2≠0))
        (dvd_mul_left r 2))).mp v
    have := Nat.le_of_dvd (by decide : 0 < 2) d
    omega
  · obtain ⟨i,u⟩ := e.dst.qp.odd_of_ne_two (by omega)
    obtain ⟨j,v⟩ := e.src.qp.odd_of_ne_two (by omega)
    omega

lemma exclude (e : Step N q a r b) (n : 2 ≤ N) (f : phi ∣ G*H+1) :
    (G.eval (q:ℤ)).natAbs ≠ r := by
  obtain ⟨W,x,y,j,k⟩ := unit f
  intro o
  have u : |G.eval (q:ℤ)| = (r:ℤ) := by rw [← Int.natCast_natAbs,o]
  have c := unit_abs k q
  rw [abs_of_nonneg (Int.natCast_nonneg q),abs_of_nonneg (show (0:ℤ) ≤ q+1 by omega)] at c
  have v : |x*(q:ℤ)+y| ≤ q+1 := by rcases c with h|h|h <;> omega
  have p : (r:ℤ) < (q:ℤ)^2 := by
    exact_mod_cast lt_of_le_of_lt e.dst.base (Nat.pow_lt_pow_left e.src.lq (by decide))
  have z : W.eval (q:ℤ) = 0 := by
    have d : G.eval (q:ℤ) = ((q:ℤ)^2+q+1)*W.eval (q:ℤ)+(x*q+y) := by
      rw [j];simp only [phi,eval_add,eval_mul,eval_C,eval_X,eval_pow,eval_one];ring
    have a := (abs_le.mp v)
    have b := abs_le.mp u.le
    have t : (0:ℤ) ≤ (q:ℤ)^2+q+1 := by positivity
    by_contra h
    rcases lt_or_gt_of_ne h with m|m
    · nlinarith [mul_le_mul_of_nonneg_left (show W.eval (q:ℤ) ≤ -1 by omega) t]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ W.eval (q:ℤ) by omega) t]
  rw [j,eval_add,eval_add,eval_mul,z,mul_zero,zero_add,eval_mul,eval_C,eval_C,eval_X] at u
  obtain ⟨h,i⟩ := changed e n
  have l := e.dst.lq
  rcases c with w|w|w <;> omega

#print axioms changed
#print axioms exclude
end
end SigmaPolyGraph

/-! For a marked input the entire square is carried by a single nonconstant irreducible polynomial factor. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma shared {X Y : ℕ} (p : b.Prime) (e : X*Y=b*r^2)
    (h : r∣X) (k : r∣Y) (l : 0 < r) : X=r ∨ Y=r := by
  obtain ⟨x,u⟩ := h
  obtain ⟨y,v⟩ := k
  have g : x*y=b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos l 2)
    rw [u,v] at e
    linear_combination e
  by_cases w : x=1
  · left;simpa [w] using u
  have z : b=x := (p.dvd_iff_eq w).mp ⟨y,g.symm⟩
  rw [← z] at g
  have f : y=1 := Nat.eq_of_mul_eq_mul_left p.pos (by simpa using g)
  right;simpa [f] using v

lemma full (e : Step N q a r b) (n : 2 ≤ N) (j : phi ∣ F+1)
    (z : (F.eval (q:ℤ)).natAbs=b*r^2) (w : G ∣ F) (l : r ∣ (G.eval (q:ℤ)).natAbs) :
    r^2 ∣ (G.eval (q:ℤ)).natAbs := by
  obtain ⟨H,u⟩ := w
  rw [u,eval_mul,Int.natAbs_mul] at z
  rw [u] at j
  have c : r.Coprime (H.eval (q:ℤ)).natAbs := by
    by_contra h
    obtain h|h := shared e.dst.ap z l (mt e.dst.qp.coprime_iff_not_dvd.mpr h |> not_not.mp)
      e.dst.qp.pos
    · exact exclude e n j h
    rw [mul_comm] at j
    exact exclude e n j h
  apply (c.pow_left 2).dvd_of_dvd_mul_right
  rw [z]
  exact dvd_mul_left _ _

lemma positive (j : phi ∣ F+1) (w : G ∣ F) (h : Irreducible G) :
    0 < G.natDegree := by
  by_contra! o
  obtain ⟨H,d⟩ := w
  rw [d] at j
  obtain ⟨W,x,y,u,z⟩ := unit j
  have w : G=C (G.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
  have l : C (-x)*X+C (G.coeff 0-y) = phi*W := by
    rw [map_neg,map_sub]
    linear_combination u - w
  obtain ⟨a,b⟩ := independent _ l
  rw [show x=0 by omega,← sub_eq_zero.mp b] at z
  apply h.not_isUnit
  rw [w,isUnit_C]
  exact isUnit_of_dvd_one ⟨G.coeff 0,by nlinarith⟩

lemma pick (F : ℤ[X]) (p : r.Prime) (f : F≠0)
    (u : r ∣ (F.eval (q:ℤ)).natAbs) :
    ∃ G : ℤ[X], Irreducible G ∧ G ∣ F ∧ r ∣ (G.eval (q:ℤ)).natAbs := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (f rfl).elim
  | unit V h =>
    have c := Int.isUnit_iff_natAbs_eq.mp (h.map (evalRingHom (q:ℤ)))
    change (V.eval (q:ℤ)).natAbs=1 at c
    rw [c] at u
    exact (p.ne_one (Nat.dvd_one.mp u)).elim
  | mul V W v w ih =>
    rw [eval_mul, Int.natAbs_mul] at u
    obtain a|a := p.dvd_mul.mp u
    · exact ⟨W,w,dvd_mul_right _ _,a⟩
    obtain ⟨G,g,i,k⟩ := ih v a
    exact ⟨G,g,i.trans (dvd_mul_left _ _),k⟩

#print axioms shared
#print axioms full
#print axioms positive
#print axioms pick
end
end SigmaPolyGraph

/-! Eliminating the leading term without division keeps the coefficient height under polynomial control. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def Small (B : ℕ) (F : ℤ[X]) := ∀ i, (F.coeff i).natAbs ≤ B

lemma Small.up (e : Small N F) (p : N ≤ M) : Small M F := fun i => (e i).trans p

lemma Small.lead (e : Small N F) : F.leadingCoeff.natAbs ≤ N := e _

lemma Small.smul (e : Small N F) (p : x.natAbs ≤ M) :
    Small (M*N) (C x*F) := by
  intro i
  rw [coeff_C_mul,Int.natAbs_mul]
  exact Nat.mul_le_mul p (e i)

lemma Small.shift (e : Small N F) (h : ℕ) : Small N (F*X^h) := by
  intro i
  rw [coeff_mul_X_pow']
  split
  · apply e
  simp

lemma Small.sub (e : Small N F) (p : Small M G) : Small (N+M) (F-G) := by
  intro i
  rw [coeff_sub]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (e i) (p i))

lemma Small.deriv (e : Small N F) (l : F.natDegree ≤ d) :
    Small (N*d) (derivative F) := by
  intro i
  rw [coeff_derivative,← Nat.cast_add_one,Int.natAbs_mul,Int.natAbs_natCast]
  by_cases w : i+1 ≤ d
  · exact Nat.mul_le_mul (e _) w
  rw [coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < i+1)]
  simp

def cut (F G : ℤ[X]) :=
  C G.leadingCoeff*F-C F.leadingCoeff*G*X^(F.natDegree-G.natDegree)

lemma cut_small (p : 2 ≤ N) (e : Small N F) (f : Small N G) : Small (N^3) (cut F G) := by
  apply ((e.smul f.lead).sub ((f.smul e.lead).shift _)).up
  nlinarith [Nat.mul_le_mul_right (N*N) p]

lemma cut_drop (e : F≠0) (f : G≠0) (l : G.natDegree ≤ F.natDegree)
    (z : cut F G ≠ 0) : (cut F G).natDegree < F.natDegree := by
  have a := leadingCoeff_ne_zero.mpr e
  have b := leadingCoeff_ne_zero.mpr f
  let U := C G.leadingCoeff*F
  let V := C F.leadingCoeff*G*X^(F.natDegree-G.natDegree)
  have d : U ≠ 0 := mul_ne_zero (C_ne_zero.mpr b) e
  have y : C F.leadingCoeff*G ≠ 0 := mul_ne_zero (C_ne_zero.mpr a) f
  have t : V ≠ 0 := mul_ne_zero y (pow_ne_zero _ X_ne_zero)
  have s : U.natDegree = F.natDegree := natDegree_C_mul b
  have w : V.natDegree = F.natDegree := by
    unfold V
    rw [natDegree_mul y (pow_ne_zero _ X_ne_zero),natDegree_C_mul a,natDegree_X_pow]
    omega
  have g : U.degree = V.degree := by
    rw [degree_eq_natDegree d,degree_eq_natDegree t,s,w]
  have h : U.leadingCoeff = V.leadingCoeff := by
    simp only [U,V,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
    exact mul_comm _ _
  exact (natDegree_lt_natDegree z (degree_sub_lt_left g d h)).trans_eq s

lemma cut_dvd (e : x∣F.eval y) (f : x∣G.eval y) : x∣(cut F G).eval y := by
  simp only [cut,eval_sub,eval_mul]
  exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right f _) _)

#print axioms Small.deriv
#print axioms cut_small
#print axioms cut_drop
#print axioms cut_dvd
end
end SigmaPolyGraph

/-! No nonconstant irreducible factor is shared by the two members of a pseudo-remainder step. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def Separate (F G : ℤ[X]) :=
  ∀ H : ℤ[X], Irreducible H → H ∣ F → H ∣ G → H.natDegree = 0

lemma Separate.swap (h : Separate F G) : Separate G F :=
  fun H p a b => h H p b a

lemma derivative_separate (e : Irreducible G) (l : 0 < G.natDegree) :
    Separate G (derivative G) := by
  intro H i a b
  have v := (i.dvd_symm e a).trans b
  have z := natDegree_le_of_dvd v (mt derivative_eq_zero.mp l.ne')
  exact (not_lt_of_ge z (natDegree_derivative_lt l.ne')).elim

lemma nonconstant (F : ℤ[X]) (p : 0 < F.natDegree) :
    ∃ G : ℤ[X], Irreducible G ∧ G ∣ F ∧ 0 < G.natDegree := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => simp at p
  | unit _ l => simp [natDegree_eq_zero_of_isUnit l] at p
  | mul G H g h ih =>
    rw [natDegree_mul h.ne_zero g] at p
    by_cases m : 0 < H.natDegree
    · exact ⟨H,h,dvd_mul_right _ _,m⟩
    obtain ⟨T,i,v,w⟩ := ih (by omega)
    exact ⟨T,i,v.trans (dvd_mul_left _ _),w⟩

lemma Separate.left (h : Separate F G) (l : 0 < G.natDegree) : F ≠ 0 := by
  intro z
  obtain ⟨H,p,b,t⟩ := nonconstant G l
  exact t.ne' (h H p (z.symm ▸ dvd_zero H) b)

lemma Separate.step (h : Separate F G) (g : G≠0) : Separate (cut F G) G := by
  intro H i a b
  have t : H ∣ C G.leadingCoeff*F := by
    have d : H ∣ C F.leadingCoeff*G*X^(F.natDegree-G.natDegree) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right b _) _
    exact (dvd_sub_left d).mp a
  obtain r|r := i.prime.dvd_or_dvd t
  · have w := natDegree_le_of_dvd r (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr g))
    simpa using w
  exact h H i r b

#print axioms derivative_separate
#print axioms nonconstant
#print axioms Separate.left
#print axioms Separate.step
end
end SigmaPolyGraph

/-! A single bounded nonzero integer captures every prime at every simultaneous root. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def Captures (F G : ℤ[X]) (m : ℤ) :=
  ∀ x y : ℤ, x ∣ F.eval y → x ∣ G.eval y → x ∣ m

lemma Captures.flip {m : ℤ} (e : Captures F G m) : Captures G F m :=
  fun x y a b => e x y b a

lemma eliminate (d : ℕ) (p : 2 ≤ N) (e : Small N F) (f : Small N G)
    (u : F≠0) (v : G≠0) (j : Separate F G) (l : F.natDegree+G.natDegree ≤ d) :
    ∃ m : ℤ, m ≠ 0 ∧ m.natAbs ≤ N^(3^d) ∧ Captures F G m := by
  induction d using Nat.strong_induction_on generalizing F G N with
  | h d ih =>
    wlog r : G.natDegree ≤ F.natDegree generalizing F G
    · obtain ⟨m,y,s,b⟩ := this f e v u j.swap (by omega) (by omega)
      exact ⟨m,y,s,b.flip⟩
    by_cases t : G.natDegree = 0
    · refine ⟨G.leadingCoeff,leadingCoeff_ne_zero.mpr v,?_,?_⟩
      · exact f.lead.trans (Nat.le_self_pow (by positivity) _)
      intro x y _ b
      have a : G = C G.leadingCoeff := by
        rw [← coeff_natDegree,t]
        exact eq_C_of_natDegree_eq_zero t
      rwa [a,eval_C] at b
    have c := j.step v
    have nz := c.left (Nat.pos_of_ne_zero t)
    have a := cut_drop u v r nz
    have z : 0 < d := by omega
    have q : 2 ≤ N^3 := p.trans (Nat.le_self_pow (by decide) _)
    obtain ⟨m,y,s,b⟩ := ih (d-1) (by omega) q (cut_small p e f)
      (f.up (Nat.le_self_pow (by decide) _)) nz v c (by omega)
    refine ⟨m,y,?_,fun x y a b' => b x y (cut_dvd a b') b'⟩
    rwa [← pow_mul,← pow_succ',Nat.sub_add_cancel z] at s

def cost (d h : ℕ) := (h+1)*3^(d+d)

lemma discriminant (n : 2 ≤ N) (m : d ≤ N) (e : Small (N^h) F) (i : Irreducible F)
    (p : 0 < F.natDegree) (l : F.natDegree ≤ d) :
    ∃ z : ℤ, z ≠ 0 ∧ z.natAbs ≤ N^cost d h ∧ Captures F (derivative F) z := by
  have e' := e.deriv l
  have t := natDegree_derivative_lt p.ne'
  have w : 2 ≤ N^(h+1) := n.trans (Nat.le_self_pow (by omega) _)
  have j : N^h*d ≤ N^(h+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ m
  obtain ⟨x,v,z,c⟩ := eliminate (d+d) w
    (e.up (Nat.pow_le_pow_right (by omega) (by omega))) (e'.up j) i.ne_zero
    (mt derivative_eq_zero.mp p.ne') (derivative_separate i p) (by omega)
  exact ⟨x,v,by rwa [← pow_mul] at z,c⟩

#print axioms eliminate
#print axioms discriminant
end
end SigmaPolyGraph

/-! A bounded list of primes controls the inputs that are critical modulo the chosen large prime. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

lemma survives (j : phi ∣ F+1) (w : G ∣ F) (p : r.Prime) :
    G.map (Int.castRingHom (ZMod r)) ≠ 0 := by
  let _ : Fact r.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod r)
  intro z
  have u := Polynomial.map_dvd f j
  have v := Polynomial.map_dvd f w
  change G.map f = 0 at z
  rw [z,zero_dvd_iff] at v
  rw [Polynomial.map_add,v,zero_add,Polynomial.map_one] at u
  have g := natDegree_le_of_dvd u one_ne_zero
  have t : (phi.map f).natDegree = 2 := by
    simp only [phi,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one]
    rw [natDegree_add_eq_left_of_natDegree_lt,natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
    · rw [natDegree_add_eq_left_of_natDegree_lt (by simp)]
      simp
  simp [t] at g

lemma roots_window (j : phi ∣ F+1) (w : G ∣ F) (p : r.Prime) (l : N < r)
    (s : ∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ r ∣ (G.eval (i:ℤ)).natAbs) :
    S.card ≤ G.natDegree := by
  let _ : Fact r.Prime := ⟨p⟩
  let f := Int.castRingHom (ZMod r)
  apply le_trans _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' (G.map f)).trans natDegree_map_le))
  apply card_le_card_of_injOn (fun i : ℕ => (i:ZMod r))
  · intro i h
    have a : f (G.eval (i:ℤ))=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr (s i h).2.2)
    rw [Finset.mem_coe,Multiset.mem_toFinset,mem_roots (survives j w p)]
    unfold Polynomial.IsRoot
    rw [eval_map]
    simpa [f] using (eval₂_at_apply (p:=G) f (i:ℤ)).trans a
  intro i h m k v
  obtain ⟨a,b,_⟩ := s i h
  obtain ⟨c,d,_⟩ := s m k
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp v).eq_of_abs_lt (abs_lt.mpr (by omega))

def Critical (N i : ℕ) (G : ℤ[X]) := ∃ r : ℕ, r.Prime ∧ N < r ∧
    r ∣ (G.eval (i:ℤ)).natAbs ∧ r ∣ ((derivative G).eval (i:ℤ)).natAbs

lemma critical_bound (n : 2 ≤ N) (m : d ≤ N) (e : Small (N^h) G)
    (g : Irreducible G) (l : G.natDegree ≤ d) (j : phi ∣ F+1) (w : G ∣ F)
    (s : ∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ Critical N i G) :
    S.card ≤ cost d h*d := by
  obtain ⟨z,u,a,b⟩ := discriminant n m e g (positive j w g) l
  let R := z.natAbs.primeFactors.filter (N < ·)
  have c : R.card ≤ cost d h := SigmaSkew.large_factors n (Int.natAbs_pos.mpr u) a
  let U (r : ℕ) := S.filter (fun i : ℕ => r ∣ (G.eval (i:ℤ)).natAbs)
  have v : S ⊆ R.biUnion U := by
    intro i k
    obtain ⟨_,_,r,p,t,x,y⟩ := s i k
    have h := Int.natCast_dvd.mp (b _ _ (Int.natCast_dvd.mpr x) (Int.natCast_dvd.mpr y))
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨p,h,Int.natAbs_ne_zero.mpr u⟩,t⟩,mem_filter.mpr ⟨k,x⟩⟩
  refine (card_le_card v).trans ((card_biUnion_le_card_mul _ _ d ?_).trans
    (Nat.mul_le_mul_right d c))
  intro r k
  obtain ⟨p,t'⟩ := mem_filter.mp k
  apply le_trans _ l
  apply roots_window j w (Nat.mem_primeFactors.mp p).1 t' (t:=t)
  intro i h'
  obtain ⟨v,z⟩ := mem_filter.mp h'
  exact ⟨(s i v).1,(s i v).2.1,z⟩

#print axioms survives
#print axioms roots_window
#print axioms critical_bound
end
end SigmaPolyGraph

/-! One multivariate polynomial suffices for every univariate polynomial of the prescribed degree. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

abbrev Tag (d : ℕ) := Fin (d+1) × Bool

def template (d : ℕ) : MvPolynomial (Option (Tag d)) ℤ :=
  ∑ j : Fin (d+1), (MvPolynomial.X (some (j,true))-MvPolynomial.X (some (j,false))) *
    MvPolynomial.X none^j.val

def params (d : ℕ) (G : ℤ[X]) (j : Tag d) : ℕ := SigmaSkew.signs (G.coeff j.1.val) j.2

open SigmaSieve

lemma decode (l : G.natDegree ≤ d) (i : ℕ) :
    val (template d) (params d G) i=G.eval (i:ℤ) ∧
    val (diff (template d)) (params d G) i=(derivative G).eval (i:ℤ) := by
  have a (j : Fin (d+1)) : (params d G (j,true):ℤ)-params d G (j,false)=G.coeff j.val := by
    simp [params,SigmaSkew.signs]
  have h : G = ∑ j : Fin (d+1), C (G.coeff j.val)*X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (G.coeff j)*X^j)]
    exact G.as_sum_range_C_mul_X_pow' (by omega)
  constructor
  · conv_rhs => rw [h,eval_finsetSum]
    simp [SigmaSieve.val,template,arg,a]
  conv_rhs => rw [h,derivative_sum,eval_finsetSum]
  simp [SigmaSieve.val,diff,template,arg,a,derivative_X_pow]

lemma param_bounds (d : ℕ) (n : 2 ≤ N) (e : Small (N^k) G) :
    (∀ j, 0 < params d G j) ∧ (∀ j, params d G j ≤ N^(k+1)) := by
  constructor
  · intro j
    unfold params SigmaSkew.signs
    split <;> omega
  intro j
  have p : 0 < N^k := by positivity
  have v : N^k*2 ≤ N^(k+1) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ n
  have r := e j.1.val
  unfold params SigmaSkew.signs
  split <;> omega

def Mark (G : ℤ[X]) (N i : ℕ) :=
  G.eval (i:ℤ) ≠ 0 ∧ ∃ r : ℕ, r.Prime ∧ N < r ∧ r^2 ∣ (G.eval (i:ℤ)).natAbs

lemma clean (l : G.natDegree ≤ d) (p : Mark G N i) (s : ¬ Critical N i G) :
    simple (template d) (params d G) N i := by
  obtain ⟨u,r,l',t,w⟩ := p
  unfold simple
  rw [(decode l i).1,(decode l i).2]
  exact ⟨u,r,l',t,w,fun z => s ⟨r,l',t,dvd_trans (dvd_pow_self _ (by decide : 2≠0)) w,z⟩⟩

#print axioms decode
#print axioms param_bounds
#print axioms clean
end
end SigmaPolyGraph

/-! The polynomial sieve, with its derivative exceptions counted, on a single irreducible factor. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def One (N d k h : ℕ) :=
  ∀ F G : ℤ[X], phi ∣ F+1 → G ∣ F → Irreducible G → G.natDegree ≤ d →
    Small (N^k) G → ∀ t : ℕ, ∀ S : Finset ℕ,
    (∀ i ∈ S, t ≤ i ∧ i ≤ t+N ∧ 0 < i ∧ i ≤ N^2 ∧ Mark G N i) → S.card^h ≤ N

theorem one (d k h : ℕ) (ph : 0 < h) : ∃ L : ℕ, ∀ N ≥ L, One N d k h := by
  obtain ⟨T,v⟩ := SigmaSieve.sieve (template d) (k+2) (2*h) (by positivity)
  refine ⟨max (max T (max 2 d)) (max ((cost d k*d)^(2*h)) (2^(2*h))),?_⟩
  intro N u F G j w g l e t S s
  simp only [ge_iff_le,max_le_iff] at u
  obtain ⟨⟨a,n,m⟩,b,c⟩ := u
  rw [←card_filter_add_card_filter_not (fun i => Critical N i G)]
  apply SigmaProgression.add_small _ _ c
  · refine (Nat.pow_le_pow_left (critical_bound n m e g l j w (t:=t) ?_) _).trans b
    intro i k'
    obtain ⟨f,r⟩ := mem_filter.mp k'
    exact ⟨(s _ f).1,(s _ f).2.1,r⟩
  obtain ⟨o,x⟩ := param_bounds d n e
  refine v N a (params d G) o (fun j => (x j).trans (Nat.pow_le_pow_right
    (by omega) (by omega))) t _ ?_
  intro i w'
  obtain ⟨f,z⟩ := mem_filter.mp w'
  obtain ⟨a,b,p,y,q⟩ := s i f
  exact ⟨a,b,p,y.trans (Nat.pow_le_pow_right (by omega) (by omega)),clean l q z⟩

#print axioms one
end
end SigmaPolyGraph

/-! Integral divided differences give both a degree drop and a coefficient bound on reconstructing the next polynomial. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def join (q : ℕ) (x : ℤ) (G : ℤ[X]) := C x+(X-C (q:ℤ))*G

lemma split (F : ℤ[X]) (q : ℕ) : ∃ G : ℤ[X], F = join q (F.eval (q:ℤ)) G := by
  obtain ⟨G,u⟩ := X_sub_C_dvd_sub_C_eval (p:=F) (a:=(q:ℤ))
  exact ⟨G,by unfold join;linear_combination u⟩

lemma join_eval : (join q x G).eval y = x+(y-q)*G.eval y := by simp [join]

lemma join_deg (l : G.natDegree ≤ d) : (join q x G).natDegree ≤ d+1 := by
  unfold join
  apply natDegree_add_le_of_degree_le (by simp)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_X_sub_C]
  omega

lemma split_deg (u : F = join q x G) (v : F.natDegree ≤ d+1) : G.natDegree ≤ d := by
  by_cases z : G=0
  · simp [z]
  have w : F-C x=(X-C (q:ℤ))*G := by rw [u,join];ring
  have r := natDegree_sub_le F (C x)
  rw [w,natDegree_mul (X_sub_C_ne_zero _) z,natDegree_X_sub_C,natDegree_C] at r
  omega

lemma split_bound (u : F = join q x G) (l : x.natAbs ≤ M)
    (v : (F.eval (i:ℤ)).natAbs ≤ M) :
    ((i:ℤ)-q).natAbs*(G.eval (i:ℤ)).natAbs ≤ M+M := by
  have g : ((i:ℤ)-q)*G.eval (i:ℤ)=F.eval (i:ℤ)-x := by rw [u,join_eval];ring
  rw [← Int.natAbs_mul,g]
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add v l)

lemma Small.add (a : Small N F) (b : Small M G) : Small (N+M) (F+G) := by
  intro i
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (a i) (b i))

lemma small_C (a : x.natAbs ≤ N) : Small N (C x) := by
  intro i
  rw [coeff_C]
  split
  · exact a
  simp

lemma rebuild (n : 2 ≤ N) (b : q ≤ N^2) (a : x.natAbs ≤ M) (g : Small M G) :
    Small (M*N^4) (join q x G) := by
  have w : Small M (G*X) := by simpa using g.shift 1
  have k : (q:ℤ).natAbs ≤ N^2 := by simpa
  rw [show join q x G=C x+(G*X-C (q:ℤ)*G) by unfold join;ring]
  apply ((small_C a).add (w.sub (g.smul k))).up
  rw [show M+(M+N^2*M)=M*(2+N^2) by ring]
  apply Nat.mul_le_mul_left
  nlinarith [show 4 ≤ N^2 by nlinarith,sq_nonneg ((N:ℤ)^2-2)]

#print axioms split
#print axioms join_deg
#print axioms split_deg
#print axioms split_bound
#print axioms rebuild
end
end SigmaPolyGraph

/-! Unbounded coefficients and degrees can be removed using only sampled integer values. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

theorem interpolate (d : ℕ) (n : 2 ≤ N) (a : d < S.card) (w : F.natDegree ≤ d)
    (e : ∀ i ∈ S, i ≤ N^2 ∧ (F.eval (i:ℤ)).natAbs ≤ N^k) :
    Small (N^(k+5*d)) F := by
  induction d generalizing S F k with
  | zero =>
    obtain ⟨q,v⟩ := Finset.card_pos.mp a
    have g := (e q v).2
    have u := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero w)
    conv_lhs at g => rw [u,eval_C]
    simpa only [Nat.mul_zero,add_zero] using (u.symm ▸ small_C g : Small (N^k) F)
  | succ d ih =>
    obtain ⟨q,v⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨G,u⟩ := split F q
    obtain ⟨b,l⟩ := e q v
    have c : N^k+N^k ≤ N^(k+1) := by
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (N^k) n]
    have f : Small (N^(k+1+5*d)) G := by
      apply ih (S:=S.erase q) (by rw [card_erase_of_mem v];omega) (split_deg u w)
      intro i z
      obtain ⟨p,t⟩ := mem_erase.mp z
      obtain ⟨x,y⟩ := e i t
      have r : 1 ≤ ((i:ℤ)-q).natAbs := by omega
      exact ⟨x,le_trans (by simpa using Nat.mul_le_mul_right (G.eval (i:ℤ)).natAbs r)
        ((split_bound u l y).trans c)⟩
    have p := l.trans (Nat.pow_le_pow_right (by omega : 0 < N)
      (by omega : k ≤ k+1+5*d))
    have h := rebuild n b p f
    rw [←pow_add,show k+1+5*d+4=k+5*(d+1) by omega,←u] at h
    exact h

theorem compress (d : ℕ) (p : 0 < M)
    (e : ∀ i ∈ S, (F.eval (i:ℤ)).natAbs < M^d) :
    ∃ G : ℤ[X], G.natDegree ≤ d ∧ ∃ T : Finset ℕ, T ⊆ S ∧
      S.card ≤ T.card+d*(2*M) ∧ ∀ i ∈ T, G.eval (i:ℤ)=F.eval (i:ℤ) := by
  induction d generalizing S F with
  | zero =>
    refine ⟨0,by simp,S,subset_rfl,by simp,?_⟩
    intro i u
    have h := e i u
    rw [pow_zero] at h
    rw [eval_zero]
    omega
  | succ d ih =>
    by_cases g : S.Nonempty
    · let q := S.min' g
      have r : q∈ S := S.min'_mem g
      let U := S.filter (q+2*M ≤ ·)
      have k : S.card ≤ U.card+2*M := by
        have z : S ⊆ U ∪ Ico q (q+2*M) := by
          intro i j
          have a : q ≤ i := S.min'_le i j
          by_cases t : q+2*M ≤ i
          · exact mem_union.mpr (.inl (mem_filter.mpr ⟨j,t⟩))
          exact mem_union.mpr (.inr (mem_Ico.mpr ⟨a,by omega⟩))
        exact (card_le_card z).trans ((card_union_le ..).trans (by rw [Nat.card_Ico];omega))
      obtain ⟨W,j⟩ := split F q
      have a (i : ℕ) (z : i∈U) : (W.eval (i:ℤ)).natAbs < M^d := by
        obtain ⟨v,t⟩ := mem_filter.mp z
        have h := split_bound (M:=M^(d+1)-1) j (Nat.le_sub_one_of_lt (e q r))
          (Nat.le_sub_one_of_lt (e i v))
        have y : 2*M ≤ ((i:ℤ)-q).natAbs := by omega
        have t' := (Nat.mul_le_mul_right _ y).trans h
        apply Nat.lt_of_mul_lt_mul_left (a:=2*M)
        rw [show 2*M*M^d = M^(d+1)+M^(d+1) by ring]
        have o : 0 < M^(d+1) := by positivity
        omega
      obtain ⟨V,l,T,y,b,c⟩ := ih a
      refine ⟨join q (F.eval (q:ℤ)) V,join_deg l,T,y.trans (filter_subset _ _),
        by rw [Nat.succ_mul];omega,?_⟩
      intro i f
      calc
        _ = (join q (F.eval (q:ℤ)) W).eval (i:ℤ) := by rw [join_eval,join_eval,c i f]
        _ = _ := by rw [←j]
    exact ⟨0,by simp,∅,empty_subset _,by rw [not_nonempty_iff_eq_empty.mp g];simp,by simp⟩

#print axioms interpolate
#print axioms compress
end
end SigmaPolyGraph

/-! A list of irreducible factors, counting at most the degree, suffices at all samples simultaneously. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

theorem pieces (F : ℤ[X]) (j : phi ∣ F+1) (u : F≠0) :
    ∃ U : Finset ℤ[X], U.card ≤ F.natDegree ∧
      (∀ G ∈ U, Irreducible G ∧ G ∣ F) ∧
      ∀ q r : ℕ, r.Prime → r ∣ (F.eval (q:ℤ)).natAbs →
        ∃ G ∈ U, r ∣ (G.eval (q:ℤ)).natAbs := by
  suffices w : ∀ V : ℤ[X], V ∣ F → V≠0 →
      ∃ U : Finset ℤ[X], U.card ≤ V.natDegree ∧ (∀ G ∈ U, Irreducible G ∧ G ∣ F) ∧
        ∀ q r : ℕ, r.Prime → r ∣ (V.eval (q:ℤ)).natAbs →
          ∃ G ∈ U, r ∣ (G.eval (q:ℤ)).natAbs from w F dvd_rfl u
  intro V
  induction V using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun _ z => (z rfl).elim
  | unit V h =>
    intro _ _
    refine ⟨∅,by simp,by simp,?_⟩
    intro q r p v
    obtain ⟨G,i,a,_⟩ := pick V p h.ne_zero v
    exact (i.not_isUnit (isUnit_of_dvd_unit a h)).elim
  | mul V W v w ih =>
    intro z _
    have b : W ∣ F := (dvd_mul_right _ V).trans z
    obtain ⟨T,t,g,o⟩ := ih ((dvd_mul_left _ W).trans z) v
    have m := positive j b w
    refine ⟨insert W T,(card_insert_le ..).trans (by rw [natDegree_mul w.ne_zero v];omega),
      ?_,?_⟩
    · intro G h
      rcases mem_insert.mp h with rfl|a
      · exact ⟨w,b⟩
      exact g _ a
    intro q r p a
    rw [eval_mul,Int.natAbs_mul] at a
    rcases p.dvd_mul.mp a with l|l
    · exact ⟨W,mem_insert_self ..,l⟩
    obtain ⟨G,f,d⟩ := o q r p l
    exact ⟨G,mem_insert_of_mem f,d⟩

lemma total {α β : Type} [DecidableEq β] {U : Finset α} {V : Finset β} (A : α → Finset β)
    (ph : 0 < h) (u : U.card^(2*h) ≤ N) (w : V ⊆ U.biUnion A)
    (c : ∀ z ∈ U, (A z).card^(2*h) ≤ N) : V.card^h ≤ N := by
  let B := (2*h).nthRoot N
  have l : 0 < 2*h := by omega
  have a (z : α) (s : z ∈ U) : (A z).card ≤ B := (Nat.le_nthRoot_iff l.ne').mpr (c z s)
  have b : U.card ≤ B := (Nat.le_nthRoot_iff l.ne').mpr u
  have y : V.card ≤ B^2 :=
    (card_le_card w).trans ((card_biUnion_le_card_mul _ _ _ a).trans
      ((Nat.mul_le_mul_right _ b).trans (le_of_eq (sq B).symm)))
  refine (Nat.pow_le_pow_left y _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl l.ne')

#print axioms pieces
#print axioms total
end
end SigmaPolyGraph

/-! For bounded degree there is a uniform subpower bound in one interval, with no cost for the coefficient heights. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def On (N M q : ℕ) (A : ℤ[X]) :=
  ∃ a r b : ℕ, Step N q a r b ∧ M < r ∧ A.eval (q:ℤ)=a

def output (A : ℤ[X]) := (A+1)*phi-1

lemma output_mod (A : ℤ[X]) : phi ∣ output A+1 := by
  refine ⟨A+1,?_⟩
  unfold output
  ring

lemma output_eval {A : ℤ[X]} (e : Step N q a r b) (w : A.eval (q:ℤ)=a) :
    ((output A).eval (q:ℤ)).natAbs=b*r^2 := by
  have y := e.cast
  unfold SigmaThreeMin.phi at y
  push_cast at y
  have v : (output A).eval (q:ℤ) = (b:ℤ)*r^2 := by
    simp only [output,eval_sub,eval_mul,eval_add,eval_one,w,phi,eval_X,eval_pow]
    linear_combination -y
  rw [v,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_natCast]

lemma output_ne (A : ℤ[X]) : output A ≠ 0 := by
  intro h
  have j := output_mod A
  rw [h,zero_add] at j
  have v := natDegree_le_of_dvd j one_ne_zero
  simp [phi_deg] at v

lemma output_deg (l : G.natDegree ≤ d) : (output G).natDegree ≤ d+2 := by
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) (by simp))
  rw [phi_deg]
  exact Nat.add_le_add_right (natDegree_add_le_of_degree_le l (by simp)) _

def Fixed (M d h : ℕ) :=
  ∀ N : ℕ, 2 ≤ N → N ≤ M → ∀ A : ℤ[X], A.natDegree ≤ d → ∀ t : ℕ, ∀ S : Finset ℕ,
    (∀ i ∈ S, t ≤ i ∧ i ≤ t+M ∧ On N M i A) → S.card^h ≤ M

theorem fixed (d h : ℕ) (ph : 0 < h) : ∃ L : ℕ, ∀ M ≥ L, Fixed M d h := by
  obtain ⟨T,y⟩ := one (d+2) (5+5*(d+2)) (2*h) (by omega)
  refine ⟨max T ((d+2)^(2*h)),?_⟩
  intro M l N n b A a t S s
  obtain ⟨v,x⟩ := max_le_iff.mp l
  have g := y M v
  have u := output_ne A
  have j := output_mod A
  obtain ⟨U,c,e,w⟩ := pieces (output A) j u
  have d' := output_deg a
  let Z (G : ℤ[X]) := S.filter (Mark G M)
  refine total Z ph ((Nat.pow_le_pow_left (c.trans d') _).trans x) ?_ ?_
  · intro i hi
    obtain ⟨_,_,a,r,b,p,k,m⟩ := s i hi
    have f := output_eval p m
    obtain ⟨G,y,l⟩ := w i r p.dst.qp (by
      rw [f]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _)
    have o : G.eval (i:ℤ) ≠ 0 := by
      intro q
      have z := eval_eq_zero_of_dvd_of_eval_eq_zero (e G y).2 q
      have h := Nat.mul_pos p.dst.ap.pos (pow_pos p.dst.qp.pos 2)
      rw [z,Int.natAbs_zero] at f
      omega
    exact mem_biUnion.mpr ⟨G,y,mem_filter.mpr ⟨hi,o,r,p.dst.qp,k,
      full p n j f (e G y).2 l⟩⟩
  intro G m
  by_cases z : (Z G).card ≤ d+2
  · exact (Nat.pow_le_pow_left z _).trans x
  obtain ⟨o,f⟩ := e G m
  have p := (natDegree_le_of_dvd f u).trans d'
  have r (i : ℕ) (l : i∈Z G) :
      i ≤ M^2 ∧ 0 < i ∧ (G.eval (i:ℤ)).natAbs ≤ M^5 := by
    obtain ⟨v,nz,_⟩ := mem_filter.mp l
    obtain ⟨_,_,a,r,b',e,_,j⟩ := s i v
    refine ⟨e.src.base.trans (Nat.pow_le_pow_left b _),e.src.qp.pos,?_⟩
    have h := Int.natAbs_dvd_natAbs.mpr (eval_dvd (x:=(i:ℤ)) f)
    rw [output_eval e j] at h
    exact (Nat.le_of_dvd (Nat.mul_pos e.dst.ap.pos (pow_pos e.dst.qp.pos 2)) h).trans
      (e.dst.cap.trans (Nat.pow_le_pow_left b _))
  have height := interpolate (d+2) (n.trans b) (lt_of_not_ge z) p
    (k:=5) (fun i l => ⟨(r i l).1,(r i l).2.2⟩)
  apply g (output A) G j f o p height t
  intro i l
  obtain ⟨q,m⟩ := mem_filter.mp l
  exact ⟨(s i q).1,(s i q).2.1,(r i l).2.1,(r i l).1,m⟩

#print axioms output_mod
#print axioms output_eval
#print axioms output_ne
#print axioms output_deg
#print axioms fixed
end
end SigmaPolyGraph

/-! The local estimate has a threshold independent of both degree and coefficients. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

def Local (M h : ℕ) :=
  ∀ N : ℕ, 2 ≤ N → N ≤ M → ∀ A : ℤ[X], ∀ t : ℕ, ∀ S : Finset ℕ,
    (∀ i ∈ S, t ≤ i ∧ i ≤ t+M ∧ On N M i A) → S.card^h ≤ M

theorem window (h : ℕ) (ph : 0 < h) : ∃ L : ℕ, ∀ M ≥ L, Local M h := by
  let d := 24*h
  have pd : 0 < d := by unfold d;omega
  obtain ⟨K,y⟩ := fixed d (2*h) (by omega)
  refine ⟨max K ((2*d+2)^(4*h)),?_⟩
  intro M m N n b A t S s
  obtain ⟨v,x⟩ := max_le_iff.mp m
  let B := (4*h).nthRoot M
  have u : 0 < 4*h := by omega
  have l : 2*d+2 ≤ B := (Nat.le_nthRoot_iff u.ne').mpr x
  have p : (B^2)^(2*h) ≤ M := by
    rw [← pow_mul,show 2*(2*h)=4*h by omega]
    exact Nat.pow_nthRoot_le (Or.inl u.ne')
  have c : M^3 < B^d := by
    have q := Nat.lt_pow_nthRoot_add_one u.ne' M
    have z : B+1 ≤ B^2 := by nlinarith
    have w : M < (B^2)^(4*h) := q.trans_le (Nat.pow_le_pow_left z _)
    have a := Nat.pow_lt_pow_left w (by decide : 3≠0)
    rw [← pow_mul,← pow_mul,show 2*(4*h*3)=d by unfold d;omega] at a
    exact a
  have r (i : ℕ) (z : i∈S) : (A.eval (i:ℤ)).natAbs < B^d := by
    obtain ⟨_,_,a,r,b',e,_,g⟩ := s i z
    rw [g,Int.natAbs_natCast]
    exact lt_of_le_of_lt (e.src.other.trans (Nat.pow_le_pow_left b _)) c
  obtain ⟨G,w,T,f,k,a⟩ := compress d (by omega : 0 < B) r
  refine (Nat.pow_le_pow_left k _).trans (SigmaProgression.add_small ?_ ?_ ?_)
  · apply y M v N n b G w t
    intro i z
    obtain ⟨q,r,b,c,x,e,u,v⟩ := s i (f z)
    exact ⟨q,r,b,c,x,e,u,(a _ z).trans v⟩
  · have g : d*(2*B) ≤ B^2 := by
      rw [←mul_assoc,sq]
      exact Nat.mul_le_mul_right _ (by omega)
    exact (Nat.pow_le_pow_left g _).trans p
  exact (Nat.pow_le_pow_left (show 2 ≤ B^2 by nlinarith) _).trans p

#print axioms window
end
end SigmaPolyGraph

/-! Localize the next prime on multiplicative scales. A separate list is assigned to each polynomial, without any condition on the next row. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

open SigmaDrift (Scale)

variable {B : ℕ} {A : ℤ[X]}

abbrev Pair := ℕ × ℕ

def piece (N M B : ℕ) (A : ℤ[X]) :=
  (range (N^2+1)).filter (fun i => M ≤ N^2 ∧ i ≤ B^3*M ∧ On N M i A)

lemma piece_card (P : Scale N B d) (n : 2 ≤ N) (u : ∀ M ≥ N, Local M d)
    (e : N ≤ M) (A : ℤ[X]) :
    (piece N M B A).card ≤ B^6 := by
  let S := piece N M B A
  have pm : 0 < M := P.pos.trans_le e
  have g (i : ℕ) (s : i∈S) : M ≤ N^2 ∧ i ≤ B^3*M ∧ On N M i A :=
    (mem_filter.mp s).2
  rcases S.eq_empty_or_nonempty with r|⟨w,z⟩
  · change S.card ≤ _
    rw [r,card_empty]
    exact Nat.zero_le _
  have b : M ≤ (B^2)^d := by
    rw [←pow_mul,mul_comm 2,pow_mul]
    exact (g w z).1.trans (Nat.pow_le_pow_left P.enough _)
  have f (i : ℕ) (j : i∈S) : i/M ∈ range (B^3+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.le_of_mul_le_mul_right _ pm
    exact (Nat.div_mul_le_self ..).trans (g i j).2.1
  have v : S.card ≤ B^2*(range (B^3+1)).card := by
    apply card_le_mul_card_image_of_maps_to (f:=fun i => i/M) f
    intro j _
    apply (Nat.pow_le_pow_iff_left P.dp.ne').mp
    refine le_trans (u M e N n e A (j*M) _ ?_) b
    intro i h
    obtain ⟨a,r⟩ := mem_filter.mp h
    subst j
    have x := Nat.mod_add_div i M
    rw [mul_comm] at x
    have t := Nat.mod_lt i pm
    exact ⟨Nat.div_mul_le_self ..,by omega,(g i a).2.2⟩
  rw [card_range] at v
  have a := P.big
  have q : B^3+1 ≤ B^4 := by
    have r := Nat.one_le_pow 3 B (by omega)
    rw [show 4=3+1 by rfl,pow_succ B 3]
    exact le_trans (show B^3+1 ≤ B^3*2 by omega) (Nat.mul_le_mul_left _ (by omega))
  rw [show 6=2+4 by rfl,pow_add]
  exact v.trans (Nat.mul_le_mul_left _ q)

def listFor (N B d : ℕ) (A : ℤ[X]) : Finset Pair :=
  ((range d).biUnion (fun j => piece N (N*B^j) B A)).image
    (fun i : ℕ => (i,(A.eval (i:ℤ)).toNat))

lemma list_card (P : Scale N B d) (n : 2 ≤ N) (u : ∀ M ≥ N, Local M d)
    (A : ℤ[X]) : (listFor N B d A).card ≤ B^7 := by
  have b := P.big
  have w := P.length
  rw [show 7=1+6 by rfl,pow_add,pow_one]
  unfold listFor
  refine card_image_le.trans ((card_biUnion_le_card_mul _ _ (B^6) ?_).trans
    (Nat.mul_le_mul_right _ (by rw [card_range];omega)))
  intro j _
  exact piece_card P n u (Nat.le_mul_of_pos_right _ (by positivity)) A

lemma pay (P : Scale N B d) (w : Step N q a r b) (v : A.eval (q:ℤ)=a)
    (l : q ≤ B^2*r) : (q,a)∈listFor N B d A := by
  obtain ⟨i,x,s,t⟩ := SigmaDrift.level P w.dst.lq w.dst.base
  refine mem_image.mpr ⟨q,mem_biUnion.mpr ⟨i,mem_range.mpr x,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le w.src.base),s.le.trans w.dst.base,?_,a,r,b,w,s,v⟩⟩,
    by simp [v]⟩
  exact l.trans ((Nat.mul_le_mul_left _ t).trans (le_of_eq (by ring)))

#print axioms piece_card
#print axioms list_card
#print axioms pay
end
end SigmaPolyGraph

/-! Outside one short list per polynomial, the square base must decrease by more than the square of the chosen scale. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

open SigmaDrift (Scale)

variable {B : ℕ} {A : ℤ[X]}

def width (N h : ℕ) := ((8*h).nthRoot N)^2

theorem charge (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ U : ℤ[X] → Finset Pair, (∀ A, (U A).card^h ≤ N) ∧
      ∀ A : ℤ[X], ∀ q a r b : ℕ, Step N q a r b → A.eval (q:ℤ)=a →
      q ≤ width N h*r → (q,a)∈U A := by
  obtain ⟨K,k⟩ := SigmaDrift.price h ph
  obtain ⟨T,t⟩ := window (16*h) (by omega)
  refine ⟨max K T,?_⟩
  intro N l
  obtain ⟨n,B,P,w⟩ := k N (by omega)
  let D := (8*h).nthRoot N
  have v : B ≤ D := (Nat.le_nthRoot_iff (by omega : 8*h ≠ 0)).mpr (by rw [pow_mul];exact w)
  have u : N ≤ D^(16*h) := P.enough.trans (Nat.pow_le_pow_left v _)
  have g : Scale N D (16*h) :=
    ⟨P.pos,P.dp,P.big.trans v,P.length.trans v,u,P.power,P.sieve⟩
  refine ⟨listFor N D (16*h),?_,fun _ _ _ _ _ e a b => pay g e a b⟩
  intro A
  have l' := list_card g n (fun M m => t M (by omega)) A
  have z := g.big
  refine (Nat.pow_le_pow_left (l'.trans
    (Nat.pow_le_pow_right (by omega) (by decide : 7 ≤ 8))) _).trans ?_
  rw [←pow_mul]
  exact Nat.pow_nthRoot_le (Or.inl (by omega))

lemma level_exists (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, N ≤ width N h^(8*h) := by
  obtain ⟨K,k⟩ := SigmaDrift.price h ph
  refine ⟨K,?_⟩
  intro N l
  obtain ⟨_,B,P,w⟩ := k N l
  have r : B ≤ (8*h).nthRoot N :=
    (Nat.le_nthRoot_iff (by omega : 8*h ≠ 0)).mpr (by rw [pow_mul];exact w)
  rw [width,←pow_mul,show 2*(8*h)=16*h by omega]
  exact P.enough.trans (Nat.pow_le_pow_left r _)

def Runs (N L : ℕ) (q a : ℕ → ℕ) :=
  ∀ i < L, Step N (q i) (a i) (q (i+1)) (a (i+1))

lemma slow {q a : ℕ → ℕ} (v : N ≤ B^d) (p : 0 < d) (u : Runs N d q a) :
    ∃ i < d, q i ≤ B*q (i+1) := by
  by_contra! k
  have l : ∀ i ≤ d, B^i*q i ≤ q 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro e
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (k i e).le).trans (ih (by omega))
  have e := (u (d-1) (by omega)).dst.lq
  rw [Nat.sub_add_cancel p] at e
  have s := (u 0 p).src
  have r := Nat.mul_lt_mul_of_le_of_lt v e (s.scale.trans_le v)
  rw [←sq] at r
  exact r.not_ge ((l d le_rfl).trans s.base)

#print axioms charge
#print axioms level_exists
#print axioms slow
end
end SigmaPolyGraph

/-! A price for all starts per allowed polynomial, without enumerating sequences of choices. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

open SigmaDrift (Scale)

variable {B : ℕ} {A : ℤ[X]}

theorem family (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ U : ℤ[X] → Finset Pair, (∀ A, (U A).card^h ≤ N) ∧
      ∀ V : Finset ℤ[X], ∀ q a : ℕ → ℕ, Runs N (16*h) q a →
      (∀ i < 16*h, ∃ A ∈ V, A.eval (q i:ℤ)=a i) → (q 0,a 0)∈V.biUnion U := by
  obtain ⟨A,u⟩ := charge (2*h) (by omega)
  obtain ⟨D,v⟩ := level_exists (2*h) (by omega)
  obtain ⟨E,g⟩ := SigmaDrift.retrieve_bound (16*h) (2*h) (by omega)
  refine ⟨max A (max D E),?_⟩
  intro N n
  obtain ⟨F,b,w⟩ := u N (by omega)
  refine ⟨fun P => (F P).biUnion (SigmaDrift.back N (16*h)),
    fun P => SigmaDrift.product_size _ ph (b P) (g N (by omega)),?_⟩
  intro V q a s l
  have j := v N (by omega)
  rw [show 8*(2*h)=16*h by omega] at j
  obtain ⟨i,x,y⟩ := slow j (by omega) s
  obtain ⟨P,k,f⟩ := l i x
  exact mem_biUnion.mpr ⟨P,k,mem_biUnion.mpr ⟨_,w _ _ _ _ _ (s i x) f y,
    SigmaDrift.retrieve s x.le x.le⟩⟩

theorem words (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∀ f : ℕ → ℤ[X], ∃ U : Finset Pair, U.card^h ≤ N ∧
      ∀ q a : ℕ → ℕ, Runs N (32*h) q a → (∀ i < 32*h, (f i).eval (q i:ℤ)=a i) →
        (q 0,a 0)∈U := by
  obtain ⟨K,k⟩ := family (2*h) (by omega)
  rw [show 16*(2*h)=32*h by omega] at k
  refine ⟨max K ((32*h)^(2*h)),?_⟩
  intro N n f
  obtain ⟨U,t,u⟩ := k N (by omega)
  let V := (range (32*h)).image f
  have x : V.card^(2*h) ≤ N := (Nat.pow_le_pow_left
    (show V.card ≤ 32*h from card_image_le.trans (by rw [card_range])) _).trans (by omega)
  refine ⟨V.biUnion U,total U ph x subset_rfl (fun z _ => t z),?_⟩
  exact fun q a s e => u V q a s (fun i k => ⟨f i,mem_image_of_mem _ (mem_range.mpr k),e i k⟩)

theorem horizontal (h : ℕ) (ph : 0 < h) :
    ∃ L : ℕ, ∀ N ≥ L, ∃ U : ℕ → Finset Pair, (∀ x, (U x).card^h ≤ N) ∧
      ∀ V : Finset ℕ, ∀ q a : ℕ → ℕ, Runs N (16*h) q a →
      (∀ i < 16*h, a i ∈ V) → (q 0,a 0)∈V.biUnion U := by
  obtain ⟨K,k⟩ := family h ph
  refine ⟨K,?_⟩
  intro N n
  obtain ⟨U,t,u⟩ := k N n
  let g (x : ℕ) : ℤ[X] := C (x:ℤ)
  refine ⟨fun x => U (g x),fun x => t _,?_⟩
  intro V q a s e
  have f := u (V.image g) q a s (fun i l => ⟨g (a i),mem_image_of_mem _ (e i l),by simp [g]⟩)
  obtain ⟨P,b,c⟩ := mem_biUnion.mp f
  obtain ⟨x,m,rfl⟩ := mem_image.mp b
  exact mem_biUnion.mpr ⟨x,m,c⟩

#print axioms family
#print axioms words
#print axioms horizontal
end
end SigmaPolyGraph

/-! An equivalent scalar target for the full prime chains. Arbitrary moving integer polynomial graphs can also be used in place of constants. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

open SigmaDrift (Scale)

variable {B : ℕ} {A : ℤ[X]}

open SigmaSieve (Chain)
open SigmaPairTarget (H1 union_bound)

def Cofactors : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ V : Finset ℕ, V.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → a 0∈V

def Graphs : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ V : Finset ℤ[X], V.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → ∃ A ∈ V, A.eval (q 0:ℤ)=a 0

theorem cofactor_list (p : H1) : Cofactors := by
  obtain ⟨L,d,T,l,v⟩ := SigmaDrift.starts_iff.mp p
  refine ⟨L,d,T,l,?_⟩
  intro N n
  obtain ⟨V,x,y⟩ := v N n
  exact ⟨V.image Prod.snd,(Nat.pow_le_pow_left card_image_le _).trans x,
    fun a q c => mem_image_of_mem Prod.snd (y a q c)⟩

lemma constants (p : Cofactors) : Graphs := by
  obtain ⟨L,d,T,l,v⟩ := p
  refine ⟨L,d,T,l,?_⟩
  intro N n
  obtain ⟨V,x,y⟩ := v N n
  let f (z : ℕ) : ℤ[X] := C (z:ℤ)
  exact ⟨V.image f,(Nat.pow_le_pow_left card_image_le _).trans x,
    fun a q c => ⟨_,mem_image_of_mem f (y a q c),by simp [f]⟩⟩

lemma tail {a q : ℕ → ℕ} (u : Chain N L a q) (b : i+k ≤ L) :
    Chain N k (fun j => a (i+j)) (fun j => q (i+j)) :=
  ⟨fun j f => u.1 (i+j) (by omega),fun j f => u.2 (i+j) (by omega)⟩

theorem graphs_iff : H1 ↔ Graphs := by
  refine ⟨fun h => constants (cofactor_list h),?_⟩
  rintro ⟨L,d,T,l,v⟩
  obtain ⟨K,k⟩ := family (2*(d+1)) (by omega)
  apply SigmaDrift.starts_iff.mpr
  refine ⟨L+16*(2*(d+1)),2*d+1,max T K,by omega,?_⟩
  intro N n
  obtain ⟨V,x,y⟩ := v N (by omega)
  obtain ⟨U,b,w⟩ := k N (by omega)
  refine ⟨V.biUnion U,union_bound U x b,?_⟩
  intro a q c
  apply w V q a (fun i e => c.edge (by omega))
  intro i e
  exact y _ _ (tail c (i:=i) (k:=L) (by omega))

theorem cofactors_iff : H1 ↔ Cofactors :=
  ⟨cofactor_list,fun c => graphs_iff.mpr (constants c)⟩

#print axioms cofactor_list
#print axioms constants
#print axioms tail
#print axioms graphs_iff
#print axioms cofactors_iff
end
end SigmaPolyGraph

/-! For any prescribed moving polynomial, count only the distinct signed errors at the first position. -/

namespace SigmaPolyGraph
noncomputable section
open Finset Polynomial
open scoped Classical
open SigmaThreeMin (Step Row)

variable {N M d q a r b s t i h k L : ℕ} {x y z u v : ℤ}
variable {F G H : ℤ[X]} {S : Finset ℕ}

open SigmaDrift (Scale)

variable {B : ℕ} {A : ℤ[X]}

open SigmaSieve (Chain)
open SigmaPairTarget (H1)

def Errors (P : ℕ → ℤ[X]) : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ V : Finset ℤ, V.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q → (a 0:ℤ)-(P N).eval (q 0:ℤ) ∈ V

theorem scalar_iff (P : ℕ → ℤ[X]) : H1 ↔ Errors P := by
  constructor
  · intro c
    obtain ⟨L,d,T,l,v⟩ := SigmaDrift.starts_iff.mp c
    refine ⟨L,d,T,l,?_⟩
    intro N n
    let f (p : Pair) := (p.2:ℤ)-(P N).eval (p.1:ℤ)
    obtain ⟨U,x,y⟩ := v N n
    exact ⟨U.image f,(Nat.pow_le_pow_left card_image_le _).trans x,
      fun a q s => mem_image_of_mem f (y a q s)⟩
  rintro ⟨L,d,T,l,v⟩
  refine graphs_iff.mpr ⟨L,d,T,l,?_⟩
  intro N n
  obtain ⟨V,x,y⟩ := v N n
  let g (z : ℤ) := C z+P N
  refine ⟨V.image g,(Nat.pow_le_pow_left card_image_le _).trans x,?_⟩
  intro a q s
  exact ⟨_,mem_image_of_mem g (y a q s),by simp [g]⟩

def ratioBound (N h : ℕ) := width N (2*(h+1))

def Single : Prop :=
  ∃ L d T : ℕ, 0 < L ∧ ∀ N ≥ T, ∃ V : Finset ℤ[X], V.card^(d+1) ≤ N^d ∧
    ∀ a q : ℕ → ℕ, Chain N L a q →
      ∃ i < L, q i ≤ ratioBound N d*q (i+1) ∧ ∃ A ∈ V, A.eval (q i:ℤ)=a i

theorem single_iff : H1 ↔ Single := by
  constructor
  · intro u
    obtain ⟨L,d,T,l,v⟩ := graphs_iff.mp u
    obtain ⟨K,k⟩ := level_exists (2*(d+1)) (by omega)
    refine ⟨L+8*(2*(d+1)),d,max T K,by omega,?_⟩
    intro N n
    obtain ⟨V,x,y⟩ := v N (by omega)
    refine ⟨V,x,?_⟩
    intro a q s
    have w : Runs N (8*(2*(d+1))) q a := fun i t => s.edge (by omega)
    obtain ⟨i,t,p⟩ := slow (k N (by omega)) (by omega) w
    exact ⟨i,by omega,p,y _ _ (tail s (i:=i) (k:=L) (by omega))⟩
  rintro ⟨L,d,T,l,v⟩
  obtain ⟨K,k⟩ := charge (2*(d+1)) (by omega)
  refine SigmaSieve.precise_iff.mpr ⟨L,2*d+1,max T K,l,?_⟩
  intro N n
  obtain ⟨V,x,y⟩ := v N (by omega)
  obtain ⟨U,b,w⟩ := k N (by omega)
  refine ⟨V.biUnion U,SigmaPairTarget.union_bound _ x b,?_⟩
  intro a q s
  obtain ⟨i,t,p,A,f,g⟩ := y a q s
  exact ⟨i,t,_,mem_biUnion.mpr ⟨A,f,w _ _ _ _ _ (s.edge t) g p⟩,rfl⟩

#print axioms scalar_iff
#print axioms single_iff
end
end SigmaPolyGraph
