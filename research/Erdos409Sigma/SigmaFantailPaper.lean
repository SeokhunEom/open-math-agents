import SigmaWarblerPaper
import SigmaRedstartPaper

/-! Quantitative control of reduced denominator growth for low-complexity cofactor words. -/

/-! Cancel the numerator and denominator of every partial product separately. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

def reduced (D A : ℕ) := D / D.gcd A

lemma cancel (A : ℕ) (d : 0 < D) :
    0 < D.gcd A ∧ D.gcd A * reduced D A=D ∧ D.gcd A * reduced A D=A ∧
      (reduced D A).Coprime (reduced A D) := by
  have v := Nat.gcd_pos_of_pos_left A d
  unfold reduced
  rw [Nat.gcd_comm A D]
  exact ⟨v,Nat.mul_div_cancel' (Nat.gcd_dvd_left D A),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right D A),Nat.coprime_div_gcd_div_gcd v⟩

lemma control (A : ℕ) (d : 0 < D) :
    0 < reduced D A ∧ reduced D A ≤ D ∧ rad (reduced D A) ≤ rad D := by
  have w := (cancel A d).2.1
  have q : reduced D A ∣ D := ⟨_,w.symm.trans (mul_comm _ _)⟩
  refine ⟨?_,Nat.le_of_dvd d q,SigmaBlocks.rad_le q d⟩
  exact Nat.pos_of_ne_zero fun h => d.ne' (by rw [← w,h,mul_zero])

lemma ratio (d : 0 < D) (a : 0 < A) :
    (reduced D A:ℚ) / reduced A D = (D:ℚ)/A := by
  obtain ⟨g,m,n,_⟩ := cancel A d
  apply (div_eq_div_iff (by exact_mod_cast (control D a).1.ne')
    (by exact_mod_cast a.ne')).mpr
  exact_mod_cast (show reduced D A*A=D*reduced A D by
    calc
      _ = reduced D A*(D.gcd A*reduced A D) := by rw [n]
      _ = _ := by rw [mul_left_comm,← mul_assoc,m])

#print axioms reduced
#print axioms cancel
#print axioms control
#print axioms ratio
end
end SigmaFantail

/-! The lower growth estimate and positivity of scaled endpoints survive cancellation. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

lemma scale_bound (d : 0 < D) (q : y*D^k ≤ A^k) :
    y*(reduced D A)^k ≤ (reduced A D)^k := by
  obtain ⟨p,u,v,_⟩ := cancel A d
  apply le_of_mul_le_mul_left _ (pow_pos p k)
  rwa [mul_left_comm,←mul_pow,←mul_pow,u,v]

lemma scale_pos (d : 0 < D) (q : A ≤ D*y) : reduced A D ≤ reduced D A*y := by
  obtain ⟨p,u,v,_⟩ := cancel A d
  apply le_of_mul_le_mul_left _ p
  rwa [← mul_assoc,v,u]

def den (c : ℕ → ℕ) (i : ℕ) := reduced (bottom c 0 i) (topCoeff c 0 i)

def num (c : ℕ → ℕ) (i : ℕ) := reduced (topCoeff c 0 i) (bottom c 0 i)

lemma weight (p : Large c) (i : ℕ) :
    (den c i : ℚ) / num c i = normed c i := by
  have a := integrals p 0 i
  exact ratio a.1 (a.1.trans_le a.2.1)

lemma small (d : 0 < D) (u : D ≤ y) (v : rad D ≤ z) (A : ℕ) :
    0 < reduced D A ∧ reduced D A ≤ y ∧ rad (reduced D A) ≤ z := by
  obtain ⟨e,b,g⟩ := control A d
  exact ⟨e,b.trans u,g.trans v⟩

#print axioms scale_bound
#print axioms scale_pos
#print axioms den
#print axioms num
#print axioms weight
#print axioms small
end
end SigmaFantail

/-! A parsing schedule for arbitrary integral rows supplies a track of reduced ratios. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

def cutPath (c x f : ℕ → ℕ) (n : ℕ) (u : ℕ → Tag (K+2) B) (C : Tag (K+2) B → ℚ) :
    SigmaSwift.Data (Tag (K+2) B) where
  scale := 2^n
  D i := den c (f i)
  A i := num c (f i)
  X i := x (f i)
  j := u
  c := C

theorem track (p : Large c) (b : Bounded c B) (r : Rows x c M)
    (w : Schedule (SigmaBlocks.center c) f M n K B u C)
    (o : 0 < x 0) (a : x 0 ≤ (2^n)^J) (e : m*n ≤ M) :
    SigmaRedstart.Track (cutPath c x f n u C) (B^2).factorial (exponent B K J) (2*(K+2)) m := by
  have d (i) := integrals p 0 (f i)
  have h (i) := growth b w J i
  obtain ⟨q,_,v⟩ := active B K J
  refine ⟨?_,height_table p b w J,?_,?_,fun i _ => (cancel _ (d i).1).2.2.2,
    ?_,fun i _ => scale_pos (d i).1 (positive r o (w.last i)),?_⟩
  · simp only [cutPath,w.first]
    exact a.trans (Nat.pow_le_pow_right (by positivity) v)
  · intro i _
    exact small (d i).1 ((Nat.le_self_pow (by decide : 4≠0) _).trans (h i))
      (SigmaBlocks.support (i:=0) (n:=f i) b (Or.inl rfl)) _
  · intro i _
    exact small ((d i).1.trans_le (d i).2.1) ((d i).2.2.1.trans
      ((Nat.pow_le_pow_right (d i).1 (by decide : 2 ≤ 4)).trans (h i)))
      (SigmaBlocks.support (i:=0) (n:=f i) b (Or.inr rfl)) _
  rotate_left
  ·
    intro i _
    simp only [SigmaSwift.Data.ratio,cutPath,weight p]
    exact travel p r w i
  intro t i g s
  have l : t ≤ m := (Nat.le_mul_of_pos_right _ (by omega : 0 < 2*(K+2))).trans (g.trans s)
  have z := w.lower g ((Nat.mul_le_mul_right n l).trans e)
  have a := SigmaPipit.stretch p b q 0 (f i)
  have y : (2^n)^t ≤ 2^f i := by
    rw [←pow_mul,mul_comm n]
    exact Nat.pow_le_pow_right (by decide) z
  exact scale_bound (d i).1 ((Nat.mul_le_mul_right _ y).trans a.2)

#print axioms cutPath
#print axioms track
end
end SigmaFantail

/-! Any uncancelled extension bounds the next reduced denominator, even for overlapping prime supports. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

lemma reduced_dvd (d : 0 < D) (A y : ℕ) :
    reduced D A ∣ y ↔ D ∣ A*y := by
  obtain ⟨p,u,v,r⟩ := cancel A d
  have e : D ∣ A*y ↔ reduced D A ∣ reduced A D*y := by
    conv_lhs =>
      lhs
      rw [← u]
    conv_lhs =>
      rhs
      lhs
      rw [← v]
    rw [mul_assoc,mul_dvd_mul_iff_left p.ne']
  rw [e]
  exact ⟨fun h => dvd_mul_of_dvd_right h _,r.dvd_of_dvd_mul_left⟩

lemma extendsBy (p : Large c) (i j : ℕ) :
    den c (i+j) ∣ den c i*bottom c i j := by
  unfold den
  rw [reduced_dvd (integrals p 0 (i+j)).1,(SigmaPeriod.split c 0 i j).1,
    (SigmaPeriod.split c 0 i j).2.1,zero_add]
  have u := (reduced_dvd (integrals p 0 i).1 (topCoeff c 0 i) _).mp (dvd_refl _)
  rw [mul_mul_mul_comm (topCoeff c 0 i)]
  exact mul_dvd_mul u (Nat.dvd_mul_left ..)

#print axioms reduced_dvd
#print axioms extendsBy
end
end SigmaFantail

/-! The same parser can also keep a bound on the gap between consecutive cuts. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

theorem parse_short (z₀ : Large c) (p : 0 < n) (b : ∀ i,c i ≤ B)
    (a : (nodes c M (3*n)).card ≤ K*n) :
    ∃ f u C,Schedule (SigmaBlocks.center c) f M n K B u C ∧
      ∀ j,f (j+1) ≤ f j+(K+1)*n := by
  have h := SigmaWarbler.rule z₀
  obtain ⟨k,v,_,s,m⟩ := choose_width p a
  obtain ⟨f,g,w⟩ := walk c M k n
  have d := (count c M k).trans (Nat.add_le_add_right s 2)
  obtain ⟨u,C,t,y⟩ := h.table v (by omega) w d (by omega) b
  refine ⟨atCut f g,u,C,⟨w.first,w.inc,w.last,w.upper m,w.advance d,t,?_⟩,?_⟩
  swap
  · intro j
    have q := (w.sub j).2.2
    rw [Nat.add_mul,one_mul]
    omega
  intro z
  rcases y z with e|⟨i,e⟩
  · exact Or.inl e
  rw [e,t]
  have q := (w.sub i).2.2
  by_cases r : atCut f g (i+1)-atCut f g i=0
  · rw [r,h.idle];exact Or.inl rfl
  exact Or.inr ⟨_,_,Nat.pos_of_ne_zero r,by rw [Nat.add_mul,one_mul];omega,rfl⟩

lemma preceding (h : f 0=0) (g : ∀ j,f (j+1) ≤ f j+L) (e : i ≤ f m) :
    ∃ j ≤ m,f j ≤ i ∧ i ≤ f j+L := by
  induction m with
  | zero => exact ⟨0,le_rfl,by omega,by omega⟩
  | succ m ih =>
    rcases le_or_gt i (f m) with a|a
    · obtain ⟨j,b,u,v⟩ := ih a
      exact ⟨j,by omega,u,v⟩
    exact ⟨m,by omega,a.le,e.trans (g m)⟩

#print axioms parse_short
#print axioms preceding
end
end SigmaFantail

/-! Bound all intervening prefix denominators at the expense of one fixed exponent. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

lemma spread (p : Large c) (b : Bounded c B)
    (w : Schedule (SigmaBlocks.center c) f M n K B u C)
    (g : ∀ j,f (j+1) ≤ f j+(K+1)*n) (e : t*n ≤ M)
    (h : ∀ j ≤ t*(2*(K+2)),den c (f j) ≤ (2^n)^k) :
    ∀ i ≤ t*n,den c i ≤ (2^n)^(k+B*(K+1)*4) := by
  intro i hi
  obtain ⟨j,a,q,y⟩ := preceding w.first g (hi.trans (w.lower le_rfl e))
  have s : den c i ∣ den c (f j)*bottom c (f j) (i-f j) := by
    have z := extendsBy p (f j) (i-f j)
    rwa [Nat.add_sub_of_le q] at z
  apply (Nat.le_of_dvd (Nat.mul_pos (control _ (integrals p 0 (f j)).1).1
    (integrals p (f j) (i-f j)).1) s).trans
  rw [pow_add]
  exact Nat.mul_le_mul (h j a) ((Nat.le_self_pow (by decide : 4≠0) _).trans
    (SigmaPipit.upper_bound b le_rfl (f j) (by omega)))

#print axioms spread
end
end SigmaFantail

/-! A single linear bound on the number of words controls all prefix denominators over an arbitrary test horizon. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

theorem thirds (B K J L : ℕ) (g : ℕ → ℕ) :
    ∃ R : ℕ,0 < R ∧ ∀ {c x : ℕ → ℕ} {n M : ℕ},R ≤ n → R*n ≤ M →
      Large c → Bounded c B → Rows x c M → 0 < x 0 →
      x 0 ≤ (2^n)^J → (nodes c M (3*n)).card ≤ K*n →
      ∃ k, L ≤ k ∧ k ≤ R ∧ g k ≤ R ∧ ∀ i ≤ g k*n,den c i ≤ (2^n)^k := by
  let E := B*(K+1)*4
  let H := 2*(K+2)
  let s := fun k => g (k+E)*H
  obtain ⟨m,r⟩ := SigmaRedstart.uniform (Tag (K+2) B) (B^2).factorial (exponent B K J) H L s
  refine ⟨m+E+1,by omega,?_⟩
  intro c x n M l y p b v o h z
  obtain ⟨f,u,C,w,t⟩ := parse_short p (by omega : 0 < n) (fun i => (b i).2) z
  have mn : m*n ≤ M := (Nat.mul_le_mul_right n (by omega : m ≤ m+E+1)).trans y
  obtain ⟨k,a,d,j,e⟩ := r _ ((show m ≤ n by omega).trans Nat.lt_two_pow_self.le)
    (track p b v w o h mn)
  have q : g (k+E) ≤ m := (Nat.le_mul_of_pos_right _ (by unfold H;omega : 0 < H)).trans j
  refine ⟨k+E,by omega,by omega,by omega,?_⟩
  exact spread p b w t ((Nat.mul_le_mul_right n q).trans mn) e

#print axioms thirds
end
end SigmaFantail

/-! No coprimality between different positions or restrictions on prime powers are needed. -/

namespace SigmaFantail
noncomputable section
open Finset SigmaExtension SigmaBlocks SigmaWagtail SigmaWarbler
open ArithmeticFunction hiding log
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)
variable {B J K L M m n k i j t d r a : ℕ}
variable {c x f : ℕ → ℕ}
variable {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → ℚ}
variable {D A h y z : ℕ}

theorem window (B K J L : ℕ) (g : ℕ → ℕ) :
    ∃ R : ℕ,0 < R ∧ ∀ {c x : ℕ → ℕ} {n M : ℕ},R ≤ n → R*n ≤ M →
      Large c → Bounded c B → Rows x c M → 0 < x 0 →
      x 0 ≤ (2^n)^J → (nodes c M n).card ≤ K*n →
      ∃ k, L ≤ k ∧ k ≤ R ∧ g k ≤ R ∧ ∀ i ≤ g k*n,den c i ≤ (2^n)^k := by
  obtain ⟨R,p,w⟩ := thirds B (K*5) (5*J) L (fun k => g k*5)
  refine ⟨3*R,by omega,?_⟩
  intro c x n M s r y b v o h z
  have t : n ≤ 5*(n/3) := by omega
  have q : R*(n/3) ≤ M :=
    (Nat.mul_le_mul (by omega : R ≤ 3*R) (Nat.div_le_self n 3)).trans r
  have a : (2^n)^J ≤ (2^(n/3))^(5*J) := by
    rw [←pow_mul,←pow_mul,←mul_assoc,mul_comm (n/3)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right J t)
  have u := (SigmaWagtail.mono c M (by omega : 3*(n/3) ≤ n)).trans
    (z.trans (Nat.mul_le_mul_left K t))
  rw [← mul_assoc] at u
  obtain ⟨k,d,m,l,e⟩ := w (by omega : R ≤ n/3) q y b v o (h.trans a) u
  refine ⟨k,d,by omega,by omega,fun i hi => ?_⟩
  apply (e i (hi.trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ t))).trans
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) (Nat.div_le_self n 3)) _

#print axioms window
end
end SigmaFantail
