import SigmaSumAll
import SigmaPeriodAll

/-! An affine chain with positive centers and coprime cumulative products. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

def ratio (f g : ℕ → ℕ) (i : ℕ) : ℚ := (f i:ℚ)/g i

structure Stages (x f g : ℕ → ℕ) (h : ℕ → ℚ) (k S : ℕ) : Prop where
  start : 0< x 0
  base : 2≤ S
  one : ratio f g 0=1
  ok : ∀ i≤ k, 0< f i ∧ f i≤ g i ∧ (f i).Coprime (g i)
  bounded : ∀ i≤ k, g i≤ g k
  top : g k≤ f k^2
  support : ∀ i≤ k,rad (f i)≤ S ∧ rad (g i)≤ S
  inc : ∀ i< k, g i≤ g (i+1)
  dec : ∀ i< k, ratio f g (i+1)≤ ratio f g i
  small : ∀ i< k, 0≤ h i ∧ height (h i)≤ log S
  step : ∀ i< k, ratio f g (i+1)*(x (i+1)+h i)=ratio f g i*(x i+h i)

def edge (i : Fin k × Bool) := if i.2 then i.1.val+1 else i.1.val

def info (x f g : ℕ → ℕ) (h : ℕ → ℚ) (k S : ℕ) : SigmaSum.Data (Fin k × Bool) where
  M := g k
  S := S
  X := x 0
  Y := x k
  a := g k
  d := f k
  p := fun i => f (edge i)
  q := fun i => g (edge i)
  c := fun i => if i.2 then -h i.1 else h i.1

lemma edge_le (i : Fin k × Bool) : edge i≤ k := by
  have := i.1.isLt
  unfold edge
  split <;> omega

lemma Stages.prefix (u : Stages x f g h k S) (i : ℕ) (l : i≤ k) :
    SigmaSum.Fits (g k) S (f i) ∧ SigmaSum.Fits (g k) S (g i) := by
  obtain ⟨p,e,_⟩ := u.ok i l
  obtain ⟨a,b⟩ := u.support i l
  exact ⟨⟨p,e.trans (u.bounded i l),a⟩,⟨p.trans_le e,u.bounded i l,b⟩⟩

lemma Stages.telescope (u : Stages x f g h k S) :
    (info x f g h k S).start univ=ratio f g k*x k := by
  let y := fun i => ratio f g i*(x i:ℚ)
  have e : ∑ j,(info x f g h k S).term j=∑ i∈range k,(y (i+1)-y i) := by
    rw [Fintype.sum_prod_type,sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    have m := mem_range.mp hi
    rw [dite_eq_left m,Fintype.sum_bool]
    change -h i*ratio f g (i+1)+h i*ratio f g i=y (i+1)-y i
    unfold y
    linear_combination -u.step i m
  rw [SigmaSum.Data.start,e,sum_range_sub]
  change (x 0:ℚ)+(y k-ratio f g 0*x 0)=y k
  rw [u.one,one_mul,add_sub_cancel]

#print axioms edge_le
#print axioms Stages.prefix
#print axioms Stages.telescope
end
end SigmaBlocks

/-! Cuts by denominator size keep the positive term of a stage whenever they keep its negative term. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

variable (u : Stages x f g h k S)
variable {s : Finset (Fin k × Bool)}

include u in
lemma start_pos (v : SigmaSum.Down (info x f g h k S).q s) :
    0 < (info x f g h k S).start s := by
  have good : 0≤∑ i∈s,(info x f g h k S).term i := by
    have e : s=univ.filter fun i => i∈s := by ext i;simp
    rw [e,sum_filter,Fintype.sum_prod_type]
    refine sum_nonneg ?_
    intro j _
    rw [Fintype.sum_bool]
    have q : (j,true)∈s → (j,false)∈s :=
      fun e => v (j,true) e (j,false) (u.inc j j.isLt)
    have a := (u.small j j.isLt).1
    have b : 0≤ ratio f g j := by unfold ratio;positivity
    by_cases e : (j,true)∈s
    · rw [ite_eq_left e,ite_eq_left (q e)]
      change 0≤ -h j*ratio f g (j.val+1)+h j*ratio f g j
      linarith only [mul_le_mul_of_nonneg_left (u.dec j j.isLt) a]
    rw [ite_eq_right e,zero_add]
    split
    · exact mul_nonneg a b
    exact le_rfl
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast u.start : 0<(x 0:ℚ)) good

include u in
theorem ready (le : x 0≤ g k) : SigmaSum.Good (info x f g h k S) := by
  refine ⟨u.base,⟨u.start,le⟩,(u.prefix k le_rfl).2,(u.prefix k le_rfl).1,
    (u.ok k le_rfl).2.2,fun j => (u.prefix _ (edge_le j)).1,
    fun j => (u.prefix _ (edge_le j)).2,fun j => (u.ok _ (edge_le j)).2.1,
    fun j => (u.ok _ (edge_le j)).2.2.symm,?_,fun _ v => (start_pos u v).ne',?_⟩
  · rintro ⟨i,bt⟩
    have c := (u.small i i.isLt).2
    cases bt
    · exact c
    change height (-h i)≤ log (S:ℝ)
    rwa [height_neg]
  rw [u.telescope]
  change (g k:ℚ)/f k*(ratio f g k*x k)=x k
  obtain ⟨dp,le,_⟩ := u.ok k le_rfl
  have gp := dp.trans_le le
  unfold ratio
  field_simp

#print axioms start_pos
#print axioms ready
end
end SigmaBlocks

/-! The full product of the denominators is constrained, with an arbitrarily small fixed loss in the exponent. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

theorem stage_bound (k r : ℕ) :
    ∃ K : ℕ, ∀ {x f g : ℕ → ℕ} {h : ℕ → ℚ} {S : ℕ},
      Stages x f g h k S → f k^r≤ x 0^(r+2)*S^K := by
  obtain ⟨K,all⟩ := SigmaSum.uniform (Fin k × Bool) (r+2)
  refine ⟨K,?_⟩
  intro x f g h S u
  obtain ⟨fp,le,_⟩ := u.ok k le_rfl
  by_cases e : x 0≤ g k
  · have a : f k^(r+2)≤ g k*x 0^(r+2)*S^K := all _ (ready u e)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos fp 2)
    rw [←pow_add,add_comm 2]
    refine a.trans ?_
    rw [←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u.top)
  have hs : 0< S := lt_of_lt_of_le (by decide : 0<2) u.base
  have xp := u.start
  exact (Nat.pow_le_pow_left (le.trans (lt_of_not_ge e).le) r).trans
    ((Nat.pow_le_pow_right xp (by omega : r≤ r+2)).trans (Nat.le_mul_of_pos_right _ (pow_pos hs K)))

#print axioms stage_bound
end
end SigmaBlocks

/-! Size estimates using only the product of the cofactors inside the block. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

def Large (c : ℕ → ℕ) := ∀ i,1< c i

lemma sq_cube (l : 1< n) : n^2+n^3≤ n^4 := by
  have e : n+1≤ n^2 := by nlinarith
  nlinarith only [Nat.mul_le_mul_left (n^2) e]

lemma integrals (v : Large c) (i n : ℕ) :
    0< bottom c i n ∧ bottom c i n≤ topCoeff c i n ∧ topCoeff c i n≤ bottom c i n^2 ∧
    bias c i n≤ bottom c i n^4 := by
  induction n with
  | zero => simp [bottom,topCoeff,bias]
  | succ n ih =>
    obtain ⟨dp,da,ad,eb⟩ := ih
    rw [bottom,topCoeff,bias,mul_pow,mul_pow]
    have l := v (i+n)
    have h : 0< c (i+n) := lt_trans zero_lt_one l
    have s := sigma_bound (c (i+n))
    have t : price (c (i+n))≤ c (i+n)^3 := by
      exact (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans s)).trans_eq (by ring)
    refine ⟨Nat.mul_pos dp h,Nat.mul_le_mul da (sigma_self h),Nat.mul_le_mul ad s,?_⟩
    rw [mul_comm (σ 1 (c (i+n)))]
    exact (Nat.add_le_add (Nat.mul_le_mul eb s)
      (Nat.mul_le_mul (Nat.le_self_pow (by decide : 4≠0) _) t)).trans
      (by rw [←mul_add];exact Nat.mul_le_mul_left _ (sq_cube l))

lemma strict (v : Large c) (i : ℕ) (p : 0< n) :
    bottom c i n< topCoeff c i n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨dp,da,_⟩ := integrals v i n
  rw [bottom,topCoeff]
  exact (Nat.mul_le_mul_right _ da).trans_lt
    (Nat.mul_lt_mul_of_pos_left (sigma_ge (v (i+n))) (dp.trans_le da))

lemma positive_bias (v : Large c) (i : ℕ) (p : 0< n) : 0< bias c i n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [bias]
  have h := v (i+n)
  have g := sigma_ge h
  apply Nat.add_pos_right
  exact Nat.mul_pos (integrals v i n).1
    (Nat.mul_pos (by omega : 0< c (i+n)) (Nat.sub_pos_of_lt (by omega)))

#print axioms sq_cube
#print axioms integrals
#print axioms strict
#print axioms positive_bias
end
end SigmaBlocks

/-! A block of positive length gives a positive center of height at most six times the logarithm of its denominator. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

def center (c : ℕ → ℕ) (i n : ℕ) := (bias c i n:ℚ)/(topCoeff c i n-bottom c i n)

lemma center_pos (v : Large c) (i : ℕ) (p : 0< n) : 0< center c i n := by
  exact div_pos (by exact_mod_cast positive_bias v i p)
    (sub_pos.mpr (by exact_mod_cast strict v i p))

lemma center_cost (v : Large c) (i : ℕ) (p : 0< n) :
    height (center c i n) ≤ log ((bottom c i n:ℝ)^6) := by
  have less := strict v i p
  have g := integrals v i n
  have e := (positive_bias v i p)
  have l := Nat.sub_pos_of_lt less
  rw [center,←Nat.cast_sub less.le]
  refine (height_div_le ..).trans ?_
  rw [SigmaUltralog.log_nat e.ne',SigmaUltralog.log_nat l.ne']
  have s := SigmaUltralog.log_le_nat e g.2.2.2
  have t := SigmaUltralog.log_le_nat l ((Nat.sub_le ..).trans g.2.2.1)
  rw [Nat.cast_pow,Real.log_pow] at s t
  rw [Real.log_pow]
  norm_num at s t ⊢
  linarith

lemma fixpoint (v : Large c) (i : ℕ) (p : 0< n) :
    (topCoeff c i n:ℚ)*center c i n=(bottom c i n:ℚ)*center c i n+bias c i n := by
  have e : (topCoeff c i n:ℚ)-bottom c i n≠0 :=
    (sub_pos.mpr (by exact_mod_cast strict v i p)).ne'
  unfold center
  field_simp
  ring

def Rows (x c : ℕ → ℕ) (n : ℕ) := ∀ i< n,
  c i*x (i+1)=σ 1 (c i)*x i+price (c i)

lemma Rows.chain (u : Rows x c n) (l : i+d≤ n) :
    (bottom c i d:ℚ)*x (i+d)=(topCoeff c i d:ℚ)*x i+bias c i d := by
  apply composed (y:=fun k => (x k:ℚ)) i d
  intro r hr
  exact_mod_cast u (i+r) (by omega)

def normed (c : ℕ → ℕ) (i : ℕ) := ratio (bottom c 0) (topCoeff c 0) i

lemma normed_add (c : ℕ → ℕ) (i d : ℕ) :
    normed c (i+d)=normed c i*((bottom c i d:ℚ)/topCoeff c i d) := by
  obtain ⟨e,f,_⟩ := SigmaPeriod.split c 0 i d
  simp only [Nat.zero_add] at e f
  simp only [normed,ratio,e,f,Nat.cast_mul]
  exact (div_mul_div_comm ..).symm

#print axioms center_pos
#print axioms center_cost
#print axioms fixpoint
#print axioms Rows.chain
#print axioms normed_add
end
end SigmaBlocks

/-! Combine consecutive copies even when their prime factors differ. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

lemma run_once (v : Large c) (u : Rows x c n) (p : 0< d) (l : i+d≤ n) :
    normed c (i+d)*(x (i+d)+center c i d) = normed c i*(x i+center c i d) := by
  rw [normed_add,mul_assoc]
  congr 1
  have t := (strict v i p).trans_le le_rfl
  have a : (topCoeff c i d:ℚ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt t).ne'
  rw [div_mul_eq_mul_div,div_eq_iff a]
  linear_combination u.chain l - fixpoint v i p

def Copies (c : ℕ → ℕ) (i d m : ℕ) :=
  ∀ j< m,Match c (i+j*d) i d

lemma many (v : Large c) (u : Rows x c n) (p : 0< d)
    (rep : Copies c i d m) (l : i+m*d≤ n) :
    normed c (i+m*d)*(x (i+m*d)+center c i d) = normed c i*(x i+center c i d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←add_assoc] at l ⊢
    have y : center c (i+m*d) d=center c i d := by
      obtain ⟨a,b,e⟩ := SigmaPeriod.equal_prefix
        (show SigmaPeriod.Agree c c (i+m*d) i d from rep m (Nat.lt_succ_self m))
      rw [center,center,a,b,e]
    have s := run_once v u p l
    rw [y] at s
    exact s.trans (ih (fun j lt => rep j (by omega)) (by omega))

lemma falling (v : Large c) (le : i≤ j) : normed c j≤ normed c i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨dp,da,_⟩ := integrals v i d
  rw [normed_add]
  have pos : 0≤ normed c i := by unfold normed ratio; positivity
  have ap : 0<(topCoeff c i d:ℚ) := by exact_mod_cast dp.trans_le da
  have e : (bottom c i d:ℚ)/topCoeff c i d≤1 :=
    (div_le_one ap).mpr (by exact_mod_cast da)
  exact (mul_le_mul_of_nonneg_left e pos).trans_eq (mul_one _)

lemma divides (c : ℕ → ℕ) (le : i≤ j) :
    topCoeff c 0 i ∣ topCoeff c 0 j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [(SigmaPeriod.split c 0 i d).2.1]
  exact Nat.dvd_mul_right ..

#print axioms run_once
#print axioms many
#print axioms falling
#print axioms divides
end
end SigmaBlocks

/-! Each power of a block is a single affine stage. Only the support of the full products and the cost of one copy per stage enter the bound. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

def Tile (c : ℕ → ℕ) (i j S : ℕ) :=
  ∃ d m, 0< d ∧ j=i+m*d ∧ Copies c i d m ∧ bottom c i d^6≤ S

structure Cover (c f : ℕ → ℕ) (n k S : ℕ) : Prop where
  zero : f 0=0
  stop : f k=n
  steps : ∀ i< k,Tile c (f i) (f (i+1)) S

lemma Cover.mon (t : Cover c f n k S) (i : ℕ) (l : i≤ k) : f i≤ n := by
  have e : ∀ j, i≤ j → j≤ k → f i≤ f j := by
    intro j a
    induction a with
    | refl => exact fun _ => le_rfl
    | @step b d ih =>
      intro u
      obtain ⟨w,m,_,h,_⟩ := t.steps b u
      rw [h]
      exact (ih (by omega)).trans (Nat.le_add_right ..)
  exact (e k l le_rfl).trans_eq t.stop

lemma Tile.stage (v : Large c) (u : Rows x c n) (p : Tile c i j S) (l : j≤ n) :
    i≤ j ∧ ∃ a : ℚ, (0≤ a ∧ height a≤ log S) ∧
      normed c j*(x j+a)=normed c i*(x i+a) := by
  obtain ⟨d,m,h,rfl,rep,b⟩ := p
  have pos := (integrals v i d).1
  refine ⟨Nat.le_add_right ..,center c i d,⟨(center_pos v i h).le,?_⟩,many v u h rep l⟩
  refine (center_cost v i h).trans ?_
  rw [←Nat.cast_pow]
  exact SigmaUltralog.log_le_nat (by positivity) b

lemma rad_le {p q : ℕ} (l : p∣q) (pos : 0< q) : rad p≤ rad q :=
  Nat.le_of_dvd (Nat.radical_pos _) (UniqueFactorizationMonoid.radical_dvd_radical l pos.ne')

lemma stage_witness (v : Large c) (u : Rows x c n) (hp : 0< x 0)
    (co : (bottom c 0 n).Coprime (topCoeff c 0 n))
    (sp : 2≤ S) (d : rad (bottom c 0 n)≤ S) (a : rad (topCoeff c 0 n)≤ S)
    (t : Cover c f n k S) :
    ∃ h, Stages (x ∘ f) (fun i => bottom c 0 (f i)) (fun i => topCoeff c 0 (f i)) h k S := by
  have nxt (j : ℕ) (e : j< k) := Tile.stage v u (t.steps j e) (t.mon _ e)
  choose! h hh eq using fun i (l : i< k) => (nxt i l).2
  obtain ⟨dp,le,up,_⟩ := integrals v 0 n
  have ap := dp.trans_le le
  refine ⟨h,by simp [t.zero,hp],sp,by simp [ratio,t.zero,bottom,topCoeff],?_,?_,
    by simpa only [t.stop] using up,?_,?_,?_,hh,?_⟩
  · intro i li
    obtain ⟨b,w,_⟩ := integrals v 0 (f i)
    exact ⟨b,w,(co.of_dvd_left (SigmaPeriod.prefix_dvd c 0 (t.mon i li))).of_dvd_right
      (divides c (t.mon i li))⟩
  · intro i li
    rw [t.stop]
    exact Nat.le_of_dvd ap (divides c (t.mon i li))
  · intro i li
    exact ⟨(rad_le (SigmaPeriod.prefix_dvd c 0 (t.mon i li)) dp).trans d,
      (rad_le (divides c (t.mon i li)) ap).trans a⟩
  · intro i li
    obtain ⟨p,q,_⟩ := integrals v 0 (f (i+1))
    exact Nat.le_of_dvd (p.trans_le q) (divides c (nxt i li).1)
  · intro i li
    exact falling v (nxt i li).1
  intro i li
  exact eq i li

#print axioms Cover.mon
#print axioms Tile.stage
#print axioms rad_le
#print axioms stage_witness
end
end SigmaBlocks

/-! The denominator of a finite simple stretch tiled by powers of a fixed number of words. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

theorem covered (k r : ℕ) : ∃ K : ℕ, ∀ {x c f : ℕ → ℕ} {n S : ℕ},
    Large c → Rows x c n → 0< x 0 →
    (bottom c 0 n).Coprime (topCoeff c 0 n) →
    2≤ S → rad (bottom c 0 n)≤ S → rad (topCoeff c 0 n)≤ S → Cover c f n k S →
    bottom c 0 n^r≤ x 0^(r+2)*S^K := by
  obtain ⟨K,all⟩ := stage_bound k r
  refine ⟨K,?_⟩
  intro x c f n S v u hp co sp d a t
  obtain ⟨h,b⟩ := stage_witness v u hp co sp d a t
  simpa only [t.stop,Function.comp_apply,t.zero] using all b

def Simple (x c p : ℕ → ℕ) (n : ℕ) :=
  ∀ i< n, x i=c i*p i ∧ (p i).Prime ∧ (c i).Coprime (p i) ∧ x (i+1)+1=σ 1 (x i)

lemma simple_rows {p : ℕ → ℕ} (v : Large c) (h : Simple x c p n) : Rows x c n := by
  intro i l
  obtain ⟨e,q,co,a⟩ := h i l
  rw [e,isMultiplicative_sigma.map_mul_of_coprime co,show σ 1 (p i)=p i+1 from by
    simpa [sum_range_succ,add_comm] using
      (show σ 1 (p i^1)=∑ j∈range (1+1),p i^j from sigma_one_apply_prime_pow q)] at a
  have pos := sigma_pos 1 (c i) (Nat.zero_lt_of_lt (v i)).ne'
  rw [price,e]
  nlinarith only [congrArg (fun t => c i*t) a,
    congrArg (fun t => c i*t) (Nat.sub_add_cancel pos)]

theorem tiled (k r : ℕ) : ∃ K : ℕ, ∀ {x c p f : ℕ → ℕ} {n S : ℕ},
    Large c → Simple x c p n → 0< x 0 →
    (bottom c 0 n).Coprime (topCoeff c 0 n) →
    2≤ S → rad (bottom c 0 n)≤ S → rad (topCoeff c 0 n)≤ S → Cover c f n k S →
    bottom c 0 n^r≤ x 0^(r+2)*S^K := by
  obtain ⟨K,all⟩ := covered k r
  exact ⟨K,fun v s => all v (simple_rows v s)⟩

#print axioms covered
#print axioms simple_rows
#print axioms tiled
end
end SigmaBlocks

/-! Uniform support and size bounds for a bounded cofactor alphabet. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

lemma bounded_product (b : Bounded c B) (i n : ℕ) : bottom c i n≤ B^n := by
  induction n with
  | zero => simp [bottom]
  | succ n ih =>
    rw [bottom,pow_succ]
    exact Nat.mul_le_mul ih (b _).2

lemma one_prime (b : Bounded c B) (pp : Nat.Prime p)
    (h : p∣bottom c i n ∨ p∣topCoeff c i n) : p≤ B^2 := by
  induction n with
  | zero =>
    simp only [bottom,topCoeff,or_self] at h
    exact (pp.not_dvd_one h).elim
  | succ n ih =>
    obtain ⟨pos,le⟩ := b (i+n)
    rw [bottom,topCoeff,pp.dvd_mul,pp.dvd_mul] at h
    rcases h with (a|a)|(a|a)
    · exact ih (.inl a)
    · exact ((Nat.le_of_dvd pos a).trans le).trans (Nat.le_self_pow (by decide) B)
    · exact ih (.inr a)
    · exact (Nat.le_of_dvd (sigma_pos 1 _ pos.ne') a).trans
        ((sigma_bound _).trans (Nat.pow_le_pow_left le _))

lemma support (b : Bounded c B) (h : X=bottom c i n ∨ X=topCoeff c i n) :
    rad X≤(B^2).factorial := by
  have fp := Nat.factorial_pos (B^2)
  apply Nat.le_of_dvd fp
  apply (Nat.radical_dvd_iff fp.ne').mpr
  intro p ph
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp ph
  apply Nat.mem_primeFactors.mpr
  refine ⟨pr,Nat.dvd_factorial pr.pos (one_prime b (n:=n) (i:=i) pr ?_),fp.ne'⟩
  rcases h with rfl|rfl
  · exact Or.inl dv
  exact Or.inr dv

def factor (B : ℕ) := 2+(B^2).factorial+B^6

lemma bounds (B d : ℕ) :
    2≤ factor B^(d+1) ∧ (B^2).factorial≤ factor B^(d+1) ∧
    (B^d)^6≤ factor B^(d+1) := by
  have u := Nat.le_self_pow (Nat.succ_ne_zero d) (factor B)
  have v : 0< factor B := by unfold factor; omega
  refine ⟨le_trans ?_ u,le_trans ?_ u,?_⟩
  · unfold factor; omega
  · unfold factor; omega
  rw [←pow_mul,mul_comm d,pow_mul]
  exact (Nat.pow_le_pow_left (show B^6≤ factor B by unfold factor;omega) _).trans
    (Nat.pow_le_pow_right v (by omega))

#print axioms bounded_product
#print axioms one_prime
#print axioms support
#print axioms bounds
end
end SigmaBlocks

/-! A bound uniform in the lengths and the repeated patterns. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

structure Tiling (c f : ℕ → ℕ) (n k d : ℕ) : Prop where
  zero : f 0=0
  stop : f k=n
  steps : ∀ i< k, ∃ l m, 0< l ∧ l≤ d ∧ f (i+1)=f i+m*l ∧ Copies c (f i) l m

def Few (c : ℕ → ℕ) (n k d : ℕ) := ∃ f,Tiling c f n k d

lemma Tiling.cover (t : Tiling c f n k d) (b : Bounded c B) :
    Cover c f n k (factor B^(d+1)) := by
  refine ⟨t.zero,t.stop,?_⟩
  intro i hi
  obtain ⟨l,m,lp,le,w,cop⟩ := t.steps i hi
  refine ⟨l,m,lp,w,cop,?_⟩
  have bp := (b 0).1.trans_le (b 0).2
  exact (Nat.pow_le_pow_left ((bounded_product b (f i) l).trans
    (Nat.pow_le_pow_right bp le)) 6).trans (bounds B d).2.2

lemma transfer (t : Few c n k d) (same : ∀ i< n, c i=g i) : Few g n k d := by
  obtain ⟨f,t⟩ := t
  have m (i) (l : i≤ k) : f i≤ n := by
    have e : ∀ j, i≤ j → j≤ k → f i≤ f j := by
      intro j a
      induction a with
      | refl => exact fun _ => le_rfl
      | @step j h ih =>
        intro le
        obtain ⟨d,r,_,_,w,_⟩ := t.steps j le
        rw [w]
        exact (ih (by omega)).trans (Nat.le_add_right ..)
    exact (e k l le_rfl).trans_eq t.stop
  refine ⟨f,t.zero,t.stop,?_⟩
  intro i l
  obtain ⟨s,r,p,le,w,a⟩ := t.steps i l
  have e := m (i+1) l
  rw [w] at e
  refine ⟨s,r,p,le,w,?_⟩
  intro j lj z lz
  have v := Nat.mul_le_mul_right s (show j+1≤ r from lj)
  rw [Nat.succ_mul] at v
  rw [←same _ (by omega),←same _ (by omega)]
  exact a j lj z lz

theorem short_periods (B k r : ℕ) : ∃ C : ℕ, ∀ {x c p : ℕ → ℕ} {n d : ℕ},
    Large c → Bounded c B → Clean c → Simple x c p n → 0< x 0 →
    Few c n k d → bottom c 0 n^r≤ x 0^(r+2)*C^(d+1) := by
  obtain ⟨K,all⟩ := tiled k r
  refine ⟨factor B^K,?_⟩
  intro x c p n d v b clean z a h
  obtain ⟨f,t⟩ := h
  obtain ⟨sp,s,_⟩ := bounds B d
  have y := all v z a (clean.both 0 0 n n) sp
    ((support b (n:=n) (i:=0) (Or.inl rfl)).trans s)
    ((support b (n:=n) (i:=0) (Or.inr rfl)).trans s) (t.cover b)
  rwa [←pow_mul,mul_comm K,pow_mul]

#print axioms Tiling.cover
#print axioms transfer
#print axioms short_periods
end
end SigmaBlocks

/-! Read the required simple rows directly off any nonsquare cube-free stretch of a counterexample. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

def letters (x : ℕ → ℕ) (a : ℕ) := fun i => cofactor (x (a+i))

def Window (x : ℕ → ℕ) (a n B : ℕ) := ∀ i< n,Good B (x (a+i))

lemma window_data (o : Orbit x) (w : Window x a n B) (l : i< n) :
    (∃ u, Squarefree u ∧ letters x a i=u^2) ∧ ¬3∣σ 1 (letters x a i) ∧
      1< letters x a i ∧ letters x a i≤ B := by
  have h := w i l
  have d := o.normal h
  exact ⟨⟨_,d.sq,rfl⟩,d.clean (o.next _) (Nat.zero_lt_of_lt (o.pos _)),
    (d.parts (o.no _)).1,h.2.2⟩

lemma window (o : Orbit x) (w : Window x a n B) (p : 0< n) :
    ∃ c, Large c ∧ Bounded c B ∧ Clean c ∧ (∀ i< n,letters x a i=c i) ∧
      Simple (fun i => x (a+i)) c (fun i => primeOf (x (a+i))) n := by
  let c := fun i => letters x a (i%n)
  have h (i) := window_data o w (Nat.mod_lt i p)
  have e (i) (l : i< n) : letters x a i=c i := by unfold c; rw [Nat.mod_eq_of_lt l]
  have reg : Regular c := fun i => ⟨(h i).1,(h i).2.1⟩
  refine ⟨c,fun i => (h i).2.2.1,fun i => ⟨Nat.zero_lt_of_lt (h i).2.2.1,
    (h i).2.2.2⟩,reg.clean,e,?_⟩
  intro i l
  have r := o.normal (w i l)
  obtain ⟨_,co,eq⟩ := r.parts (o.no _)
  dsimp only
  rw [←e i l,←add_assoc a i 1]
  exact ⟨eq,r.pr,co,by rw [o.step,Nat.sub_add_cancel (sigma_pos _ _ (Nat.zero_lt_of_lt
    (o.pos _)).ne')]⟩

theorem orbit_bound (B k r : ℕ) : ∃ C : ℕ, ∀ {x : ℕ → ℕ} {a n d : ℕ},
    Orbit x → 0< n → Window x a n B → Few (letters x a) n k d →
    bottom (letters x a) 0 n^r≤ x a^(r+2)*C^(d+1) := by
  obtain ⟨C,all⟩ := short_periods B k r
  refine ⟨C,?_⟩
  intro x a n d o p w t
  obtain ⟨c,v,b,clean,e,z⟩ := window o w p
  have eq : SigmaPeriod.Agree (letters x a) c 0 0 n := fun i l => by
    rw [zero_add];exact e i l
  rw [(SigmaPeriod.equal_prefix eq).1]
  exact all v b clean z (Nat.zero_lt_of_lt (o.pos _)) (transfer t e)

#print axioms window_data
#print axioms window
#print axioms orbit_bound
end
end SigmaBlocks

/-! A consequence under the exact hypotheses of the squarefree-hitting question. -/

namespace SigmaBlocks
noncomputable section
open ArithmeticFunction hiding log
open Finset SigmaExtension
open scoped Classical ArithmeticFunction.sigma
open OAI.NumberTheory.Transcendence.Arith
open Real (log)

variable {B D S X Y A E a b i j k l d m n p q r t : ℕ}
variable {x c f g : ℕ → ℕ} {h : ℕ → ℚ}

theorem direct (n : ℕ) (hn : 1< n)
    (ok : ∀ i a b : ℕ, (fun m : ℕ => σ 1 m-1)^[i] n=a*b → a.Coprime b →
      a%12 ∈ ({0,1,4,9} : Finset ℕ)) :
    let x := fun i : ℕ => (fun m : ℕ => σ 1 m-1)^[i] n
    (∃ i, Squarefree (x i)) ∨
    (∀ B k r : ℕ, ∃ C : ℕ, ∀ a m d : ℕ, 0< m → Window x a m B →
      Few (letters x a) m k d →
      bottom (letters x a) 0 m^r≤ x a^(r+2)*C^(d+1)) := by
  intro x
  by_cases done : ∃ i, Squarefree (x i)
  · exact Or.inl done
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' ..
  have gt (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step];have := sigma_ge ih;omega
  have o : Orbit x := ⟨gt,fun i pr => done ⟨i,pr.squarefree⟩,ok,step⟩
  refine Or.inr ?_
  intro B k r
  obtain ⟨C,all⟩ := orbit_bound B k r
  exact ⟨C,fun a m d p w t => all o p w t⟩

#print axioms direct
end
end SigmaBlocks
