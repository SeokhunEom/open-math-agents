import SigmaParallelGapsAll

/-! First rows may have a common squared prime or a common cofactor. Later rows fix the current state. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {x a y b n : ℕ} {P : FinPlace ℚ} {e f : Bool} {d : ℕ}

structure Row (e f : Bool) (n x a y b : ℕ) : Prop extends SigmaFork.Row f n x a y b where
  slope : e=true → f=true → ¬y ∣ 2*x+1

def entry {T : Type} [Field T] (e f : Bool) (x a : T) (j : Chart) : T :=
  if e && f then match j with
    | .next => nextVal x a
    | _ => x
  else SigmaFork.entry f x a j

def rate {T : Type} [Field T] (e f : Bool) (x a : T) (j : Chart) : T :=
  if e && f then match j with
    | .next => x*(a+1)*(2*x+1)/nextVal x a
    | _ => 1
  else SigmaFork.rate f x a j

def value {T : Type} (e f : Bool) (x a : T) := if e then x else SigmaFork.value f x a

lemma Row.entry_ne (g : Row e f n x a y b) (j : Chart) : entry e f (x:ℚ) (a:ℚ) j≠0 := by
  unfold entry
  split
  · cases j with
    | next => exact g.toCell.point_ne .next
    | _ => exact g.toCell.point_ne .base
  exact g.toRow.entry_ne _

lemma Row.rate_ne (g : Row e f n x a y b) (j : Chart) : rate e f (x:ℚ) (a:ℚ) j≠0 := by
  unfold rate
  split
  · have h := g.toCell.xp
    cases j with
    | next => exact div_ne_zero (by positivity) (g.toCell.point_ne .next)
    | _ => exact one_ne_zero
  exact g.toRow.rate_ne _

lemma regular (g : Cell n x a y b) (small : 3*a ≤ y^2) : ¬ y ∣ 2*x+1 := by
  intro d
  have z : y^2 ∣ (a+1)*(2*x+1)^2 := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd d 2) _
  have p := g.ap
  have L : (a+1)*(2*x+1)^2+(3*a-1)=4*b*y^2 := by
    rw [mul_assoc,g.eq]
    unfold nextVal
    have lt : 1≤3*a := by omega
    have h := Nat.sub_add_cancel lt
    nlinarith
  have s : y^2∣3*a-1 := (Nat.dvd_add_right z).mp (L.symm ▸ Nat.dvd_mul_left _ _)
  have := Nat.le_of_dvd (show 0<3*a-1 by omega) s
  omega

#print axioms Row.entry_ne
#print axioms Row.rate_ne
#print axioms regular
end
end SigmaTwoDirections

/-! The partial derivative in the base direction yields the same net gain at each output prime. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {x a y b n : ℕ} {P : FinPlace ℚ} {e f : Bool} {d : ℕ}

lemma Row.coprime (g : Row true true n x a y b) : y.Coprime (x*(a+1)*(2*x+1)) := by
  have c {t : ℕ} : y.Coprime t ↔ ¬ y ∣ t := g.py.coprime_iff_not_dvd
  refine ((c.mpr g.toCell.yx).mul_right ?_).mul_right (c.mpr (g.slope rfl rfl))
  apply c.mpr
  intro d
  have t : y∣b*y^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  have s : y∣b*y^2+1 := by
    rw [g.eq,show nextVal x a+1=(a+1)*(x^2+x+1) by unfold nextVal;ring]
    exact dvd_mul_of_dvd_left d _
  exact g.py.not_dvd_one ((Nat.dvd_add_right t).mp s)

lemma Row.earn (g : Row true true n x a y b) (pos : 0< ord P (y:ℤ)) :
    ord P (y:ℤ)+fee (entry true true (x:ℚ) a .next) P.place ≤
      log (P.abv (rate true true (x:ℚ) a .next)) := by
  have h := g.toCell
  have u := unit_nat pos (by have := h.xp;positivity : 0< x*(a+1)*(2*x+1)) g.coprime
  have by0 : (b:ℤ)≠0 := by exact_mod_cast h.bp.ne'
  have yy0 : (y:ℤ)≠0 := by exact_mod_cast h.yp.ne'
  have limit : step P.place≤ ord P y := by
    apply ord.nonunit P yy0
    intro t
    rw [ord,t,Real.log_one,neg_zero] at pos
    exact lt_irrefl _ pos
  have p := P.abv.pos (show ((b*y^2:ℕ):ℚ)≠0 by exact_mod_cast (Nat.mul_pos h.bp
    (pow_pos h.yp 2)).ne')
  have z := ord.sq P by0 yy0
  change _ ≤ log (P.abv ((x:ℚ)*(a+1)*(2*x+1)/nextVal (x:ℚ) a))
  push_cast at u
  rw [cast_next,h.next,map_div₀,u,Real.log_div one_ne_zero p.ne',
    Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) (b*y^2)]
  change _ ≤ ord P ((b*y^2:ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_pow,z]
  linarith [fee_bound (entry true true (x:ℚ) a .next) P.place,ord.nonneg P (b:ℤ)]

lemma Row.pick (g : Row e f n x a y b) (div : f=true → value e f x a∣d) (P : FinPlace ℚ) :
    ∃ j, ord P (y:ℤ)+toll P d (entry e f (x:ℚ) a j) ≤
      log (P.abv (rate e f (x:ℚ) a j)) := by
  cases f
  · obtain ⟨j,h⟩ := g.toCell.price P
    refine ⟨j,?_⟩
    cases e <;> exact (add_le_add_right (toll_le P d _) _).trans h
  cases e
  · exact g.toRow.pick div P
  by_cases h : 0< ord P (y:ℤ)
  · exact ⟨.next,(add_le_add_right (toll_le P d _) _).trans (g.earn h)⟩
  refine ⟨.base,?_⟩
  have z : toll P d (x:ℚ)=0 := by
    unfold toll
    split
    · rename_i u
      exact fee_zero (v:=P.place) (unit_dvd P (div rfl) u)
    · rfl
  change ord P (y:ℤ)+toll P d (x:ℚ)≤ log (P.abv 1)
  rw [z,add_zero,map_one,Real.log_one]
  exact le_of_not_gt h

#print axioms Row.coprime
#print axioms Row.earn
#print axioms Row.pick
end
end SigmaTwoDirections

/-! Add the prime gains over a finite system of both kinds of transition. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {e : Bool} {I : Type} [Fintype I] {X d n : ℕ}
variable {x a y b : I → ℕ} {f : I → Bool}

def items {T : Type} [Field T] (e : Bool) (f : I → Bool) (X : T) (x a : I → T)
    (c : I → Chart) (j : Option I) : T :=
  j.elim X (fun i => entry e (f i) (x i) (a i) (c i))

def detVal {T : Type} [Field T] (e : Bool) (f : I → Bool) (x a : I → T) (c : I → Chart) : T :=
  ∏ i, rate e (f i) (x i) (a i) (c i)

def data (e : Bool) (f : I → Bool) (X : ℕ) (x a : I → ℕ) :=
  items e f (X:ℚ) (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

def wt (e : Bool) (f : I → Bool) (x a : I → ℕ) :=
  detVal e f (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

lemma gather (g : ∀ i, Row e (f i) n (x i) (a i) (y i) (b i)) (dvd : X∣d) (da : ∀ i, f i=true → value e (f i) (x i) (a i)∣d) (v : FinPlace ℚ) :
    ∃ c, ord v (↑(∏ i, y i):ℤ)-fee (d:ℚ) v.place ≤
      log (v.abv (wt e f x a c))-penalty v.place (data e f X x a c) := by
  choose c hc using fun i => (g i).pick (da i) v
  refine ⟨c,?_⟩
  have p := paid v (data e f X x a c) (unit_dvd v dvd)
  have z := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (show
    ord v (y i)+toll v d (data e f X x a c (some i)) ≤
      log (v.abv (rate e (f i) (x i:ℚ) (a i) (c i))) from hc i)
  rw [Finset.sum_add_distrib] at z
  unfold wt detVal
  rw [ord_prod v (fun i => (g i).toCell.yp),map_prod,Real.log_prod]
  · linarith only [p,z]
  intro i _
  exact (v.abv.pos ((g i).rate_ne (c i))).ne'

lemma local_bound (g : ∀ i, Row e (f i) n (x i) (a i) (y i) (b i)) (dvd : X∣d) (da : ∀ i, f i=true → value e (f i) (x i) (a i)∣d)
    (v : Place ℚ) : ∃ c, benefit (∏ i, y i) d 1 v ≤
      log (v.abv (wt e f x a c))-penalty v (data e f X x a c) := by
  let w := ∏ i, y i
  cases v with
  | inf v =>
    refine ⟨fun _ => .base,?_⟩
    have z : wt e f x a (fun _ => .base)=1 := by simp [wt,detVal,rate,SigmaFork.rate,factor]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact gather g dvd da v

#print axioms gather
#print axioms local_bound
end
end SigmaTwoDirections

/-! Differentiate a first output at fixed cofactor. Subsequent columns retain the fixed-state derivatives. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {K : Type} [Field K] [CharZero K] {x a : K}
variable {e f : Bool} (δ : Derivation ℚ K K)

def base {T : Type} (e : Bool) (x a : T) := if e then a else x

def fixed {T : Type} [CommRing T] (e f : Bool) (x a : T) := if f then base e x a else a*x^2

lemma fixed_diff (z : δ a=0) : δ (nextVal x a)=(a+1)*(2*x+1)*δ x := by
  unfold nextVal
  simp only [map_add,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,nsmul_eq_mul,smul_eq_mul,z]
  ring

lemma column (ok : ∀ j, point x a j≠0) (kill : δ (fixed e f x a)=0) (j : Chart) :
    ld δ (entry e f x a j)=rate e f x a j*ld δ (value e f x a) := by
  cases e
  · cases f <;> exact SigmaFork.column δ ok kill j
  cases f
  · exact diff_point δ ok kill j
  have h : δ a=0 := kill
  have hx : x≠0 := ok .base
  have hn : nextVal x a≠0 := ok .next
  cases j with
  | next =>
    change ld δ (nextVal x a)=x*(a+1)*(2*x+1)/nextVal x a*ld δ x
    rw [ld,fixed_diff δ h,ld]
    field_simp
  | _ => exact (one_mul (ld δ x)).symm

lemma both (hp : x≠0) (hq : a≠0)
    (h : δ (fixed e f x a)=0) (v : δ (value e f x a)=0) : δ x=0 ∧ δ a=0 := by
  cases e
  · cases f <;> exact SigmaFork.both δ hp hq h v
  cases f
  · exact SigmaFork.both δ (e:=false) hp hq h v
  exact ⟨v,h⟩

omit [CharZero K] in
lemma free_ne (ok : ∀ j, point x a j≠0) (e f : Bool) : value e f x a≠0 := by
  cases e
  · cases f
    · exact ok .base
    · exact ok .other
  exact ok .base

#print axioms fixed_diff
#print axioms column
#print axioms both
#print axioms free_ne
end
end SigmaTwoDirections

/-! Order the rows so every noninitial state is an output of a strictly earlier row. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
variable {dir : Bool} {f : I → Bool} {prev : I → I} {X : K} {x a : I → K}

def Tree {T : Type} [CommSemiring T] (dir : Bool) (f : I → Bool) (prev : I → I) (X : T)
    (x a : I → T) : Prop :=
  ∀ j, if f j then base dir (x j) (a j)=X else
    prev j< j ∧ a j*x j^2=nextVal (x (prev j)) (a (prev j))

def vars {T : Type} (dir : Bool) (f : I → Bool) (X : T) (x a : I → T) (o : Option I) :=
  o.elim X (fun j => value dir (f j) (x j) (a j))

variable (δ : Derivation ℚ K K)
lemma frozen (g : Tree dir f prev X x a) (ok : ∀ j l, point (x j) (a j) l ≠ 0)
    (h : δ X=0) (i : I) (v : ∀ t, t< i → δ (value dir (f t) (x t) (a t))=0) :
    δ (fixed dir (f i) (x i) (a i))=0 := by
  have wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
  induction i using wf.induction with
  | h i ih =>
    have r := g i
    unfold fixed
    split
    · rename_i e
      rw [ite_eq_left e] at r
      rw [r,h]
    rename_i e
    rw [ite_eq_right e] at r
    have p := ih (prev i) r.1 (fun t l => v t (l.trans r.1))
    obtain ⟨u,w⟩ := both δ (x:=x (prev i)) (a:=a (prev i)) (ok (prev i) .base) (ok (prev i) .other) p (v _ r.1)
    rw [r.2,SigmaFork.free_diff δ u,w,mul_zero]

lemma diagonal (g : Tree dir f prev X x a) (ok : ∀ j l, point (x j) (a j) l ≠0)
    (n : X≠0) (B : Basis (Option I) K Ω[K⁄ℚ])
    (hb : ∀ j, B j=dlog ℚ (vars dir f X x a j)) (c : I → Chart) :
    B.det (fun j => dlog ℚ (items dir f X x a c j))=detVal dir f x a c := by
  apply tri B _ _ (hb none).symm
  intro i j le
  let L := B.coord (some i)
  have z : L (dlog ℚ X)=0 := by
    change L (dlog ℚ (vars dir f X x a none))=0
    rw [←hb]
    simp [L,Basis.coord_apply]
  have r := frozen _ g ok (kill_var L n z) j (by
    intro t lt
    have ne := (lt_of_lt_of_le lt le).ne
    apply kill_var L
    · exact free_ne (ok t) _ _
    change L (dlog ℚ (vars dir f X x a (some t)))=0
    rw [←hb]
    simp [L,Basis.coord_apply,ne])
  rw [hb]
  change L (dlog ℚ (entry dir (f j) (x j) (a j) (c j)))=
    _ * L (dlog ℚ (value dir (f j) (x j) (a j)))
  rw [coord_ld,coord_ld,column _ (ok j) r]

#print axioms frozen
#print axioms diagonal
end
end SigmaTwoDirections

/-! Identify the two kinds of first-row columns and the determinant over the rationals. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

section
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : K} {s t : ℕ → ℚ}

lemma carry_entry (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (dir f : Bool) (j : Chart) :
    φ (entry dir f x a j)=liftQ u (fun i => entry dir f (s i) (t i) j) := by
  cases dir
  · exact SigmaFork.carry_entry ex ea f j
  cases f
  · exact transport_point ex ea j
  cases j with
  | next => exact transport_point ex ea .next
  | _ => exact ex

lemma carry_rate (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (dir f : Bool) (j : Chart) :
    φ (rate dir f x a j)=liftQ u (fun i => rate dir f (s i) (t i) j) := by
  cases dir
  · exact SigmaFork.carry_rate ex ea f j
  cases f
  · exact transport_factor ex ea j
  have e : φ 1=liftQ u 1 := by simp
  cases j with
  | next =>
    simp only [rate,Bool.and_self,ite_true,two_mul]
    change φ (x*(a+1)*(x+x+1)/nextVal x a)=liftQ u (s*(t+1)*(s+s+1)/nextVal s t)
    simp only [map_div₀,nextVal,map_pow,map_mul,map_add,map_one,ex,ea,liftQ,mk_div]
  | _ => exact e
end

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ} {f : I → Bool}

lemma carry_items (dir : Bool) (f : I → Bool) (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) (j : Option I) :
    φ (items dir f X x a c j)=liftQ u (fun i => data dir f (q i) (s i) (t i) c j) := by
  cases j with
  | none => exact ez
  | some j =>
    exact carry_entry (s:=fun i => (s i j:ℚ)) (t:=fun i => (t i j:ℚ))
      (ex j) (ea j) dir (f j) (c j)

lemma carry_det (dir : Bool) (f : I → Bool) [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) :
    φ (detVal dir f x a c)=liftQ u (fun i => wt dir f (s i) (t i) c) := by
  have e : (fun i => wt dir f (s i) (t i) c)=
      ∏ j, (fun i => rate dir (f j) (s i j:ℚ) (t i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [detVal,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact carry_rate (ex j) (ea j) dir (f j) (c j)

#print axioms carry_entry
#print axioms carry_rate
#print axioms carry_items
#print axioms carry_det
end
end SigmaTwoDirections

/-! Present every choice of local columns in the same finite-type model. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ} {f : I → Bool}
variable [CharZero K] [Fintype I] [DecidableEq I]
variable {level : ℕ → ℕ} {y b : ℕ → I → ℕ}

lemma presented (dir : Bool) (tag : I → Bool)
    (B : Basis (Option I) K Ω[K⁄ℚ])
    (jac : ∀ c, B.det (fun j => dlog ℚ (items dir tag X x a c j))=detVal dir tag x a c)
    (g : ∀ i j, Row dir (tag j) (level i) (s i j) (t i j) (y i j) (b i j))
    (qp : ∀ i, 0< q i)
    (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) :
    Presented φ B (fun i => data dir tag (q i) (s i) (t i))
      (fun i => wt dir tag (s i) (t i)) := by
  refine ⟨?_,?_,items dir tag X x a,detVal dir tag x a,
    carry_items dir tag ez ex ea,carry_det dir tag ex ea,jac⟩
  · intro i c j
    cases j with
    | none => exact (show (q i:ℚ)≠0 by exact_mod_cast (qp i).ne')
    | some j => exact (g i j).entry_ne (c j)
  intro i c
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => (g i j).rate_ne (c j))

omit [CharZero K] [Fintype I] [DecidableEq I] in
lemma carry_vars (dir : Bool) (tag : I → Bool)
    (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (j : Option I) :
    φ (vars dir tag X x a j)=N u (fun i => vars dir tag (q i) (s i) (t i) j) := by
  cases j with
  | none => exact ez
  | some j =>
    cases dir
    · cases h : tag j
      · simpa only [vars,value,SigmaFork.value,h,Option.elim_some,ite_false,Bool.false_eq_true,Z] using ex j
      · simpa only [vars,value,SigmaFork.value,h,Option.elim_some,ite_false,Bool.false_eq_true,ite_true,Z] using ea j
    exact ex j

#print axioms presented
#print axioms carry_vars
end
end SigmaTwoDirections

/-! One common parameter and the free variable at each row generate all the state data. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
variable {dir : Bool} {f : I → Bool} {prev : I → I} {X : K} {x a : I → K}

lemma generate (g : Tree dir f prev X x a) (hx : ∀ i, x i≠0)
    (gen : IntermediateField.adjoin ℚ (insert X (Set.range (Sum.elim x a)))=⊤) :
    IntermediateField.adjoin ℚ (Set.range (vars dir f X x a))=⊤ := by
  let E := IntermediateField.adjoin ℚ (Set.range (vars dir f X x a))
  have hv (j) : vars dir f X x a j∈E := IntermediateField.subset_adjoin ℚ _ ⟨j,rfl⟩
  have h0 : X∈E := hv none
  have all (i) : x i∈E ∧ a i∈E := by
    have wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      have r := g i
      have v : value dir (f i) (x i) (a i)∈E := hv (some i)
      by_cases e : f i=true
      · rw [ite_eq_left e] at r
        have b : base dir (x i) (a i) ∈ E := r.symm ▸ h0
        rw [e] at v
        cases dir
        · exact ⟨b,v⟩
        · exact ⟨v,b⟩
      rw [ite_eq_right e] at r
      have v : x i ∈ E := by
        rw [Bool.eq_false_iff.mpr e] at v
        cases dir <;> exact v
      obtain ⟨u,w⟩ := ih (prev i) r.1
      have p : (x (prev i))^2∈E := by rw [sq]; exact E.mul_mem u u
      have t : nextVal (x (prev i)) (a (prev i))∈E :=
        E.add_mem (E.add_mem (E.mul_mem w (E.add_mem (E.add_mem p u) E.one_mem)) p) u
      have eq := (eq_div_iff (pow_ne_zero 2 (hx i))).mpr r.2
      exact ⟨v,eq.symm ▸ E.div_mem t (show x i^2∈E by rw [sq]; exact E.mul_mem v v)⟩
  apply top_unique
  rw [←gen,IntermediateField.adjoin_le_iff]
  intro t ht
  rcases Set.mem_insert_iff.mp ht with rfl | ⟨i,rfl⟩
  · exact h0
  cases i with
  | inl i => exact (all i).1
  | inr i => exact (all i).2

omit [LinearOrder I] [Fintype I] in
lemma build_basis (gen : IntermediateField.adjoin ℚ (Set.range (vars dir f X x a))=⊤)
    (ai : AlgebraicIndependent ℚ (vars dir f X x a)) :
    ∃ B : Basis (Option I) K Ω[K⁄ℚ], ∀ j, B j=dlog ℚ (vars dir f X x a j) := by
  have full : ⊤≤ Submodule.span K (Set.range (dlog ℚ ∘ vars dir f X x a)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  exact ⟨Basis.mk (li_dlog_iff.mpr ai) full,fun i => Basis.mk_apply _ _ i⟩

#print axioms generate
#print axioms build_basis
end
end SigmaTwoDirections

/-! A packet pays once for the common root and pays only the gap products at infinity. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I : Type} [LinearOrder I] [Fintype I]
variable {dir : Bool} {f : I → Bool} {prev : I → I} {shift : I → Option I} {m : ℕ}

def read (dir : Bool) (f : I → Bool) (v : Packet I) := vars dir f v.root v.x v.a

structure Valid (dir : Bool) (f : I → Bool) (prev : I → I) (shift : I → Option I)
    (m : ℕ) (v : Packet I) : Prop where
  level : 256≤ m
  pos : 0< v.root
  cap : v.root≤ m^5
  dp : 0< v.cost
  dvd : v.root∣v.cost
  da : ∀ i, f i=true → value dir (f i) (v.x i) (v.a i)∣v.cost
  tree : Tree dir f prev v.root v.x v.a
  row : ∀ i, Row dir (f i) m (v.x i) (v.a i) (v.y i) (v.b i)
  earlier : Before shift
  inc : Increasing shift (read dir f v)
  margin : m*(v.cost * mass (gaps shift (read dir f v))) ≤ (∏ i,v.y i)*mass (read dir f v)

variable {v : Packet I}

lemma Valid.pos_cap (g : Valid dir f prev shift m v) (i : I ⊕ I) :
    0< Sum.elim v.x v.a i ∧ Sum.elim v.x v.a i≤ m^5 := by
  cases i with
  | inl i => exact ⟨(g.row i).toCell.xp,(g.row i).toCell.x_cap⟩
  | inr i =>
    have t := (g.row i).toCell
    exact ⟨t.ap,(Nat.le_mul_of_pos_right _ (pow_pos t.xp 2)).trans t.cap⟩

lemma Valid.pos_in (g : Valid dir f prev shift m v) (i : Option I) :
    0< read dir f v i := by
  cases i with
  | none => exact g.pos
  | some j => exact lt_of_le_of_lt (Nat.zero_le _) (g.inc j)

lemma Valid.win (g : Valid dir f prev shift m v) :
    log (m:ℝ)≤ net shift (read dir f v) (∏ i, v.y i) v.cost :=
  SigmaParallelGaps.positive (lt_of_lt_of_le (by decide) g.level)
    (Finset.prod_pos (fun j _ => (g.row j).toCell.yp)) g.dp g.inc g.margin

#print axioms Valid.pos_cap
#print axioms Valid.pos_in
#print axioms Valid.win
end
end SigmaTwoDirections

/-! Transport the row system to a common finite-type model. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I : Type} [LinearOrder I] [Fintype I]
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {f : I → Bool} {prev : I → I} {dir : Bool} {shift : I → Option I} {m : ℕ → ℕ} {v : ℕ → Packet I}
variable {X : K} {x a : I → K}
variable (g : ∀ i, Valid dir f prev shift (m i) (v i))
variable (ez : φ X=N u (fun i => (v i).root))
variable (ex : ∀ j, φ (x j)=N u (fun i => (v i).x j))
variable (ea : ∀ j, φ (a j)=N u (fun i => (v i).a j))

include g ez ex ea in
lemma lift_tree : Tree dir f prev X x a := by
  intro j
  by_cases e : f j=true
  · rw [ite_eq_left e]
    apply φ.injective
    have h : φ (base dir (x j) (a j)) =
        N u (fun i => base dir ((v i).x j) ((v i).a j)) := by
      cases dir
      · exact ex j
      exact ea j
    rw [h,ez]
    apply congrArg (N u)
    funext i
    simpa only [ite_eq_left e] using (g i).tree j
  rw [ite_eq_right e]
  have t (i) : prev j< j ∧ (v i).a j*(v i).x j^2=
      nextVal ((v i).x (prev j)) ((v i).a (prev j)) := by
    simpa only [ite_eq_right e] using (g i).tree j
  refine ⟨(t 0).1,φ.injective ?_⟩
  have l := transport_point (s:=fun i => ((v i).x (prev j):ℚ))
    (t:=fun i => ((v i).a (prev j):ℚ)) (ex (prev j)) (ea (prev j)) .next
  rw [point] at l
  rw [map_mul,map_pow,ea,ex,←eval_state,l,N]
  apply congrArg (liftQ u)
  funext i
  rw [point,cast_next,(t i).2]

include g ex ea in
lemma lift_ok (j : I) (c : Chart) : point (x j) (a j) c≠0 := by
  apply nonzero (transport_point (s:=fun i => ((v i).x j:ℚ)) (t:=fun i => ((v i).a j:ℚ))
    (ex j) (ea j) c)
  exact fun i => ((g i).row j).toCell.point_ne c

#print axioms lift_tree
#print axioms lift_ok
end
end SigmaTwoDirections

/-! The positive logarithmic surplus rules out independence of all the free variables. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I : Type} [LinearOrder I] [Fintype I]
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {f : I → Bool} {prev : I → I} {dir : Bool} {shift : I → Option I} {m : ℕ → ℕ} {v : ℕ → Packet I}
variable {X : K} {x a : I → K}
variable (g : ∀ i, Valid dir f prev shift (m i) (v i))
variable (ez : φ X=N u (fun i => (v i).root))
variable (ex : ∀ j, φ (x j)=N u (fun i => (v i).x j))
variable (ea : ∀ j, φ (a j)=N u (fun i => (v i).a j))

variable [CharZero K] [Algebra.EssFiniteType ℚ K] {H : ℕ → ℝ}
include g ez ex ea

lemma dependent (model : Model H φ) (hv : ∀ i, H i≤5*log (m i:ℝ))
    (gen : IntermediateField.adjoin ℚ (insert X (Set.range (Sum.elim x a)))=⊤) :
    ¬AlgebraicIndependent ℚ (vars dir f X x a) := by
  intro ai
  have t := lift_tree g ez ex ea
  have ok := lift_ok g ex ea
  have nx : X≠0 := (map_ne_zero φ).mp (ez.symm ▸ N_ne u
    (y:=fun i => (v i).root) (fun i => (g i).pos))
  obtain ⟨B,hb⟩ := build_basis (generate t (fun i => ok i .base) gen) ai
  have chart := presented dir f (s:=fun i => (v i).x) (t:=fun i => (v i).a)
    (y:=fun i => (v i).y) (b:=fun i => (v i).b)
    (q:=fun i => (v i).root) (level:=m) B (diagonal t ok nx B hb)
    (fun i => (g i).row) (fun i => (g i).pos) ez ex ea
  have ev := carry_vars dir f (s:=fun i => (v i).x) (t:=fun i => (v i).a)
    (q:=fun i => (v i).root) ez ex ea
  let ε : ℝ := 1/20
  have he : 0< ε := by unfold ε;positivity
  have bound := estimate (p:=fun i => read dir f (v i)) (w:=fun i => ∏ j, (v i).y j)
    (d:=fun i => (v i).cost) chart model hb ev (fun i => (g i).pos_in) (g 0).earlier
    (fun i => (g i).inc) (fun i => (g i).dp)
    (fun i => local_bound (g i).row (g i).dvd (g i).da) he
  obtain ⟨i,⟨b,c⟩,p⟩ := ((bound.and ((Tiny.const model.lim (charge ℚ ℚ)) ε he)).and
    (model.lim.eventually (eventually_gt_atTop 0))).exists
  unfold ε at b c
  linarith only [b,c,p,(g i).win,hv i]

#print axioms dependent
end
end SigmaTwoDirections

/-! A single nonzero polynomial suffices for every admissible packet with these fixed incidence data. -/

namespace SigmaTwoDirections
noncomputable section
open Filter Module KaehlerDifferential OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded
open SigmaVojta
open scoped Classical
open SigmaUltralog ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaRank
open SigmaNear
open SigmaParallelGaps
open SigmaFork (paid toll toll_le kill_var Packet Equation substitute pull_back full_basis)

variable {I : Type} [LinearOrder I] [Fintype I]
variable {dir : Bool} {f : I → Bool} {prev : I → I} {shift : I → Option I}
variable {u : Ultrafilter ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}

theorem packet_limit (tm : Tendsto m u atTop) (g : ∀ i, Valid dir f prev shift (m i) (v i)) :
    ∃ P : Equation I, P≠0 ∧ ∀ᶠ i in u, substitute P (read dir f (v i))=0 := by
  let H := fun i => log ((m i^5:ℕ):ℝ)
  have tp : Tendsto (fun i => m i^5) u atTop :=
    tendsto_atTop_mono (fun i => Nat.le_self_pow (by decide : 5≠0) (m i)) tm
  have hl : Tendsto H u atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tp)
  have hv (i) : H i≤ 5*log (m i:ℝ) := by
    unfold H
    rw [Nat.cast_pow,Real.log_pow]
    norm_num

  let q := fun i => Sum.elim (v i).x (v i).a
  obtain ⟨K,r,cz,fg,φ,z,w,ez,ew,model,gen⟩ := makeModel hl (N u (fun i => (v i).root)) (Z u q)
    (bounded_input hl (fun i => (g i).pos)
      (fun i => log_le_nat (g i).pos (g i).cap))
    (fun j => bounded_input hl (X:=fun i => q i j) (fun i => ((g i).pos_cap j).1)
      (fun i => log_le_nat ((g i).pos_cap j).1 ((g i).pos_cap j).2))
  let x := fun j => w (Sum.inl j)
  let a := fun j => w (Sum.inr j)
  have eq : Sum.elim x a=w := by funext j;cases j <;> rfl
  have dep := dependent (x:=x) (a:=a) g ez (fun j => ew (Sum.inl j))
    (fun j => ew (Sum.inr j)) model hv (by rw [eq];exact gen)
  apply pull_back (φ:=φ) dep
  exact carry_vars dir f (s:=fun i => (v i).x) (t:=fun i => (v i).a)
    (q:=fun i => (v i).root) ez (fun j => ew (Sum.inl j)) (fun j => ew (Sum.inr j))

theorem eventual (dir : Bool) (f : I → Bool) (prev : I → I) (shift : I → Option I) :
    ∃ P : Equation I, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ v, Valid dir f prev shift m v →
      substitute P (read dir f v)=0 := by
  obtain ⟨r,hr⟩ := exists_surjective_nat (Equation I)
  let good (i : ℕ) := (Finset.range (i+1)).filter (fun j => r j≠0)
  let p (i : ℕ) := ∏ j ∈ good i, r j
  have np (i : ℕ) : p i≠0 :=
    Finset.prod_ne_zero_iff.mpr fun _ hj => (Finset.mem_filter.mp hj).2
  by_contra! fail
  choose m big v g missed using fun i : ℕ => fail (p i) (np i) i
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have tl : Tendsto (fun i : ℕ => i) (u : Filter ℕ) atTop := by
    change Filter.map id (u : Filter ℕ) ≤ (atTop : Filter ℕ)
    rw [Filter.map_id]
    exact Ultrafilter.of_le _
  have tm : Tendsto m u atTop := tendsto_atTop_mono (fun i => (big i).le) tl
  obtain ⟨P,nP,eq⟩ := packet_limit tm g
  obtain ⟨j,rfl⟩ := hr P
  obtain ⟨i,w,l⟩ := (eq.and (tl.eventually (eventually_ge_atTop j))).exists
  have goodj : j∈good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le l),nP⟩
  apply missed i
  unfold substitute p
  rw [map_prod]
  exact Finset.prod_eq_zero goodj w

def sliceAt (I : Type) (n : ℕ) : Equation I :=
  MvPolynomial.X none - MvPolynomial.C (n:ℚ)

theorem constraint (dir : Bool) (f : I → Bool) (prev : I → I) (shift : I → Option I) :
    ∃ P : Equation I, P≠0 ∧ ∀ m v, Valid dir f prev shift m v → substitute P (read dir f v)=0 := by
  obtain ⟨P,np,L,hp'⟩ := eventual dir f prev shift
  let R := Finset.range (L^5+1)
  have nz (n : ℕ) : sliceAt I n≠0 := by
    intro e
    have z := congrArg (MvPolynomial.eval (fun _ => (n:ℚ)+1)) e
    simp [sliceAt] at z
  refine ⟨P*∏ n ∈ R, sliceAt I n,mul_ne_zero np
    (Finset.prod_ne_zero_iff.mpr fun n _ => nz _),?_⟩
  intro m v g
  rw [substitute,map_mul,mul_eq_zero]
  by_cases hi : L< m
  · exact Or.inl (hp' m hi v g)
  right
  have z : v.root∈R := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (g.cap.trans (Nat.pow_le_pow_left (le_of_not_gt hi) _)))
  rw [map_prod]
  apply Finset.prod_eq_zero z
  simp [sliceAt,read,vars]

#print axioms packet_limit
#print axioms eventual
#print axioms constraint
end
end SigmaTwoDirections
