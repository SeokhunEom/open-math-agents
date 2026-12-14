import SigmaRankAll

/-! At a common first prime, differentiate the first output in the direction of its cofactor. -/

namespace SigmaFork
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

variable {x a y b n : ℕ} {P : FinPlace ℚ}

def entry {T : Type} [Field T] (free : Bool) (x a : T) (j : Chart) : T :=
  if free then match j with
    | .next => nextVal x a
    | _ => a
  else point x a j

def rate {T : Type} [Field T] (free : Bool) (x a : T) (j : Chart) : T :=
  if free then match j with
    | .next => a*(x^2+x+1)/nextVal x a
    | _ => 1
  else factor x a j

structure Row (f : Bool) (n x a y b : ℕ)  : Prop extends Cell n x a y b where
  distinct : f=true → y≠a

variable {f : Bool}

lemma Row.entry_ne (g : Row f n x a y b) (j : Chart) : entry f (x:ℚ) (a:ℚ) j ≠0 := by
  cases f
  · exact g.toCell.point_ne j
  have h : (a:ℚ)≠0 := by exact_mod_cast g.toCell.ap.ne'
  cases j
  · exact h
  · exact h
  · exact g.toCell.point_ne .next
  · exact h

lemma Row.rate_ne (g : Row f n x a y b) (j : Chart) : rate f (x:ℚ) (a:ℚ) j ≠0 := by
  cases f
  · exact g.toCell.factor_ne j
  have h : (a:ℚ)≠0 := by exact_mod_cast g.toCell.ap.ne'
  cases j
  · exact one_ne_zero
  · exact one_ne_zero
  · exact div_ne_zero (mul_ne_zero h (by positivity)) (g.toCell.point_ne .next)
  · exact one_ne_zero

#print axioms Row.entry_ne
#print axioms Row.rate_ne
end
end SigmaFork

/-! At a place over the new square base the new column gains two orders against at most one support cost. -/

namespace SigmaFork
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

variable {x a y b n : ℕ} {P : FinPlace ℚ}

lemma Row.coprime (g : Row true n x a y b) : y.Coprime (a*(x^2+x+1)) := by
  refine ((Nat.coprime_primes g.py g.pa).mpr (g.distinct rfl)).mul_right ?_
  apply g.py.coprime_iff_not_dvd.mpr
  intro d
  have t : y∣b*y^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2≠0)) _
  have s : y∣b*y^2+1 := by
    rw [g.eq,show nextVal x a+1=(a+1)*(x^2+x+1) by unfold nextVal;ring]
    exact dvd_mul_of_dvd_right d _
  exact g.py.not_dvd_one ((Nat.dvd_add_right t).mp s)

lemma Row.earn (g : Row true n x a y b) (pos : 0< ord P (y:ℤ)) :
    ord P (y:ℤ)+fee (entry true (x:ℚ) a .next) P.place ≤
      log (P.abv (rate true (x:ℚ) a .next)) := by
  have h := g.toCell
  have u := unit_nat pos (Nat.mul_pos h.ap (by positivity : 0< x^2+x+1)) g.coprime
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
  change _ ≤ log (P.abv ((a:ℚ)*(x^2+x+1)/nextVal (x:ℚ) a))
  push_cast at u
  rw [cast_next,h.next,map_div₀,u,Real.log_div one_ne_zero p.ne',
    Real.log_one,zero_sub,←Int.cast_natCast (R:=ℚ) (b*y^2)]
  change _ ≤ ord P ((b*y^2:ℕ):ℤ)
  rw [Nat.cast_mul,Nat.cast_pow,z]
  linarith [fee_bound (entry true (x:ℚ) a .next) P.place,ord.nonneg P (b:ℤ)]

#print axioms Row.coprime
#print axioms Row.earn
end
end SigmaFork

/-! Charge all initial cofactors to one integer. At a place of its support the penalty is already covered. -/

namespace SigmaFork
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

variable {x a y b n : ℕ} {P : FinPlace ℚ}

variable {f : Bool} {d : ℕ}
def toll (P : FinPlace ℚ) (d : ℕ) (z : ℚ) :=
  if P.abv (d:ℚ)=1 then fee z P.place else 0

lemma toll_le (P : FinPlace ℚ) (d : ℕ) (z : ℚ) : toll P d z ≤ fee z P.place := by
  unfold toll
  split
  · exact le_rfl
  · exact fee_nn ..

lemma Row.pick (g : Row f n x a y b) (div : f=true → a∣d) (P : FinPlace ℚ) :
    ∃ j, ord P (y:ℤ)+toll P d (entry f (x:ℚ) a j) ≤
      log (P.abv (rate f (x:ℚ) a j)) := by
  cases f
  · obtain ⟨j,h⟩ := g.toCell.price P
    exact ⟨j,(add_le_add_right (toll_le P d _) _).trans h⟩
  by_cases h : 0< ord P (y:ℤ)
  · exact ⟨.next,(add_le_add_right (toll_le P d _) _).trans (g.earn h)⟩
  refine ⟨.base,?_⟩
  have z : toll P d (a:ℚ)=0 := by
    unfold toll
    split
    · rename_i u
      exact fee_zero (v:=P.place) (unit_dvd P (div rfl) u)
    · rfl
  change ord P (y:ℤ)+toll P d (a:ℚ)≤ log (P.abv 1)
  rw [z,add_zero,map_one,Real.log_one]
  exact le_of_not_gt h

lemma paid {I : Type} [Fintype I] (P : FinPlace ℚ) (w : Option I → ℚ)
    (ok : P.abv (d:ℚ)=1 → P.abv (w none)=1) :
    penalty P.place w ≤ fee (d:ℚ) P.place + ∑ i, toll P d (w (some i)) := by
  by_cases h : P.abv (d:ℚ)=1
  · simpa only [toll,ite_eq_left h] using sum_fees P w ok
  simp only [toll,ite_eq_right h,Finset.sum_const_zero,add_zero]
  rw [fee_eq (v:=P.place) h]
  exact penalty_le ..

#print axioms toll_le
#print axioms Row.pick
#print axioms paid
end
end SigmaFork

/-! Combine the common root with arbitrarily many columns and sum the inequalities over places. -/

namespace SigmaFork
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

variable {I : Type} [Fintype I] {X d n : ℕ}
variable {x a y b : I → ℕ} {f : I → Bool}

def items {T : Type} [Field T] (f : I → Bool) (X : T) (x a : I → T)
    (c : I → Chart) (j : Option I) : T :=
  j.elim X (fun i => entry (f i) (x i) (a i) (c i))

def detVal {T : Type} [Field T] (f : I → Bool) (x a : I → T) (c : I → Chart) : T :=
  ∏ i, rate (f i) (x i) (a i) (c i)

def data (f : I → Bool) (X : ℕ) (x a : I → ℕ) :=
  items f (X:ℚ) (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

def wt (f : I → Bool) (x a : I → ℕ) :=
  detVal f (fun i => (x i:ℚ)) (fun i => (a i:ℚ))

lemma gather (g : ∀ i, Row (f i) n (x i) (a i) (y i) (b i)) (dvd : X∣d) (da : ∀ i, f i=true → a i∣d) (v : FinPlace ℚ) :
    ∃ c, ord v (↑(∏ i, y i):ℤ)-fee (d:ℚ) v.place ≤
      log (v.abv (wt f x a c))-penalty v.place (data f X x a c) := by
  choose c hc using fun i => (g i).pick (da i) v
  refine ⟨c,?_⟩
  have p := paid v (data f X x a c) (unit_dvd v dvd)
  have z := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (show
    ord v (y i)+toll v d (data f X x a c (some i)) ≤
      log (v.abv (rate (f i) (x i:ℚ) (a i) (c i))) from hc i)
  rw [Finset.sum_add_distrib] at z
  unfold wt detVal
  rw [ord_prod v (fun i => (g i).toCell.yp),map_prod,Real.log_prod]
  · linarith only [p,z]
  intro i _
  exact (v.abv.pos ((g i).rate_ne (c i))).ne'

lemma local_bound (g : ∀ i, Row (f i) n (x i) (a i) (y i) (b i)) (dvd : X∣d) (da : ∀ i, f i=true → a i∣d)
    (v : Place ℚ) : ∃ c, benefit (∏ i, y i) d 1 v ≤
      log (v.abv (wt f x a c))-penalty v (data f X x a c) := by
  let w := ∏ i, y i
  cases v with
  | inf v =>
    refine ⟨fun _ => .base,?_⟩
    have z : wt f x a (fun _ => .base)=1 := by simp [wt,detVal,rate,factor]
    unfold benefit
    rw [arch_eq (by exact (show (Place.inf v).IsInf from rfl)),
      ← Int.cast_natCast (R:=ℚ) w,inf_log,Int.cast_natCast,sub_self,zero_add,z]
    exact sub_le_sub_left (le_trans (penalty_le ..) (fee_nn ..)) _
  | fin v =>
    unfold benefit
    rw [arch_eq_zero (by exact (show ¬(Place.fin v).IsInf from by intro h; cases h)),
      zero_sub,map_one,Real.log_one,add_zero,←Int.cast_natCast (R:=ℚ) w]
    exact gather g dvd da v

lemma total_bound (g : ∀ i, Row (f i) n (x i) (a i) (y i) (b i)) (dvd : X∣d) (da : ∀ i, f i=true → a i∣d)
    (xp : 0< X) (dp : 0< d) (L : ℝ)
    (h : ∀ sel : Place ℚ → I → Chart, ∑ᶠ v : Place ℚ, v.weight *
      (log (v.abv (wt f x a (sel v))) - penalty v (data f X x a (sel v))) ≤ L) :
    profit d y ≤ L := by
  apply select_bound (data f X x a) (wt f x a) _ dp (local_bound g dvd da) L h
  intro c j
  cases j with
  | none => exact (show (X:ℚ)≠0 by exact_mod_cast xp.ne')
  | some i => exact (g i).entry_ne (c i)

#print axioms gather
#print axioms local_bound
#print axioms total_bound
end
end SigmaFork

/-! For a first column the square base is fixed. Later columns fix the preceding state. -/

namespace SigmaFork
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

variable {K : Type} [Field K] [CharZero K] {x a : K}

variable (δ : Derivation ℚ K K)

lemma free_diff (z : δ x=0) : δ (nextVal x a)=(x^2+x+1)*δ a := by
  unfold nextVal
  simp only [map_add,δ.leibniz,δ.leibniz_pow,δ.map_one_eq_zero,nsmul_eq_mul,smul_eq_mul,z]
  ring

def value {T : Type} (f : Bool) (x a : T) := if f then a else x
def fixed {T : Type} [CommRing T] (f : Bool) (x a : T) := if f then x else a*x^2

lemma column {f : Bool} (ok : ∀ j, point x a j≠0) (kill : δ (fixed f x a)=0) (j : Chart) :
    ld δ (entry f x a j)=rate f x a j*ld δ (value f x a) := by
  cases f
  · exact diff_point δ ok kill j
  have h : δ x=0 := kill
  have ha : a≠0 := ok .other
  have hn : nextVal x a ≠0 := ok .next
  cases j with
  | next =>
    change ld δ (nextVal x a)=a*(x^2+x+1)/nextVal x a*ld δ a
    rw [ld,free_diff δ h,ld]
    field_simp
  | _ => exact (one_mul (ld δ a)).symm

#print axioms free_diff
#print axioms column
end
end SigmaFork

/-! A row may begin a branch at the same prime, or continue from any strictly earlier output. -/

namespace SigmaFork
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

variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
variable {f : I → Bool} {prev : I → I} {X : K} {x a : I → K}

def Tree {T : Type} [CommSemiring T] (f : I → Bool) (prev : I → I) (X : T)
    (x a : I → T) : Prop :=
  ∀ j, if f j then x j=X else
    prev j< j ∧ a j*x j^2=nextVal (x (prev j)) (a (prev j))

def vars {T : Type} (f : I → Bool) (X : T) (x a : I → T) (o : Option I) :=
  o.elim X (fun j => value (f j) (x j) (a j))

variable (δ : Derivation ℚ K K)
lemma both {e : Bool} {p q : K} (hp : p≠0) (hq : q≠0)
    (h : δ (fixed e p q)=0) (v : δ (value e p q)=0) : δ p=0 ∧ δ q=0 := by
  cases e
  · have t : δ p=0 := v
    have z := at_fixed δ hp hq h
    rw [ld,ld,t,zero_div,mul_zero,div_eq_zero_iff] at z
    exact ⟨t,z.resolve_right hq⟩
  · exact ⟨h,v⟩

lemma frozen (g : Tree f prev X x a) (ok : ∀ j l, point (x j) (a j) l ≠ 0)
    (h : δ X=0) (i : I) (v : ∀ t, t< i → δ (value (f t) (x t) (a t))=0) :
    δ (fixed (f i) (x i) (a i))=0 := by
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
    obtain ⟨u,w⟩ := both δ (p:=x (prev i)) (q:=a (prev i)) (ok (prev i) .base) (ok (prev i) .other) p (v _ r.1)
    rw [r.2,free_diff δ u,w,mul_zero]

#print axioms both
#print axioms frozen
end
end SigmaFork

/-! The logarithmic Jacobian is triangular in any ordering respecting the parent relation. -/

namespace SigmaFork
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

variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
variable {f : I → Bool} {prev : I → I} {X : K} {x a : I → K}

lemma kill_var (L : Ω[K⁄ℚ] →ₗ[K] K) {t : K} (nt : t≠0) (z : L (dlog ℚ t)=0) :
    L.compDer (D ℚ K) t=0 := by
  rw [coord_ld,ld,div_eq_zero_iff] at z
  exact z.resolve_right nt

lemma diagonal (g : Tree f prev X x a) (ok : ∀ j l, point (x j) (a j) l ≠0)
    (n : X≠0) (B : Basis (Option I) K Ω[K⁄ℚ])
    (hb : ∀ j, B j=dlog ℚ (vars f X x a j)) (c : I → Chart) :
    B.det (fun j => dlog ℚ (items f X x a c j))=detVal f x a c := by
  apply tri B _ _ (hb none).symm
  intro i j le
  let L := B.coord (some i)
  have z : L (dlog ℚ X)=0 := by
    change L (dlog ℚ (vars f X x a none))=0
    rw [←hb]
    simp [L,Basis.coord_apply]
  have r := frozen _ g ok (kill_var L n z) j (by
    intro t lt
    have ne := (lt_of_lt_of_le lt le).ne
    apply kill_var L
    · unfold value
      split
      · exact ok t .other
      · exact ok t .base
    change L (dlog ℚ (vars f X x a (some t)))=0
    rw [←hb]
    simp [L,Basis.coord_apply,ne])
  rw [hb]
  change L (dlog ℚ (entry (f j) (x j) (a j) (c j)))=
    _ * L (dlog ℚ (value (f j) (x j) (a j)))
  rw [coord_ld,coord_ld,column _ (ok j) r]

#print axioms kill_var
#print axioms diagonal
end
end SigmaFork

/-! Transport the two kinds of charts through the evaluation homomorphism. -/

namespace SigmaFork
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

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : K} {s t : ℕ → ℚ}

lemma carry_entry (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (f : Bool) (j : Chart) :
    φ (entry f x a j)=liftQ u (fun i => entry f (s i) (t i) j) := by
  cases f
  · exact transport_point ex ea j
  cases j with
  | next => exact transport_point ex ea .next
  | _ => exact ea

lemma carry_rate (ex : φ x=liftQ u s) (ea : φ a=liftQ u t) (f : Bool) (j : Chart) :
    φ (rate f x a j)=liftQ u (fun i => rate f (s i) (t i) j) := by
  cases f
  · exact transport_factor ex ea j
  have e : φ 1=liftQ u 1 := by simp
  cases j with
  | next =>
    change φ (a*(x^2+x+1)/nextVal x a)=liftQ u (t*(s^2+s+1)/nextVal s t)
    simp only [map_div₀,nextVal,map_pow,map_mul,map_add,map_one,ex,ea,liftQ,mk_div]
  | _ => exact e

#print axioms carry_entry
#print axioms carry_rate
end
end SigmaFork

/-! Transport the entire list and its product of slopes. -/

namespace SigmaFork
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

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ} {f : I → Bool}

lemma carry_items (f : I → Bool) (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) (j : Option I) :
    φ (items f X x a c j)=liftQ u (fun i => data f (q i) (s i) (t i) c j) := by
  cases j with
  | none => exact ez
  | some j =>
    exact carry_entry (s:=fun i => (s i j:ℚ)) (t:=fun i => (t i j:ℚ))
      (ex j) (ea j) (f j) (c j)

lemma carry_det (f : I → Bool) [Fintype I] (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) (c : I → Chart) :
    φ (detVal f x a c)=liftQ u (fun i => wt f (s i) (t i) c) := by
  have e : (fun i => wt f (s i) (t i) c)=
      ∏ j, (fun i => rate (f j) (s i j:ℚ) (t i j:ℚ) (c j)) := by
    funext i
    rw [Finset.prod_apply]
    rfl
  rw [detVal,map_prod,e,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  exact carry_rate (ex j) (ea j) (f j) (c j)

#print axioms carry_items
#print axioms carry_det
end
end SigmaFork

/-! Apply the unbounded relative Jacobian estimate in the finite-type model. -/

namespace SigmaFork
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

variable {I K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {x a : I → K} {s t : ℕ → I → ℕ}
variable {X : K} {q : ℕ → ℕ} {f : I → Bool}

variable [CharZero K] [Fintype I] [DecidableEq I]
variable {H : ℕ → ℝ} {d level : ℕ → ℕ} {y b : ℕ → I → ℕ}

theorem combined (tag : I → Bool) [Algebra.EssFiniteType ℚ K]
    (model : Model H φ) (B : Basis (Option I) K Ω[K⁄ℚ])
    (jac : ∀ c, B.det (fun j => dlog ℚ (items tag X x a c j))=detVal tag x a c)
    (g : ∀ i j, Row (tag j) (level i) (s i j) (t i j) (y i j) (b i j))
    (dp : ∀ i, 0< d i) (qp : ∀ i, 0< q i) (dvd : ∀ i, q i∣d i)
    (da : ∀ i j, tag j=true → t i j∣d i)
    (ez : φ X=N u q) (ex : ∀ j, φ (x j)=Z u s j)
    (ea : ∀ j, φ (a j)=Z u t j) {ε : ℝ} (he : 0< ε) :
    ∀ᶠ i in u, profit (d i) (y i) ≤ charge ℚ ℚ + ε*H i := by
  let f := items tag X x a
  let J := detVal tag x a
  have hf (c j) : f c j≠0 := by
    apply nonzero (carry_items tag ez ex ea c j)
    intro i
    cases j with
    | none => exact (show (q i:ℚ)≠0 by exact_mod_cast (qp i).ne')
    | some j => exact (g i j).entry_ne (c j)
  have hj (c) : J c≠0 := by
    apply nonzero (carry_det tag ex ea c)
    intro i
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => (g i j).rate_ne (c j))
  have ht := fun z => mem_bddHeight.mp (model.ht z)
  have hd : ∃ l : ℕ, ∀ _ : ℕ, finrank ℚ ℚ ≤ l := ⟨_,fun _ => le_rfl⟩
  have ne : Nonempty (I → Chart) := ⟨fun _ => .base⟩
  have bound := relativeJacobianBound (F:=fun _ => ℚ) (E:=fun _ => ℚ)
    (eval_quot φ) hd model.lim (cheap_Q model.lim) ht B f hf J (fun c => (jac c).symm) hj he
  have ev : ∀ᶠ i in u, ∀ c, wt tag (s i) (t i) c=(φ (J c)).rep i :=
    eventually_all.mpr fun c => mk_eq_iff.mp (carry_det tag ex ea c).symm
  have ef : ∀ᶠ i in u, ∀ c j, data tag (q i) (s i) (t i) c j=(φ (f c j)).rep i :=
    eventually_all.mpr fun c => eventually_all.mpr fun j =>
      mk_eq_iff.mp (carry_items tag ez ex ea c j).symm
  filter_upwards [ev,ef,bound] with i aj ax h
  apply total_bound (g i) (dvd i) (da i) (qp i) (dp i)
  intro sel
  simpa only [←aj,←ax] using h sel

#print axioms combined
end
end SigmaFork

/-! After the root, one coordinate per row generates both lists of inputs by rational operations. -/

namespace SigmaFork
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

variable {I K : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
variable {f : I → Bool} {prev : I → I} {X : K} {x a : I → K}

lemma generate (g : Tree f prev X x a) (hx : ∀ i, x i≠0)
    (gen : IntermediateField.adjoin ℚ (insert X (Set.range (Sum.elim x a)))=⊤) :
    IntermediateField.adjoin ℚ (Set.range (vars f X x a))=⊤ := by
  let E := IntermediateField.adjoin ℚ (Set.range (vars f X x a))
  have hv (j) : vars f X x a j∈E := IntermediateField.subset_adjoin ℚ _ ⟨j,rfl⟩
  have h0 : X∈E := hv none
  have all (i) : x i∈E ∧ a i∈E := by
    have wf : WellFounded ((· < ·) : I → I → Prop) := wellFounded_lt
    induction i using wf.induction with
    | h i ih =>
      have r := g i
      have v : value (f i) (x i) (a i)∈E := hv (some i)
      unfold value at v
      by_cases e : f i=true
      · rw [ite_eq_left e] at v r
        exact ⟨r.symm ▸ h0,v⟩
      rw [ite_eq_right e] at v r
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
lemma full_basis (gen : IntermediateField.adjoin ℚ (Set.range (vars f X x a))=⊤)
    (ai : AlgebraicIndependent ℚ (vars f X x a)) :
    ∃ B : Basis (Option I) K Ω[K⁄ℚ], ∀ j, B j=dlog ℚ (vars f X x a j) := by
  have full : ⊤≤ Submodule.span K (Set.range (dlog ℚ ∘ vars f X x a)) := by
    rw [Set.range_comp,span_dlog_eq]
    exact (dSpan_eq_top.mpr (by rw [gen];exact top_unique (IntermediateField.le_acl _))).ge
  exact ⟨Basis.mk (li_dlog_iff.mpr ai) full,fun i => Basis.mk_apply _ _ i⟩

#print axioms generate
#print axioms full_basis
end
end SigmaFork

/-! A numerical packet has a fixed schedule and a power margin between the earned product and the initial radical. -/

namespace SigmaFork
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

variable {I : Type} [LinearOrder I] [Fintype I]
variable {f : I → Bool} {prev : I → I} {h m : ℕ}

structure Packet (I : Type) where
  root : ℕ
  cost : ℕ
  x : I → ℕ
  a : I → ℕ
  y : I → ℕ
  b : I → ℕ

structure Valid (f : I → Bool) (prev : I → I) (h m : ℕ) (v : Packet I) : Prop where
  level : 256≤ m
  pos : 0< v.root
  cap : v.root≤ m^5
  dp : 0< v.cost
  dvd : v.root∣v.cost
  da : ∀ i, f i=true → v.a i∣v.cost
  tree : Tree f prev v.root v.x v.a
  row : ∀ i, Row (f i) m (v.x i) (v.a i) (v.y i) (v.b i)
  margin : m*(rad v.cost)^h≤(∏ i,v.y i)^h

variable {v : Packet I}

lemma Valid.pos_cap (g : Valid f prev h m v) (i : I ⊕ I) :
    0< Sum.elim v.x v.a i ∧ Sum.elim v.x v.a i≤ m^5 := by
  cases i with
  | inl i => exact ⟨(g.row i).toCell.xp,(g.row i).toCell.x_cap⟩
  | inr i =>
    have t := (g.row i).toCell
    exact ⟨t.ap,(Nat.le_mul_of_pos_right _ (pow_pos t.xp 2)).trans t.cap⟩

lemma Valid.win (g : Valid f prev h m v) :
    log (m:ℝ)≤(h:ℝ)*profit v.cost v.y := by
  have p : 0< m := lt_of_lt_of_le (by decide) g.level
  have q : 0< rad v.cost := Nat.radical_pos v.cost
  have l := log_le_nat (Nat.mul_pos p (pow_pos q h)) g.margin
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow] at l
  unfold profit
  linarith

#print axioms Valid.pos_cap
#print axioms Valid.win
end
end SigmaFork

/-! The parent equations and the nonzero chart entries hold in the finite-type field. -/

namespace SigmaFork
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

variable {I : Type} [LinearOrder I] [Fintype I]
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {f : I → Bool} {prev : I → I} {h : ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}
variable {X : K} {x a : I → K}
variable (g : ∀ i, Valid f prev h (m i) (v i))
variable (ez : φ X=N u (fun i => (v i).root))
variable (ex : ∀ j, φ (x j)=N u (fun i => (v i).x j))
variable (ea : ∀ j, φ (a j)=N u (fun i => (v i).a j))

include g ez ex ea in
lemma lift_tree : Tree f prev X x a := by
  intro j
  by_cases e : f j=true
  · rw [ite_eq_left e]
    apply φ.injective
    rw [ex,ez]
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
end SigmaFork

/-! A power margin in the numerical products excludes algebraic independence in every unbounded family. -/

namespace SigmaFork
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

variable {I : Type} [LinearOrder I] [Fintype I]
variable {K : Type} [Field K] {u : Ultrafilter ℕ} {φ : K →+* U u}
variable {f : I → Bool} {prev : I → I} {h : ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}
variable {X : K} {x a : I → K}
variable (g : ∀ i, Valid f prev h (m i) (v i))
variable (ez : φ X=N u (fun i => (v i).root))
variable (ex : ∀ j, φ (x j)=N u (fun i => (v i).x j))
variable (ea : ∀ j, φ (a j)=N u (fun i => (v i).a j))

variable [CharZero K] [Algebra.EssFiniteType ℚ K] {H : ℕ → ℝ}
include g ez ex ea

lemma dependent (hp : 0< h) (model : Model H φ) (hv : ∀ i, H i≤5*log (m i:ℝ))
    (gen : IntermediateField.adjoin ℚ (insert X (Set.range (Sum.elim x a)))=⊤) :
    ¬AlgebraicIndependent ℚ (vars f X x a) := by
  intro ai
  have t := lift_tree g ez ex ea
  have ok := lift_ok g ex ea
  have nx : X≠0 := (map_ne_zero φ).mp (ez.symm ▸ N_ne u
    (y:=fun i => (v i).root) (fun i => (g i).pos))
  obtain ⟨B,hb⟩ := full_basis (generate t (fun i => ok i .base) gen) ai
  have hr : 0<(h:ℝ) := by exact_mod_cast hp
  let ε : ℝ := 1/(20*h)
  have he : 0<ε := by unfold ε;positivity
  have bound := combined f (s:=fun i => (v i).x) (t:=fun i => (v i).a)
    (y:=fun i => (v i).y) (b:=fun i => (v i).b) (d:=fun i => (v i).cost)
    (q:=fun i => (v i).root) (level:=m) model B (diagonal t ok nx B hb)
    (fun i => (g i).row) (fun i => (g i).dp) (fun i => (g i).pos)
    (fun i => (g i).dvd) (fun i => (g i).da) ez ex ea he
  obtain ⟨i,⟨b,c⟩,p⟩ := ((bound.and ((Tiny.const model.lim (charge ℚ ℚ)) ε he)).and
    (model.lim.eventually (eventually_gt_atTop 0))).exists
  have s := mul_le_mul_of_nonneg_left (b.trans (add_le_add_left c _)) hr.le
  have k : (h:ℝ)*(ε*H i+ε*H i)=H i/10 := by unfold ε;field_simp;ring
  rw [k] at s
  linarith [(g i).win,hv i]

#print axioms dependent
end
end SigmaFork

/-! Polynomial substitution commutes with evaluation in the ultraproduct. -/

namespace SigmaFork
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

variable {I K : Type} [Field K] [CharZero K] {u : Ultrafilter ℕ} {φ : K →+* U u}

def substitute (P : MvPolynomial I ℚ) (w : I → ℕ) :=
  MvPolynomial.eval (fun j => (w j:ℚ)) P

variable {v : I → K} {w : ℕ → I → ℕ}

lemma carry_poly (P : MvPolynomial I ℚ) (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    φ (MvPolynomial.aeval v P)=liftQ u (fun i => substitute P (w i)) := by
  let f : I → ℕ → ℚ := fun j i => (w i j:ℚ)
  have app (i : ℕ) : MvPolynomial.aeval f P i=substitute P (w i) := by
    let π := Pi.evalRingHom (fun _ => ℚ) i
    have h := DFunLike.congr_fun (MvPolynomial.comp_aeval f π.toRatAlgHom) P
    rw [AlgHom.comp_apply,MvPolynomial.aeval_eq_eval] at h
    exact h
  have v1 := DFunLike.congr_fun (MvPolynomial.comp_aeval v φ.toRatAlgHom) P
  have v2 := DFunLike.congr_fun (MvPolynomial.comp_aeval f (liftQ u).toRatAlgHom) P
  have eq : (fun j => φ.toRatAlgHom (v j))=(fun j => (liftQ u).toRatAlgHom (f j)) :=
    funext ev
  rw [eq,←v2,AlgHom.comp_apply] at v1
  rw [←funext app]
  exact v1

lemma pull_back (dep : ¬AlgebraicIndependent ℚ v)
    (ev : ∀ j, φ (v j)=liftQ u (fun i => (w i j:ℚ))) :
    ∃ P : MvPolynomial I ℚ, P≠0 ∧ ∀ᶠ i in u, substitute P (w i)=0 := by
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨P,h,n⟩ := dep
  refine ⟨P,n,mk_eq_zero.mp ?_⟩
  change liftQ u (fun i => substitute P (w i))=0
  rw [←carry_poly P ev,h,map_zero]

#print axioms carry_poly
#print axioms pull_back
end
end SigmaFork

/-! A nonzero polynomial vanishes on an ultrafilter-large set along any unbounded sequence of packets. -/

namespace SigmaFork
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

variable {I : Type} [LinearOrder I] [Fintype I]
variable {f : I → Bool} {prev : I → I} {h : ℕ}

abbrev Equation (I : Type) := MvPolynomial (Option I) ℚ
def read (f : I → Bool) (v : Packet I) := vars f v.root v.x v.a

variable {u : Ultrafilter ℕ} {m : ℕ → ℕ} {v : ℕ → Packet I}

theorem packet_limit (hp : 0< h) (tm : Tendsto m u atTop) (g : ∀ i, Valid f prev h (m i) (v i)) :
    ∃ P : Equation I, P≠0 ∧ ∀ᶠ i in u, substitute P (read f (v i))=0 := by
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
    (fun j => ew (Sum.inr j)) hp model hv (by rw [eq];exact gen)
  apply pull_back (φ:=φ) dep
  intro j
  cases j with
  | none => exact ez
  | some j =>
    change φ (value (f j) (x j) (a j))=liftQ u
      (fun i => ((value (f j) ((v i).x j) ((v i).a j):ℕ):ℚ))
    cases f j
    · exact ew (Sum.inl j)
    · exact ew (Sum.inr j)

#print axioms packet_limit
end
end SigmaFork

/-! A finite product covers all unbounded examples. Small roots take care of the remaining bounded scales. -/

namespace SigmaFork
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

variable {I : Type} [LinearOrder I] [Fintype I]
variable {f : I → Bool} {prev : I → I} {h : ℕ}

theorem eventual (f : I → Bool) (prev : I → I) (hp : 0< h) :
    ∃ P : Equation I, P≠0 ∧ ∃ L : ℕ, ∀ m> L, ∀ v, Valid f prev h m v →
      substitute P (read f v)=0 := by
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
  obtain ⟨P,nP,eq⟩ := packet_limit hp tm g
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

theorem constraint (f : I → Bool) (prev : I → I) (hp : 0< h) :
    ∃ P : Equation I, P≠0 ∧ ∀ m v, Valid f prev h m v → substitute P (read f v)=0 := by
  obtain ⟨P,np,L,hp'⟩ := eventual f prev hp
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

#print axioms eventual
#print axioms constraint
end
end SigmaFork

/-! Specialize to two arms, each with two steps. The cofactor at the last output need only be positive. -/

namespace SigmaFork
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

structure Arm where
  a : ℕ
  y : ℕ
  b : ℕ
  z : ℕ
  c : ℕ

def Fits (m x : ℕ) (r : Arm) :=
  Row true m x r.a r.y r.b ∧ Row false m r.y r.b r.z r.c

def tag : Fin 4 → Bool := ![true,false,true,false]
def parent : Fin 4 → Fin 4 := ![0,0,2,2]

def fork (x : ℕ) (r s : Arm) : Packet (Fin 4) where
  root := x
  cost := x*r.a*s.a
  x := ![x,r.y,x,s.y]
  a := ![r.a,r.b,s.a,s.b]
  y := ![r.y,r.z,s.y,s.z]
  b := ![r.b,r.c,s.b,s.c]

variable {m x h : ℕ} {r s : Arm}

lemma good_pair (pr : Fits m x r) (ps : Fits m x s)
    (gain : m*(x*r.a*s.a)^h≤(r.y*r.z*s.y*s.z)^h) : Valid tag parent h m (fork x r s) := by
  have a := pr.1.toCell
  have b := ps.1.toCell
  have dp := Nat.mul_pos (Nat.mul_pos a.xp a.ap) b.ap
  refine ⟨a.level,a.xp,a.x_cap,dp,dvd_mul_of_dvd_left (dvd_mul_right x r.a) s.a,?_,?_,?_,?_⟩
  · intro i
    fin_cases i
    · exact fun _ => dvd_mul_of_dvd_left (dvd_mul_left r.a x) s.a
    · exact fun e => False.elim (Bool.false_ne_true e)
    · exact fun _ => dvd_mul_left s.a _
    · exact fun e => False.elim (Bool.false_ne_true e)
  · intro i
    fin_cases i
    · exact (show x=x from rfl)
    · exact (show (0:Fin 4)<1 ∧ r.b*r.y^2=nextVal x r.a from ⟨by decide,a.eq⟩)
    · exact (show x=x from rfl)
    · exact (show (2:Fin 4)<3 ∧ s.b*s.y^2=nextVal x s.a from ⟨by decide,b.eq⟩)
  · intro i
    fin_cases i
    · exact pr.1
    · exact pr.2
    · exact ps.1
    · exact ps.2
  · have le : rad (x*r.a*s.a)≤ x*r.a*s.a := Nat.le_of_dvd dp
      UniqueFactorizationMonoid.radical_dvd_self
    have eq : (∏ i,(fork x r s).y i)=r.y*r.z*s.y*s.z := by
      simp [Fin.prod_univ_succ,fork,mul_assoc]
    rw [eq]
    exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_left le h)).trans gain

#print axioms good_pair
end
end SigmaFork

/-! One equation in five variables for all scales. It applies in particular when the product of the three starting primes is small enough. -/

namespace SigmaFork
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

def tuple (x a y b s : ℕ) (o : Option (Fin 4)) := o.elim x ![a,y,b,s]

lemma identify (x : ℕ) (r s : Arm) :
    read tag (fork x r s)=tuple x r.a r.y s.a s.y := by
  funext o
  cases o with
  | none => rfl
  | some i => fin_cases i <;> rfl

theorem two_arms {h : ℕ} (hp : 0< h) :
    ∃ P : Equation (Fin 4), P≠0 ∧ ∀ m x r s, Fits m x r → Fits m x s →
      m*(x*r.a*s.a)^h≤(r.y*r.z*s.y*s.z)^h →
      substitute P (tuple x r.a r.y s.a s.y)=0 := by
  obtain ⟨P,np,z⟩ := constraint tag parent hp
  refine ⟨P,np,fun m x r s pr ps g => ?_⟩
  rw [←identify]
  exact z _ _ (good_pair pr ps g)

theorem balanced :
    ∃ P : Equation (Fin 4), P≠0 ∧ ∀ m x r s, Fits m x r → Fits m x s →
      (x*r.a*s.a)^2≤ m^7 → substitute P (tuple x r.a r.y s.a s.y)=0 := by
  obtain ⟨P,np,z⟩ := two_arms (by decide : 0<2)
  refine ⟨P,np,fun m x r s pr ps g => z m x r s pr ps ?_⟩
  have l : m*m*m*m≤ r.y*r.z*s.y*s.z :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul pr.1.high.le pr.2.high.le) ps.1.high.le)
      ps.2.high.le
  exact (Nat.mul_le_mul_left m g).trans ((show m*m^7=(m*m*m*m)^2 by ring).le.trans
    (Nat.pow_le_pow_left l _))

#print axioms identify
#print axioms two_arms
#print axioms balanced
end
end SigmaFork

/-! For a nonzero polynomial, only finitely many natural roots can make the whole four-variable fibre vanish. -/

namespace SigmaFork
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

abbrev Curve := MvPolynomial (Fin 2) ℚ

lemma fibre (P : Equation (Fin 4)) (np : P≠0) :
    ∃ M : ℕ, ∀ x> M, ∃ a y b s, substitute P (tuple x a y b s)≠0 := by
  let E := {x : ℕ | ∀ a y b s, substitute P (tuple x a y b s)=0}
  suffices E.Finite by
    obtain ⟨M,h⟩ := this.bddAbove
    refine ⟨M,fun x l => ?_⟩
    by_contra! bad
    exact (not_le_of_gt l) (h (show x∈E from bad))
  by_contra hi
  have inf : E.Infinite := hi
  let S (j : Option (Fin 4)) : Set ℚ :=
    j.elim (Nat.cast '' E) (fun _ => Set.range Nat.cast)
  have hs (j) : (S j).Infinite := by
    cases j with
    | none => exact inf.image Nat.cast_injective.injOn
    | some i => exact Set.infinite_range_of_injective Nat.cast_injective
  apply np
  apply MvPolynomial.funext_set S hs
  intro w hw
  obtain ⟨x,hx,h0⟩ := (show w none∈(Nat.cast '' E : Set ℚ) from hw none trivial)
  have every (j : Fin 4) : ∃ a : ℕ, (a:ℚ)=w (some j) := hw (some j) trivial
  choose t ht using every
  have eq : (fun j => (tuple x (t 0) (t 1) (t 2) (t 3) j:ℚ))=w := by
    funext j
    cases j with
    | none => exact h0
    | some j => fin_cases j <;> exact ht _
  rw [map_zero,←eq]
  exact hx _ _ _ _

#print axioms fibre
end
end SigmaFork

/-! Substituting constants and coordinate variables gives curves of uniformly bounded degree. -/

namespace SigmaFork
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

open MvPolynomial

def leftAt (x b s : ℕ) (o : Option (Fin 4)) : Curve :=
  o.elim (C (x:ℚ)) ![X 0,X 1,C (b:ℚ),C (s:ℚ)]

def rightAt (x a y : ℕ) (o : Option (Fin 4)) : Curve :=
  o.elim (C (x:ℚ)) ![C (a:ℚ),C (y:ℚ),X 0,X 1]

lemma degree_bound (P : Equation (Fin 4)) :
    ∃ D, ∀ w : Option (Fin 4) → Curve, (∀ i, (w i).totalDegree≤1) →
      (aeval w P).totalDegree≤ D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,fun w _ => ?_⟩
    rw [aeval_C]
    exact (totalDegree_C c).le
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e,fun w h => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hd w h) (he w h))
  | mul_X p i hp =>
    obtain ⟨d,hd⟩ := hp
    refine ⟨d+1,fun w h => ?_⟩
    rw [map_mul,aeval_X]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (hd w h) (h i))

lemma left_deg (x b s : ℕ) (i) : (leftAt x b s i).totalDegree≤1 := by
  cases i with
  | none => exact (totalDegree_C (x:ℚ)).le.trans (by decide)
  | some i =>
    fin_cases i
    · exact (totalDegree_X (0:Fin 2)).le
    · exact (totalDegree_X (1:Fin 2)).le
    · exact (totalDegree_C (b:ℚ)).le.trans (by decide)
    · exact (totalDegree_C (s:ℚ)).le.trans (by decide)

lemma right_deg (x a y : ℕ) (i) : (rightAt x a y i).totalDegree≤1 := by
  cases i with
  | none => exact (totalDegree_C (x:ℚ)).le.trans (by decide)
  | some i =>
    fin_cases i
    · exact (totalDegree_C (a:ℚ)).le.trans (by decide)
    · exact (totalDegree_C (y:ℚ)).le.trans (by decide)
    · exact (totalDegree_X (0:Fin 2)).le
    · exact (totalDegree_X (1:Fin 2)).le

#print axioms degree_bound
#print axioms left_deg
#print axioms right_deg
end
end SigmaFork

/-! Evaluation on an arm agrees with specialization in the other two variables. -/

namespace SigmaFork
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

open MvPolynomial

lemma left_eq (P : Equation (Fin 4)) (x a y b s : ℕ) :
    substitute (aeval (leftAt x b s) P) ![a,y]=substitute P (tuple x a y b s) := by
  let t (i : Fin 2) : ℚ := ((![a,y] i:ℕ):ℚ)
  have eq : (fun j => aeval t (leftAt x b s j))=
      fun j => (tuple x a y b s j:ℚ) := by
    funext j
    cases j with
    | none => simp [leftAt,tuple]
    | some i => fin_cases i <;> simp [leftAt,tuple,t]
  have e := DFunLike.congr_fun (comp_aeval (leftAt x b s) (aeval t)) P
  rw [eq,AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at e
  exact e

lemma right_eq (P : Equation (Fin 4)) (x a y b s : ℕ) :
    substitute (aeval (rightAt x a y) P) ![b,s]=substitute P (tuple x a y b s) := by
  let t (i : Fin 2) : ℚ := ((![b,s] i:ℕ):ℚ)
  have eq : (fun j => aeval t (rightAt x a y j))=
      fun j => (tuple x a y b s j:ℚ) := by
    funext j
    cases j with
    | none => simp [rightAt,tuple]
    | some i => fin_cases i <;> simp [rightAt,tuple,t]
  have e := DFunLike.congr_fun (comp_aeval (rightAt x a y) (aeval t)) P
  rw [eq,AlgHom.comp_apply,aeval_eq_eval,aeval_eq_eval] at e
  exact e

#print axioms left_eq
#print axioms right_eq
end
end SigmaFork

/-! If the first specialization is always zero, specialize the second at a witness to nonvanishing. -/

namespace SigmaFork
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

open MvPolynomial

def Covers (R : Set Arm) (Q : Curve) :=
  ∀ r∈R, substitute Q ![r.a,r.y]=0

theorem cover (P : Equation (Fin 4)) (np : P≠0) :
    ∃ M D : ℕ, ∀ x> M, ∀ R : Set Arm,
      (∀ r∈R, ∀ s∈R, substitute P (tuple x r.a r.y s.a s.y)=0) →
      ∃ Q : Curve, Q≠0 ∧ Q.totalDegree≤ D ∧ Covers R Q := by
  obtain ⟨M,h⟩ := fibre P np
  obtain ⟨D,d⟩ := degree_bound P
  refine ⟨M,D,?_⟩
  intro x l R pairs
  by_cases good : ∃ s∈R, aeval (leftAt x s.a s.y) P≠0
  · obtain ⟨s,hs,ns⟩ := good
    refine ⟨_,ns,d _ (left_deg _ _ _),?_⟩
    intro r hr
    rw [left_eq]
    exact pairs r hr s hs
  push Not at good
  obtain ⟨a,y,b,s,w⟩ := h x l
  refine ⟨aeval (rightAt x a y) P,?_,d _ (right_deg _ _ _),?_⟩
  · intro e
    apply w
    rw [←right_eq,e,substitute,map_zero]
  intro r hr
  rw [right_eq,←left_eq,good r hr,substitute,map_zero]

#print axioms cover
end
end SigmaFork

/-! A single plane curve of bounded degree per fixed common prime. Its coefficients may depend on that prime and the family. -/

namespace SigmaFork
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

theorem families {h : ℕ} (hp : 0< h) :
    ∃ M D : ℕ, ∀ x> M, ∀ m : ℕ, ∀ R : Set Arm,
      (∀ r∈R, Fits m x r) →
      (∀ r∈R, ∀ s∈R, m*(x*r.a*s.a)^h≤(r.y*r.z*s.y*s.z)^h) →
      ∃ Q : Curve, Q≠0 ∧ Q.totalDegree≤ D ∧ Covers R Q := by
  obtain ⟨P,np,z⟩ := two_arms hp
  obtain ⟨M,D,d⟩ := cover P np
  exact ⟨M,D,fun x l m R rows size => d x l R fun r hr s hs =>
    z m x r s (rows r hr) (rows s hs) (size r hr s hs)⟩

theorem common_base :
    ∃ M D : ℕ, ∀ x> M, ∀ m : ℕ, ∃ Q : Curve, Q≠0 ∧ Q.totalDegree≤ D ∧
      ∀ r : Arm, Fits m x r → (x*r.a*r.a)^2≤ m^7 → substitute Q ![r.a,r.y]=0 := by
  obtain ⟨P,np,z⟩ := balanced
  obtain ⟨M,D,d⟩ := cover P np
  refine ⟨M,D,fun x l m => ?_⟩
  let R := {r : Arm | Fits m x r ∧ (x*r.a*r.a)^2≤ m^7}
  have every (r) (hr : r∈R) (s) (hs : s∈R) :
      substitute P (tuple x r.a r.y s.a s.y)=0 := by
    apply z m x r s hr.1 hs.1
    rcases le_total r.a s.a with w|w
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right s.a (Nat.mul_le_mul_left x w)) 2).trans hs.2
    · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left (x*r.a) w) 2).trans hr.2
  obtain ⟨Q,nQ,deg,rows⟩ := d x l R every
  exact ⟨Q,nQ,deg,fun r h e => rows r ⟨h,e⟩⟩

#print axioms families
#print axioms common_base
end
end SigmaFork
