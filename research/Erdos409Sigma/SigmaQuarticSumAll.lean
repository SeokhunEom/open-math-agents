import SigmaQuarticSourceAll
import SigmaLinnetAll
import SigmaVojtaAll
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Construction

/-! Logarithmic summation and the adjacent-row contradiction for split quartic paths. -/

/- Rational absolute values at all places and the relation between an order and the local penalty. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}

def logp (r : Nat.Primes) := log (r.val:ℝ)
def realLog (x : ℚ) := log (x:ℝ)

lemma logp_pos (r : Nat.Primes) : 0< logp r := Real.log_pos (by exact_mod_cast r.property.one_lt)

lemma finite_log (v : FinPlace ℚ) (x : ℚ) :
    log (v.abv x) = -(padicValRat v.resPrime x:ℝ)*logp v.resPrime := by
  by_cases h : x=0
  · simp [h,padicValRat.zero]
  let : Fact v.resPrime.val.Prime := ⟨v.resPrime.property⟩
  let q : PPlace ℚ v.resPrime.val := ⟨v,rfl⟩
  have r : v.abv x=‖(x:ℚ_[v.resPrime.val])‖ := by
    simpa only [Rat.cast_id] using q.abv_ratCast x
  rw [r,Padic.eq_padicNorm,padicNorm.eq_zpow_of_nonzero h,Rat.cast_zpow,
    Rat.cast_natCast,Real.log_zpow,Int.cast_neg]
  rfl

lemma infinite_log (v : NumberField.InfinitePlace ℚ) (x : ℚ) :
    log ((Place.inf v).abv x) = realLog x := by
  have a := v.map_ratCast x
  rw [Rat.cast_id] at a
  change log (v x)=log (x:ℝ)
  rw [a,←Rat.norm_cast_real,Real.norm_eq_abs,Real.log_abs]

lemma step_le (v : FinPlace ℚ) : step (Place.fin v) ≤ logp v.resPrime := by
  change logp v.resPrime/(v.e:ℝ) ≤ logp v.resPrime
  exact div_le_self (logp_pos _).le (by exact_mod_cast v.e_pos)

lemma finite_unit (v : FinPlace ℚ) (h : x≠0) (p : padicValRat v.resPrime x=0) :
    v.abv x=1 := by
  have b := finite_log v x
  rw [p,Int.cast_zero,neg_zero,zero_mul] at b
  rw [←Real.exp_log (v.abv.pos h),b,Real.exp_zero]

#print axioms logp_pos
#print axioms finite_log
#print axioms infinite_log
#print axioms step_le
#print axioms finite_unit

end
end SigmaQuarticSum

/- Summing integer margins against log p via the number field system for the rationals. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}

def weighted (f : Nat.Primes → ℤ) : Place ℚ → ℝ
  | .inf _ => 0
  | .fin v => (f v.resPrime:ℝ)*logp v.resPrime

def Total (f : Nat.Primes → ℤ) (a : ℝ) := HasMean (weighted f) a

lemma Total.le (h : Total f a) (k : Total g b) (l : ∀ p, f p≤ g p) : a≤ b := by
  apply HasMean.le h k
  intro v
  cases v with
  | inf v => exact le_rfl
  | fin v =>
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (l _)) (logp_pos _).le

lemma Total.unique (h : Total f a) (k : Total f b) : a=b := HasMean.eq h |>.symm.trans (HasMean.eq k)

lemma Total.add (h : Total f a) (k : Total g b) :
    Total (fun r => f r+g r) (a+b) := by
  have m : weighted (fun r => f r+g r)=fun v => weighted f v+weighted g v := by
    funext v
    cases v <;> simp [weighted,add_mul]
  unfold Total
  rw [m]
  exact HasMean.add h k

lemma Total.sub (h : Total f a) (k : Total g b) :
    Total (fun r => f r-g r) (a-b) := by
  have m : weighted (fun r => f r-g r)=fun v => weighted f v-weighted g v := by
    funext v
    cases v <;> simp [weighted,sub_mul]
  unfold Total
  rw [m]
  exact HasMean.sub h k

lemma Total.neg (h : Total f a) : Total (fun r => -f r) (-a) := by
  have m : weighted (fun r => -f r)=fun v => -weighted f v := by
    funext v
    cases v <;> simp [weighted]
  unfold Total
  rw [m]
  exact HasMean.neg h

lemma Total.mul (h : Total f a) (n : ℕ) : Total (fun r => n*f r) (n*a) := by
  have m : weighted (fun r => n*f r)=fun v => n*weighted f v := by
    funext v
    cases v <;> simp [weighted,mul_assoc]
  unfold Total
  rw [m]
  exact HasMean.const_mul _ h

#print axioms Total.le
#print axioms Total.unique
#print axioms Total.add
#print axioms Total.sub
#print axioms Total.neg
#print axioms Total.mul

end
end SigmaQuarticSum

/- The total signed order is the archimedean logarithm. The absolute order recovers the remaining part of twice the rational height. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}

def volume (x : ℚ) := 2*height x-|realLog x|
def debt (x : ℚ) := (volume x-realLog x)/2

lemma signed (x : ℚ) : Total (fun r => padicValRat r x) (realLog x) := by
  have f : weighted (fun r => padicValRat r x)=
      fun v : Place ℚ => arch v (realLog x)-log (v.abv x) := by
    funext v
    cases v with
    | inf v =>
      rw [arch_eq (show (Place.inf v).IsInf from rfl),infinite_log,sub_self]
      rfl
    | fin v =>
      rw [arch_eq_zero (show ¬(Place.fin v).IsInf by intro h;cases h),
        Place.abv_fin,finite_log,neg_mul,zero_sub,neg_neg]
      rfl
  unfold Total
  rw [f]
  have h := (hasMean_arch (P:=Place ℚ) (realLog x)).sub (hasMean_log x)
  rw [sub_zero] at h
  exact h

lemma absolute (x : ℚ) : Total (fun r => |padicValRat r x|) (volume x) := by
  have f : weighted (fun r => |padicValRat r x|)=
      fun v : Place ℚ => |log (v.abv x)|-arch v |realLog x| := by
    funext v
    cases v with
    | inf v =>
      rw [arch_eq (show (Place.inf v).IsInf from rfl),infinite_log,sub_self]
      rfl
    | fin v =>
      rw [arch_eq_zero (show ¬(Place.fin v).IsInf by intro h;cases h),sub_zero,
        Place.abv_fin,finite_log,abs_mul,abs_neg,abs_of_pos (logp_pos _)]
      simp only [weighted,Int.cast_abs]
  have g : HasMean (fun v : Place ℚ => |log (v.abv x)|) (2*height x) :=
    ⟨(hasMean_log x).light.abs,ArithmeticLimit.abs_log_sum _⟩
  unfold Total volume
  rw [f]
  exact g.sub (hasMean_arch _)

lemma volume_int (e : ℤ) : volume (e:ℚ) = log (e:ℝ) := by
  have f : (fun r : Nat.Primes => |padicValRat r (e:ℚ)|) =
      fun r : Nat.Primes => padicValRat r (e:ℚ) := by
    funext r
    rw [padicValRat.of_int,abs_of_nonneg (Int.natCast_nonneg _)]
  have h := absolute (e:ℚ)
  rw [f] at h
  simpa [realLog] using h.unique (signed _)

#print axioms signed
#print axioms absolute
#print axioms volume_int

end
end SigmaQuarticSum

/- Separate the positive and negative orders, with a direct formula for the usual reduced height. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}

lemma Total.half (h : Total f a) (p : ∀ r, 2*g r=f r) : Total g (a/2) := by
  have t : weighted g = fun v => (1/2)*weighted f v := by
    funext v
    cases v with
    | inf v => simp [weighted]
    | fin v =>
      simp only [weighted,←p,Int.cast_mul,Int.cast_ofNat]
      ring
  have e := HasMean.const_mul (1/2) h
  unfold Total
  rw [t,show a/2=(1/2)*a by ring]
  exact e

lemma negative (x : ℚ) :
    Total (fun r => max (-padicValRat r x) 0) (debt x) := by
  exact ((absolute x).sub (signed x)).half fun r => by rw [abs_eq_max_neg];omega

lemma positive (x : ℚ) :
    Total (fun r => max (padicValRat r x) 0) ((volume x+realLog x)/2) := by
  exact ((absolute x).add (signed x)).half fun r => by rw [abs_eq_max_neg];omega

lemma volume_nonneg (x : ℚ) : 0≤ volume x := by
  have h : Total (fun _ => 0) 0 := by
    unfold Total
    rw [show weighted (fun _ => 0)=fun _ => 0 by funext v;cases v <;> simp [weighted]]
    exact hasMean_zero
  exact h.le (absolute x) (fun _ => abs_nonneg _)

lemma pos_le (x : ℚ) : (volume x+realLog x)/2 ≤ 2*height x := by
  refine ((positive x).le (absolute x) (fun _ => by rw [abs_eq_max_neg];omega)).trans ?_
  exact sub_le_self _ (abs_nonneg _)

lemma size_eq {L : ℤ} {t : ℕ} (X : ℕ → SigmaPetrel.Point L t) (i : ℕ) :
    volume (SigmaAlbatross.lead (X i)) = log ((SigmaAnhinga.size (X i)):ℝ) := by
  have h (p : Nat.Primes) : |padicValRat p (SigmaAlbatross.lead (X i))| =
      padicValRat p ((SigmaAnhinga.size (X i)):ℚ) := by
    let : Fact p.val.Prime := ⟨p.property⟩
    change |padicValRat p (SigmaQuarticSource.read X i).b| = _
    rw [SigmaQuarticSource.lead_order,padicValRat.of_int,SigmaAnhinga.size_val]
    unfold SigmaGannet.move
    rw [abs_eq_max_neg]
    omega
  have z := absolute (SigmaAlbatross.lead (X i))
  rw [funext h] at z
  simpa [realLog] using z.unique (signed _)

#print axioms Total.half
#print axioms negative
#print axioms positive
#print axioms volume_nonneg
#print axioms pos_le
#print axioms size_eq

end
end SigmaQuarticSum

/- The finite allowance sums to a known expression involving only the extra factor and a fixed factorial. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}
open SigmaQuarticPlace
variable {A B C : Row ℚ}

def loss (n : ℕ) (m : ℚ) := (n:ℝ)*(volume m+volume (n.factorial:ℚ))

lemma total_cost (n : ℕ) (m : ℚ) : Total (cost n m) (loss n m) :=
  ((absolute m).add (absolute (n.factorial:ℚ))).mul n

lemma total_retention (x y : ℚ) :
    Total (fun r => retention (padicValRat r x) (padicValRat r y))
      (volume y-debt x) := (absolute y).sub (negative x)

lemma total_late (x y : ℚ) :
    Total (fun r => late (padicValRat r x) (padicValRat r y))
      (volume y-debt x) := total_retention x y

lemma total_balance (A B : Row ℚ) :
    Total (fun r => balance (padicValRat r A.b) (padicValRat r A.m)
      (padicValRat r A.U) (padicValRat r B.U) (padicValRat r (A.U-1)))
      (-realLog A.b+8*realLog A.m+
        16*(volume A.U+volume B.U+(volume (A.U-1)+realLog (A.U-1))/2)-volume A.b) := by
  have g := (((absolute A.U).add (absolute B.U)).add (positive (A.U-1))).mul 16
  have h := ((((signed A.b).neg.add ((signed A.m).mul 8)).add g).sub (absolute A.b))
  norm_num only [Nat.cast_ofNat] at h
  exact h

lemma total_pair (A B C : Row ℚ) (x : Total f a) (y : Total g b) :
    Total (fun r => pair (padicValRat r A.U) (padicValRat r B.U) (padicValRat r C.b)
      (f r) (g r)) ((4*a-realLog A.U)+(4*b-realLog B.U)+5*volume C.b-debt B.U) := by
  have t := ((((x.mul 4).sub (signed A.U)).add ((y.mul 4).sub (signed B.U))).add
    ((absolute C.b).mul 5)).sub (negative B.U)
  norm_num only [Nat.cast_ofNat] at t
  exact t

#print axioms total_cost
#print axioms total_retention
#print axioms total_late
#print axioms total_balance
#print axioms total_pair

end
end SigmaQuarticSum

/- Cost and balance consequences of pointwise comparisons, without choosing any charts. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}
open SigmaQuarticPlace
variable {A B C : Row ℚ}

lemma retain {m : ℚ} {n : ℕ} (h : ∀ r : Nat.Primes, -cost n m r ≤
    retention (padicValRat r x) (padicValRat r y)) :
    volume x ≤ 2*volume y + |realLog x|+2*loss n m := by
  have j := (total_cost n m).neg.le (total_retention x y) h
  unfold debt at j
  linarith [le_abs_self (realLog x)]

lemma late_bound {m : ℚ} {n : ℕ} (h : ∀ r : Nat.Primes, -cost n m r ≤
    late (padicValRat r x) (padicValRat r y)) :
    debt x ≤ volume y+loss n m := by
  have j := (total_cost n m).neg.le (total_late x y) h
  linarith

lemma volume_le (x : ℚ) : volume x ≤ 2*height x := sub_le_self _ (abs_nonneg _)

lemma minus {x : ℚ} : height (x-1) ≤ height x+log 2 := by
  simpa [add_comm] using height_sub_le x 1

lemma control {m : ℚ} {n : ℕ} (h : ∀ r : Nat.Primes, -cost n m r ≤
    balance (padicValRat r A.b) (padicValRat r A.m)
      (padicValRat r A.U) (padicValRat r B.U) (padicValRat r (A.U-1))) :
    volume A.b ≤ |realLog A.b|+8* |realLog A.m|+64*height A.U+32*height B.U+
      32*log 2+loss n m := by
  have j := (total_cost n m).neg.le (total_balance A B) h
  linarith only [j,neg_le_abs (realLog A.b),le_abs_self (realLog A.m),volume_le A.U,
    volume_le B.U,pos_le (A.U-1),minus (x:=A.U)]

#print axioms retain
#print axioms late_bound
#print axioms volume_le
#print axioms minus
#print axioms control

end
end SigmaQuarticSum

/- A placewise majorant with a known upper bound on its mean suffices for the chart gains. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
variable {f g : Nat.Primes → ℤ} {a b : ℝ}
open SigmaQuarticPlace
variable {A B C : Row ℚ}

def Upper (f : Nat.Primes → ℤ) (a : ℝ) :=
  ∃ (g : Place ℚ → ℝ) (b : ℝ), HasMean g b ∧ (∀ v, weighted f v≤ g v) ∧ b≤ a

lemma Upper.bound (e : Upper g b) (h : Total f a) (u : ∀ p, f p ≤ g p) : a≤ b := by
  obtain ⟨j,s,r,t,k⟩ := e
  refine (HasMean.le h r fun v => le_trans ?_ (t v)).trans k
  cases v with
  | inf v => exact le_rfl
  | fin v => exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (u _)) (logp_pos _).le

lemma Upper.add (h : Upper f a) (k : Upper g b) :
    Upper (fun r => f r+g r) (a+b) := by
  obtain ⟨F,l,r,t,v⟩ := h
  obtain ⟨G,m,s,u,w⟩ := k
  refine ⟨_,_,r.add s,?_,add_le_add v w⟩
  intro p
  refine le_trans ?_ (add_le_add (t p) (u p))
  cases p <;> simp [weighted,add_mul]

lemma Upper.mul (h : Upper f a) (n : ℕ) : Upper (fun r => n*f r) (n*a) := by
  obtain ⟨F,l,r,t,v⟩ := h
  refine ⟨_,_,r.const_mul n,?_,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)⟩
  intro p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (t p) (Nat.cast_nonneg _))
  cases p <;> simp [weighted,mul_assoc]

lemma earn_bound {n : ℕ} {m : ℚ} (e : Upper f a) (j : Upper g b)
    (h : ∀ r : Nat.Primes, -cost n m r ≤ pair (padicValRat r A.U) (padicValRat r B.U)
      (padicValRat r C.b) (f r) (g r)) :
    debt B.U ≤ 4*(a+b) + |realLog A.U| + |realLog B.U| + 5*volume C.b + loss n m := by
  have t := (((((negative B.U).add (signed A.U)).add (signed B.U)).sub
    ((absolute C.b).mul 5)).sub (total_cost n m))
  have y := (e.add j).mul 4
  norm_num only [Nat.cast_ofNat] at t y
  have w := y.bound t (fun r => by
    have l := h r
    unfold pair at l
    linarith)
  linarith [neg_le_abs (realLog A.U),neg_le_abs (realLog B.U)]

#print axioms Upper.bound
#print axioms Upper.add
#print axioms Upper.mul
#print axioms earn_bound

end
end SigmaQuarticSum

/- A fixed finite family at both positions lets a bound for arbitrary selectors control the second negative part. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource
variable {H K L : ℕ → ℝ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}
variable {s : ℕ → Sample}

def Cheap (u : Ultrafilter ℕ) (H : ℕ → ℝ) (A : ℕ → Row ℚ) :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (c : I → Chart) (ε : ℝ), 0<ε →
    ∀ᶠ n in u, ∀ f : Nat.Primes → I, Upper (fun r => earned r (A n) (c (f r))) (ε*H n)

theorem paid_bound (w : Funded u M Y i k) (h : Cheap u H (Y (i+1))) (j : Cheap u H (Y (i+2))) :
    ∃ m : ℕ, ∀ ε : ℝ, 0<ε → ∀ᶠ n in u, debt (Y (i+2) n).U ≤
      ε*H n + |realLog (Y (i+1) n).U| + |realLog (Y (i+2) n).U|
        + 5*volume (Y (k+1) n).b + loss m (M n) := by
  classical
  obtain ⟨m,S,c,w⟩ := w
  let : Nonempty (↥S) := c.to_subtype
  refine ⟨m,fun ε p => ?_⟩
  have g : 0<ε/8 := by positivity
  filter_upwards [w,h (↥S) (fun x => x.val.1) _ g,j (↥S) (fun x => x.val.2) _ g] with n e a b
  have z (r : Nat.Primes) : ∃ c : ↥S, -cost m (M n) r ≤
      paidPair r (Y (i+1) n) (Y (i+2) n) (Y (k+1) n) c.val := by
    obtain ⟨c,d,l⟩ := e r
    exact ⟨⟨c,d⟩,l⟩
  choose f t using z
  have q := earn_bound (A:=Y (i+1) n) (B:=Y (i+2) n) (C:=Y (k+1) n)
    (m:=M n) (n:=m) (a f) (b f) t
  linarith

#print axioms paid_bound

end
end SigmaQuarticSum

/- One-sided negligible bounds at a diverging positive scale, with eventual comparisons on the original sample indices. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource
variable {H K L : ℕ → ℝ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}
variable {s : ℕ → Sample}

def Low (u : Ultrafilter ℕ) (H K : ℕ → ℝ) := ∀ ε : ℝ, 0<ε → ∀ᶠ n in u, K n≤ε*H n

lemma Low.mono (h : Low u H K) (e : ∀ᶠ n in u, L n≤ K n) : Low u H L := by
  intro ε p
  filter_upwards [e,h ε p] with i r q
  exact r.trans q

lemma Low.add (h : Low u H K) (g : Low u H L) : Low u H (fun n => K n+L n) := by
  intro ε p
  filter_upwards [h (ε/2) (by positivity),g (ε/2) (by positivity)] with n a b
  linarith

lemma Low.times (h : Low u H K) {c : ℝ} (p : 0< c) : Low u H (fun n => c*K n) := by
  intro ε e
  filter_upwards [h (ε/c) (by positivity)] with n a
  rw [div_mul_eq_mul_div] at a
  rw [mul_comm]
  exact (le_div_iff₀ p).mp a

lemma Low.nat (h : Low u H K) (p : Tendsto H u atTop) (m : ℕ) :
    Low u H (fun n => (m:ℝ)*K n) := by
  rcases Nat.eq_zero_or_pos m with rfl|m
  · intro ε t
    filter_upwards [p.eventually (eventually_ge_atTop 0)] with n k
    simpa using mul_nonneg t.le k
  exact h.times (by positivity)

lemma Low.const (p : Tendsto H u atTop) (x : ℝ) : Low u H (fun _ => x) := by
  intro ε e
  filter_upwards [p.eventually (eventually_ge_atTop (x/ε))] with n k
  rw [mul_comm]
  exact (div_le_iff₀ e).mp k

lemma Low.impossible (p : Tendsto H u atTop) (h : Low u H H) : False := by
  obtain ⟨n,j,k⟩ := ((p.eventually (eventually_gt_atTop 0)).and
    (h (1/2) (by norm_num))).exists
  linarith

lemma Low.loss (h : Low u H (fun n => volume (M n))) (p : Tendsto H u atTop)
    (m : ℕ) : Low u H (fun n => SigmaQuarticSum.loss m (M n)) :=
  (h.add (Low.const p (volume (m.factorial:ℚ)))).nat p m

#print axioms Low.mono
#print axioms Low.add
#print axioms Low.times
#print axioms Low.nat
#print axioms Low.const
#print axioms Low.impossible
#print axioms Low.loss

end
end SigmaQuarticSum

/- The global estimates needed from the archimedean size control and the shrinking cut. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource
variable {H K L : ℕ → ℝ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}
variable {s : ℕ → Sample}

def mass (s : ℕ → Sample) (i n : ℕ) := volume ((s n).row i).b
def start (s : ℕ → Sample) := mass s 0
def archB (s : ℕ → Sample) (i n : ℕ) := |realLog ((s n).row i).b|
def archM (s : ℕ → Sample) (i n : ℕ) := |realLog ((s n).row i).m|
def archU (s : ℕ → Sample) (i n : ℕ) := |realLog ((s n).row i).U|
def weight (s : ℕ → Sample) (i n : ℕ) := height ((s n).row i).U
def due (s : ℕ → Sample) (i n : ℕ) := debt ((s n).row i).U

structure Data (u : Ultrafilter ℕ) (s : ℕ → Sample) : Prop where
  long : Long u s
  index : Tendsto id (u : Filter ℕ) atTop
  grow : Tendsto (start s) u atTop
  aux : Low u (start s) (fun n => volume (factor s n))
  b : ∀ i, Low u (start s) (archB s i)
  m : ∀ i, Low u (start s) (archM s i)
  U : ∀ i, Low u (start s) (archU s i)
  cut : ∀ ε : ℝ, 0<ε → ∀ i, ∃ k : ℕ, i< k ∧ ∀ᶠ n in u, mass s (k+1) n≤ε*start s n

lemma Data.loss (h : Data u s) (m : ℕ) :
    Low u (start s) (fun n => SigmaQuarticSum.loss m (factor s n)) := h.aux.loss h.grow m

lemma Data.retain (h : Data u s) (i : ℕ) (w : Low u (start s) (mass s (i+1))) :
    Low u (start s) (mass s i) := by
  obtain ⟨m,k⟩ := first_bound h.long h.index i
  refine (((w.times (by norm_num : (0:ℝ)<2)).add (h.b i)).add
    ((h.loss m).times (by norm_num : (0:ℝ)<2))).mono ?_
  filter_upwards [k] with n t
  exact SigmaQuarticSum.retain t

theorem Data.nontrivial (h : Data u s) (i : ℕ) : ¬Low u (start s) (mass s i) := by
  induction i with
  | zero => exact Low.impossible h.grow
  | succ i ih => exact fun g => ih (h.retain i g)

#print axioms Data.loss
#print axioms Data.retain
#print axioms Data.nontrivial

end
end SigmaQuarticSum

/- Two adjacent weights cannot both have negligible height in a sequence with persistent leading coefficient. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource
variable {H K L : ℕ → ℝ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}
variable {s : ℕ → Sample}

lemma Data.of_due (h : Data u s) (q : Low u (start s) (due s i)) :
    Low u (start s) (weight s i) := by
  refine (q.add (h.U i)).mono (.of_forall fun n => ?_)
  unfold weight due archU debt volume
  linarith only [le_abs_self (realLog ((s n).row i).U)]

theorem Data.adjacent (h : Data u s) (q : Low u (start s) (due s i))
    (e : Low u (start s) (due s (i+1))) : False := by
  apply h.nontrivial i
  obtain ⟨m,k⟩ := second_bound h.long h.index i
  have a := (h.b i).add ((h.m i).times (by norm_num : (0:ℝ)<8))
  have b := a.add ((h.of_due q).times (by norm_num : (0:ℝ)<64))
  have c := b.add ((h.of_due e).times (by norm_num : (0:ℝ)<32))
  have t := c.add (Low.const h.grow (32*log 2))
  refine (t.add (h.loss m)).mono ?_
  filter_upwards [k] with n l
  exact control l

lemma Data.limited (h : Data u s) (g : ∀ k, i≤ k → Limited u (factor s) (tracks s) i k) :
    Low u (start s) (due s (i+1)) := by
  intro ε e
  obtain ⟨k,b,t⟩ := h.cut (ε/2) (by positivity) i
  obtain ⟨m,f⟩ := g k b.le
  filter_upwards [t,f,h.loss m (ε/2) (by positivity)] with n x y z
  have l : due s (i+1) n ≤ mass s (k+1) n + SigmaQuarticSum.loss m (factor s n) := late_bound y
  linarith only [l,x,z]

#print axioms Data.of_due
#print axioms Data.adjacent
#print axioms Data.limited

end
end SigmaQuarticSum

/- Exclude the dependent alternative and isolate the exact Jacobian estimate needed to exclude the transcendental one. -/

namespace SigmaQuarticSum
noncomputable section
open Filter OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Unbounded
open ArithmeticJacobian
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open SigmaQuarticUniform SigmaQuarticLocal
variable {v : FinPlace ℚ} {x y : ℚ} {u : Ultrafilter ℕ}
open SigmaQuarticSource
variable {H K L : ℕ → ℝ} {M : ℕ → ℚ} {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}
variable {s : ℕ → Sample}

def Efficient (u : Ultrafilter ℕ) (s : ℕ → Sample) :=
  ∀ i, Free (SigmaQuarticUniform.rows u (tracks s) (i+1)) → Cheap u (start s) (tracks s (i+1))

lemma Data.paid (h : Data u s) (g : ∀ k, i+1< k → Funded u (factor s) (tracks s) i k)
    (a : Cheap u (start s) (tracks s (i+1))) (b : Cheap u (start s) (tracks s (i+2))) :
    Low u (start s) (due s (i+2)) := by
  intro ε e
  have r : 0<ε/9 := by positivity
  obtain ⟨k,v,t⟩ := h.cut _ r (i+1)
  obtain ⟨m,w⟩ := paid_bound (g k v) a b
  filter_upwards [t,w _ r,h.U (i+1) _ r,h.U (i+2) _ r,h.loss m _ r] with n y z l j x
  change due s (i+2) n ≤ ε/9*start s n+archU s (i+1) n+archU s (i+2) n+
    5*mass s (k+1) n+SigmaQuarticSum.loss m (factor s n) at z
  linarith only [y,z,l,j,x]

theorem Data.free (h : Data u s) (w : SigmaParula.Within SigmaParula.Base) :
    ∃ t : ℕ, ∀ i≥ t, Free (SigmaQuarticUniform.rows u (tracks s) (i+1)) ∧
      ∀ k, i+1< k → Funded u (factor s) (tracks s) i k := by
  rcases alternative h.long h.index w with f|⟨t,v⟩
  · exact f
  exact (h.adjacent (h.limited (v t le_rfl)) (h.limited (v (t+1) (by omega)))).elim

theorem Data.impossible (h : Data u s) (w : SigmaParula.Within SigmaParula.Base)
    (e : Efficient u s) : False := by
  obtain ⟨t,v⟩ := h.free w
  have small (i : ℕ) (q : t≤ i) : Low u (start s) (due s (i+2)) :=
    h.paid (v i q).2 (e i (v i q).1) (e (i+1) (v (i+1) (by omega)).1)
  exact h.adjacent (small t le_rfl) (small (t+1) (by omega))

#print axioms Data.paid
#print axioms Data.free
#print axioms Data.impossible

end
end SigmaQuarticSum
