import SigmaQuarticPlaceAll

/-! Uniform finite chart selection and the four inequalities for ordinary rational prime orders. -/

/- Diagonalize a countable collection of eventual witnesses on an unbounded ultrafilter. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}

lemma diagonal {P : ℕ → ℕ → Prop} (hu : Tendsto id (u : Filter ℕ) atTop)
    (h : ∀ n : ℕ, ∀ᶠ i in u, P n i) :
    ∃ b : ℕ → ℕ, Tendsto b u atTop ∧ ∀ᶠ i in u, P (b i) i := by
  classical
  let b (i : ℕ) := Nat.findGreatest (fun n => P n i) i
  refine ⟨b,tendsto_atTop.mpr fun n => ?_,?_⟩
  · filter_upwards [hu.eventually (eventually_ge_atTop n),h n] with i r k
    exact Nat.le_findGreatest r k
  filter_upwards [h 0] with i k
  exact Nat.findGreatest_spec (P:=fun n => P n i) (Nat.zero_le i) k

lemma select {P : ℕ → Nat.Primes → Prop} (h : ∀ᶠ i in u, ∃ r, P i r) :
    ∃ p : Pr, ∀ᶠ i in u, P i (p i) := by
  classical
  let p (i : ℕ) := if h : ∃ r, P i r then h.choose else default
  refine ⟨p,?_⟩
  filter_upwards [h] with i k
  simp only [p,k,↓reduceDIte]
  exact k.choose_spec

#print axioms diagonal
#print axioms select

end
end SigmaQuarticUniform

/- One fixed factorial covers all small rational integer constants at all primes. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}

def allowance (n : ℕ) (m : ℚ) (r : Nat.Primes) :=
  |padicValRat r m| + |padicValRat r (n.factorial : ℚ)|

lemma allowance_nonneg (n : ℕ) (m : ℚ) (r : Nat.Primes) : 0≤ allowance n m r :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

lemma allowance_input (n : ℕ) (m : ℚ) (r : Nat.Primes) :
    |padicValRat r m| ≤ allowance n m r := le_add_of_nonneg_right (abs_nonneg _)

lemma allowance_const {k n : ℕ} (m : ℚ) (r : Nat.Primes) (h : k≤ n) :
    |padicValRat r (k:ℚ)| ≤ allowance n m r := by
  let : Fact r.val.Prime := ⟨r.property⟩
  by_cases l : k=0
  · simpa [l] using allowance_nonneg n m r
  refine le_trans ?_ (le_add_of_nonneg_left (abs_nonneg _))
  rw [padicValRat.of_nat,padicValRat.of_nat,abs_of_nonneg (Int.natCast_nonneg _),
    abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (padicValNat_dvd_iff_le (p:=r.val) (Nat.factorial_ne_zero n)).mp
    (dvd_trans pow_padicValNat_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero l) h))

def budget (n : ℕ) (m : ℚ) (r : Nat.Primes) : ℤ := n*allowance n m r + 1

lemma budget_pos (n : ℕ) (m : ℚ) (r : Nat.Primes) : 0< budget n m r :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Int.natCast_nonneg _) (allowance_nonneg _ _ _)) one_pos

#print axioms allowance_nonneg
#print axioms allowance_input
#print axioms allowance_const
#print axioms budget_pos

end
end SigmaQuarticUniform

/- The excess comparison budget absorbs the order of every fixed constant and the auxiliary rational input. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
variable {b : ℕ → ℕ} {x : ℕ → ℤ}

def scale (u : Ultrafilter ℕ) (b : ℕ → ℕ) (M : ℕ → ℚ) (p : Pr) :=
  z u (fun i => budget (b i) (M i) (p i))

lemma scale_pos : 0< scale u b M p := z_lt.mpr (.of_forall fun _ => budget_pos _ _ _)

lemma below {n k : ℕ} {m : ℚ} {r : Nat.Primes} {t : ℤ} (d : n≤ k)
    (h : |t| ≤ allowance k m r) : -budget k m r ≤ n*t := by
  have b : (n:ℤ)* |t| ≤ k*allowance k m r :=
    mul_le_mul (by exact_mod_cast d) h (abs_nonneg t) (Int.natCast_nonneg k)
  have e := mul_le_mul_of_nonneg_left (neg_le_abs t) (Int.natCast_nonneg n)
  unfold budget
  linarith

lemma good_scale (w : Tendsto b u atTop)
    (h : ∀ᶠ i in u, |x i| ≤ allowance (b i) (M i) (p i)) :
    Good (scale u b M p) (z u x) := by
  intro n
  change z u (fun i => -budget (b i) (M i) (p i)) ≤ z u (fun i => n*x i)
  apply z_le.mpr
  filter_upwards [w.eventually (eventually_ge_atTop n),h] with i r k
  exact below r k

lemma tiny_scale (w : Tendsto b u atTop)
    (h : ∀ᶠ i in u, |x i| ≤ allowance (b i) (M i) (p i)) :
    Tiny (scale u b M p) (z u x) := by
  refine ⟨good_scale w h,good_scale (x:=fun i => -x i) w ?_⟩
  simpa only [abs_neg] using h

lemma clean_scale (w : Tendsto b u atTop) : Clean p (scale u b M p) := by
  refine ⟨scale_pos,fun n => ?_⟩
  change Tiny _ (z u (fun i => padicValRat (p i) (n:ℚ)))
  apply tiny_scale w
  filter_upwards [w.eventually (eventually_ge_atTop n)] with i h
  exact allowance_const _ _ h

lemma input_scale (w : Tendsto b u atTop) :
    Tiny (scale u b M p) (ord p (q u M)) :=
  tiny_scale w (.of_forall fun i => allowance_input (b i) (M i) (p i))

#print axioms scale_pos
#print axioms below
#print axioms good_scale
#print axioms tiny_scale
#print axioms clean_scale
#print axioms input_scale

end
end SigmaQuarticUniform

/- A finite choice of witnesses and one ordinary constant suffice simultaneously at all rational primes. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}

def cost (n : ℕ) (m : ℚ) (r : Nat.Primes) := (n:ℤ)*allowance n m r

theorem compact {α : Type} [Countable α] [Nonempty α] (hu : Tendsto id (u : Filter ℕ) atTop)
    (f : ℕ → Nat.Primes → α → ℤ)
    (h : ∀ p : Pr, ∀ a : Z u, Clean p a → Tiny a (ord p (q u M)) →
      ∃ c : α, Good a (z u (fun i => f i (p i) c))) :
    ∃ n : ℕ, ∃ S : Finset α, S.Nonempty ∧ ∀ᶠ i in u, ∀ r : Nat.Primes,
      ∃ c ∈ S, -cost n (M i) r ≤ f i r c := by
  classical
  obtain ⟨g,t⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable α)
  by_contra e
  let S (n : ℕ) := (Finset.range (n+1)).image g
  have E (n : ℕ) : ∀ᶠ i in u, ∃ r : Nat.Primes, ∀ c ∈ S n, f i r c < -cost n (M i) r := by
    have a : (S n).Nonempty := ⟨g 0,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
    have w : ¬(∀ᶠ i in u, ∀ r : Nat.Primes, ∃ c ∈ S n, -cost n (M i) r ≤ f i r c) :=
      fun v => e ⟨n,S n,a,v⟩
    rw [not_eventually,Ultrafilter.frequently_iff_eventually] at w
    filter_upwards [w] with i w
    push Not at w
    exact w
  obtain ⟨b,hb,w⟩ := diagonal hu E
  obtain ⟨p,v⟩ := select w
  obtain ⟨c,r⟩ := h p _ (clean_scale hb) (input_scale hb)
  obtain ⟨j,rfl⟩ := t c
  apply Good.impossible (r.up ?_) scale_pos
  change z u _ ≤ z u (fun i => -budget (b i) (M i) (p i))
  apply z_le.mpr
  filter_upwards [v,hb.eventually (eventually_ge_atTop j)] with i y k
  have m := y (g j) (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩)
  change f i (p i) (g j) ≤ -budget (b i) (M i) (p i)
  unfold cost at m
  unfold budget
  omega

#print axioms compact

end
end SigmaQuarticUniform

/- The countable family of logarithmic coordinates suffices for compactness. Include a singleton version for estimates with no choices. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {x y : ℕ → ℤ} {X Y : ℕ → ℚ} {A B : ℕ → Row ℚ}

def number : Chart → ℕ × Polynomial ℚ
  | .left => (0,0)
  | .right => (1,0)
  | .axis => (2,0)
  | .norm => (3,0)
  | .poly P _ => (4,P)

lemma numbered : Function.Injective number := by
  intro x y
  cases x <;> cases y <;> simp [number]

instance : Countable Chart := by
  let : Countable (Polynomial ℚ) := (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable
  exact numbered.countable

instance : Nonempty Chart := ⟨.left⟩

def Bounded (u : Ultrafilter ℕ) (M : ℕ → ℚ) (f : ℕ → Nat.Primes → ℤ) :=
  ∃ n : ℕ, ∀ᶠ i in u, ∀ r : Nat.Primes, -cost n (M i) r ≤ f i r

theorem single (hu : Tendsto id (u : Filter ℕ) atTop) (f : ℕ → Nat.Primes → ℤ)
    (h : ∀ p : Pr, ∀ a : Z u, Clean p a → Tiny a (ord p (q u M)) →
      Good a (z u (fun i => f i (p i)))) : Bounded u M f := by
  obtain ⟨n,_,_,e⟩ := compact (M:=M) hu (fun i r (_ : Unit) => f i r)
    (fun p a r k => ⟨(),h p a r k⟩)
  refine ⟨n,?_⟩
  filter_upwards [e] with i w
  exact fun r => (w r).choose_spec.2

#print axioms numbered
#print axioms single

end
end SigmaQuarticUniform

/- Order operations and the discrete fee commute with passage to integer germs. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {x y : ℕ → ℤ} {X Y : ℕ → ℚ} {A B : ℕ → Row ℚ}

lemma zmax (u : Ultrafilter ℕ) (x y : ℕ → ℤ) :
    z u (fun i => max (x i) (y i)) = max (z u x) (z u y) := by
  rcases le_total (z u x) (z u y) with e|e
  · rw [max_eq_right e]
    exact Germ.coe_eq.mpr ((z_le.mp e).mono fun _ k => max_eq_right k)
  rw [max_eq_left e]
  exact Germ.coe_eq.mpr ((z_le.mp e).mono fun _ k => max_eq_left k)

lemma zabs (u : Ultrafilter ℕ) (x : ℕ → ℤ) :
    z u (fun i => |x i|) = |z u x| := by
  simp only [abs_eq_max_neg]
  exact zmax u x (fun i => -x i)

def toll (x y : ℤ) : ℤ := if x=0 ∧ y=0 then 0 else 1

lemma ztoll (u : Ultrafilter ℕ) (x y : ℕ → ℤ) :
    z u (fun i => toll (x i) (y i)) = charge (z u x) (z u y) := by
  classical
  have h : z u x=0 ∧ z u y=0 ↔ ∀ᶠ i in u, x i=0 ∧ y i=0 := by
    change (x : Germ (u : Filter ℕ) ℤ)=↑(0:ℕ → ℤ) ∧
      (y : Germ (u : Filter ℕ) ℤ)=↑(0:ℕ → ℤ) ↔ _
    rw [Germ.coe_eq,Germ.coe_eq,Filter.eventually_and]
    rfl
  unfold charge
  split
  next e =>
    refine Germ.coe_eq.mpr ?_
    filter_upwards [h.mp e] with i k
    change toll (x i) (y i)=0
    simp [toll,k]
  next e =>
    rw [h,not_eventually,Ultrafilter.frequently_iff_eventually] at e
    refine Germ.coe_eq.mpr ?_
    filter_upwards [e] with i k
    change toll (x i) (y i)=1
    simp [toll,k]

#print axioms zmax
#print axioms zabs
#print axioms ztoll

end
end SigmaQuarticUniform

/- Specializing a fixed chart to rational rows commutes with passage to germs. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {x y : ℕ → ℤ} {X Y : ℕ → ℚ} {A B : ℕ → Row ℚ}

open Polynomial

lemma qrat (u : Ultrafilter ℕ) (r : ℚ) : q u (fun _ => r) = (r : Q u) := by
  let f : ℚ →+* Q u := {
    toFun := fun x => q u (fun _ => x)
    map_one' := rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  change f r = (r : Q u)
  simpa only [Rat.cast_id] using map_ratCast f r

lemma qeval (u : Ultrafilter ℕ) (X : ℕ → ℚ) (P : Polynomial ℚ) :
    q u (fun i => aeval (X i) P) = aeval (q u X) P := by
  induction P using Polynomial.induction_on' with
  | add a b h k =>
    simp only [map_add]
    exact congrArg₂ (·+·) h k
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,
      eq_ratCast]
    exact congrArg (· * (q u X)^n) (qrat u a)

def row (u : Ultrafilter ℕ) (A : ℕ → Row ℚ) : Row (Q u) :=
  ⟨q u (fun i => (A i).b), q u (fun i => (A i).l), q u (fun i => (A i).k),
    q u (fun i => (A i).q), q u (fun i => (A i).w), q u (fun i => (A i).m)⟩

lemma qvalue (u : Ultrafilter ℕ) (A : ℕ → Row ℚ) (c : Chart) :
    q u (fun i => c.value (A i)) = c.value (row u A) := by
  cases c with
  | poly P h => exact qeval u (fun i => (A i).X) P
  | _ => rfl

lemma qinverse (u : Ultrafilter ℕ) (A : ℕ → Row ℚ) (c : Chart) :
    q u (fun i => c.inverse (A i)) = c.inverse (row u A) := by
  cases c with
  | poly P h =>
    let X := fun i => (A i).X
    change q u (fun i => aeval (X i) P/(-2*(A i).Z*X i*aeval (X i) (derivative P))) =
      aeval (q u X) P/(-2*(row u A).Z*q u X*aeval (q u X) (derivative P))
    rw [←qeval,←qeval]
    rfl
  | _ => rfl

#print axioms qrat
#print axioms qeval
#print axioms qvalue
#print axioms qinverse

end
end SigmaQuarticUniform

/- Ordinary integer gains and arithmetic on the selected inequalities. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {x y : ℕ → ℤ} {X Y : ℕ → ℚ} {A B : ℕ → Row ℚ}

def earned (r : Nat.Primes) (A : Row ℚ) (c : Chart) :=
  padicValRat r (c.inverse A)-toll (padicValRat r A.b) (padicValRat r (c.value A))

lemma earned_eq (u : Ultrafilter ℕ) (p : Pr) (A : ℕ → Row ℚ) (c : Chart) :
    z u (fun i => earned (p i) (A i) c) = gain p (row u A) c := by
  unfold gain
  rw [←qinverse,←qvalue,ord_q,ord_q]
  exact congrArg (fun e => ord p (q u (fun i => c.inverse (A i)))-e)
    (ztoll u (fun i => padicValRat (p i) (A i).b) (fun i => padicValRat (p i) (c.value (A i))))

lemma zretention (u : Ultrafilter ℕ) (x y : ℕ → ℤ) :
    z u (fun i => retention (x i) (y i)) = retention (z u x) (z u y) :=
  congrArg₂ (·-·) (zabs u y) (zmax u (fun i => -x i) 0)

lemma zbalance (u : Ultrafilter ℕ) (b m x y w : ℕ → ℤ) :
    z u (fun i => balance (b i) (m i) (x i) (y i) (w i)) =
      balance (z u b) (z u m) (z u x) (z u y) (z u w) := by
  unfold balance
  change _ = -z u b+8*z u m+16*(|z u x|+|z u y|+max (z u w) (z u 0))-|z u b|
  rw [←zabs,←zabs,←zmax,←zabs]
  rfl

lemma zpair (u : Ultrafilter ℕ) (x y b c e : ℕ → ℤ) :
    z u (fun i => pair (x i) (y i) (b i) (c i) (e i)) =
      pair (z u x) (z u y) (z u b) (z u c) (z u e) := by
  unfold pair
  change _ = (4*z u c-z u x)+(4*z u e-z u y)+5* |z u b| -
    max (z u (fun i => -y i)) (z u 0)
  rw [←zabs,←zmax]
  rfl

#print axioms earned_eq
#print axioms zretention
#print axioms zbalance
#print axioms zpair

end
end SigmaQuarticUniform

/- Specify the exact local input needed before passage to all ordinary rational primes. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}

def rows (u : Ultrafilter ℕ) (Y : ℕ → ℕ → Row ℚ) (i : ℕ) := row u (Y i)

def Supply (u : Ultrafilter ℕ) (M : ℕ → ℚ) (Y : ℕ → ℕ → Row ℚ) :=
  ∀ p : Pr, ∀ a : Z u, Clean p a → Tiny a (ord p (q u M)) →
    ∃ d : Z u, Large a d ∧
      ∀ (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ]
        (v : Scale (Q u) F Γ), Models p a d v →
        ∀ i, Ready v (rows u Y i) (rows u Y (i+1))

theorem Supply.trace (h : Supply u M Y) (r : Clean p a) (w : Tiny a (ord p (q u M))) (k : ℕ) :
    ∃ (d : Z u) (_ : Large a d)
      (F Γ : Type) (_ : Field F) (_ : CharZero F) (_ : LinearOrderedCommGroupWithZero Γ)
      (v : Scale (Q u) F Γ) (_ : Models p a d v) (G : ℕ → Kind), Trace v (rows u Y) G k := by
  obtain ⟨d,l,b⟩ := h p a r w
  obtain ⟨F,Γ,f,s,t,v,m⟩ := r.model l
  exact ⟨d,l,F,Γ,f,s,t,v,m,classify (fun i _ => b F Γ v m i)⟩

#print axioms Supply.trace

end
end SigmaQuarticUniform

/- The three inequalities that require no choice of chart, with a single ordinary error budget for all primes. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}

lemma ozb (u : Ultrafilter ℕ) (p : Pr) (Y : ℕ → ℕ → Row ℚ) (i : ℕ) :
    z u (fun j => padicValRat (p j) ((Y i j).b)) = ord p ((rows u Y i).b) := rfl

lemma ozm (u : Ultrafilter ℕ) (p : Pr) (Y : ℕ → ℕ → Row ℚ) (i : ℕ) :
    z u (fun j => padicValRat (p j) ((Y i j).m)) = ord p ((rows u Y i).m) := rfl

lemma ozu (u : Ultrafilter ℕ) (p : Pr) (Y : ℕ → ℕ → Row ℚ) (i : ℕ) :
    z u (fun j => padicValRat (p j) ((Y i j).U)) = ord p ((rows u Y i).U) := rfl

lemma ozw (u : Ultrafilter ℕ) (p : Pr) (Y : ℕ → ℕ → Row ℚ) (i : ℕ) :
    z u (fun j => padicValRat (p j) ((Y i j).U-1)) = ord p ((rows u Y i).U-1) := rfl

variable (h : Supply u M Y) (hu : Tendsto id (u : Filter ℕ) atTop)

include h hu in
theorem keep (i : ℕ) :
    Bounded u M (fun j r => retention (padicValRat r (Y i j).b) (padicValRat r (Y (i+1) j).b)) := by
  apply single hu
  intro p a c e
  obtain ⟨d,l,F,Γ,f,s,t,v,m,G,w⟩ := h.trace c e (i+1)
  rw [zretention]
  exact m.retention l w (Nat.lt_succ_self i)

include h hu in
theorem offset (i : ℕ) (g : (rows u Y i).U≠1) :
    Bounded u M (fun j r => balance (padicValRat r (Y i j).b) (padicValRat r (Y i j).m)
      (padicValRat r (Y i j).U) (padicValRat r (Y (i+1) j).U) (padicValRat r ((Y i j).U-1))) := by
  apply single hu
  intro p a c e
  obtain ⟨d,l,F,Γ,f,s,t,v,m,G,w⟩ := h.trace c e (i+1)
  rw [zbalance,ozb,ozm,ozu,ozu,ozw]
  exact m.balance c l w (Nat.lt_succ_self i) g

include h hu in
theorem dependent_tail (g : Controlled.{0,0,0} (rows u Y) i) (z : i≤ k) :
    Bounded u M (fun j r => late (padicValRat r (Y (i+1) j).U)
      (padicValRat r (Y (k+1) j).b)) := by
  apply single hu
  intro p a c e
  obtain ⟨d,l,F,Γ,f,s,t,v,m,G,w⟩ := h.trace c e (k+1)
  unfold late
  change Good a (SigmaQuarticPlace.z u (fun j => retention (padicValRat (p j) (Y (i+1) j).U)
    (padicValRat (p j) (Y (k+1) j).b)))
  rw [zretention]
  exact m.late l w z g

#print axioms ozb
#print axioms ozm
#print axioms ozu
#print axioms ozw
#print axioms keep
#print axioms offset
#print axioms dependent_tail

end
end SigmaQuarticUniform

/- Two safe rows require only a fixed finite set of chart pairs. The same set applies to all primes and almost every sample. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}

def paidPair (r : Nat.Primes) (A B C : Row ℚ) (z : Chart × Chart) :=
  pair (padicValRat r A.U) (padicValRat r B.U) (padicValRat r C.b)
    (earned r A z.1) (earned r B z.2)

lemma zpaid (u : Ultrafilter ℕ) (p : Pr) (Y : ℕ → ℕ → Row ℚ) (i k : ℕ) (c : Chart × Chart) :
    z u (fun j => paidPair (p j) (Y (i+1) j) (Y (i+2) j) (Y (k+1) j) c) =
      pair (ord p (rows u Y (i+1)).U) (ord p (rows u Y (i+2)).U) (ord p (rows u Y (k+1)).b)
        (gain p (rows u Y (i+1)) c.1) (gain p (rows u Y (i+2)) c.2) := by
  unfold paidPair
  rw [zpair,ozu,ozu,ozb,earned_eq,earned_eq]
  rfl

theorem independent (h : Supply u M Y) (hu : Tendsto id (u : Filter ℕ) atTop)
    (g : Safe (rows u Y (i+1))) (g' : Safe (rows u Y (i+2))) (z : i+1< k) :
    ∃ n : ℕ, ∃ S : Finset (Chart × Chart), S.Nonempty ∧
      ∀ᶠ j in u, ∀ r : Nat.Primes, ∃ c ∈ S, -cost n (M j) r ≤
        paidPair r (Y (i+1) j) (Y (i+2) j) (Y (k+1) j) c := by
  apply compact hu
  intro p a b e
  obtain ⟨d,l,F,Γ,f,s,t,v,m,G,w⟩ := h.trace b e (k+1)
  obtain ⟨c,c',j⟩ := m.pair b l w z g g'
  refine ⟨(c,c'),?_⟩
  rw [zpaid]
  exact j

#print axioms zpaid
#print axioms independent

end
end SigmaQuarticUniform

/- If w is transcendental over the coefficient field, the reciprocal weight is transcendental over the rationals. -/

namespace SigmaQuarticUniform
noncomputable section
open Polynomial IntermediateField SigmaQuarticLocal SigmaQuarticPlace
variable {K : Type*} [Field K] [CharZero K] {A : Row K}

lemma of_axis {F E : Type*} [Field F] [Field E] [CharZero E] [Algebra F E]
    {y : E} (p : IsAlgebraic F (2*y+1)) : IsAlgebraic F y := by
  have a : IsAlgebraic F (2:E) := by simpa only [map_ofNat] using isAlgebraic_algebraMap (A:=E) (2:F)
  have b : IsAlgebraic F (1:E) := by simpa using isAlgebraic_algebraMap (A:=E) (1:F)
  have r := (p.sub b).mul a.inv
  rwa [add_sub_cancel_right,mul_comm,← mul_assoc,inv_mul_cancel₀ (by norm_num : (2:E)≠0),one_mul] at r

lemma of_norm {F : Type*} [Field F] [Algebra F K] (p : IsAlgebraic F A.D) :
    IsAlgebraic F A.w := by
  have a : IsAlgebraic F (4:K) := by simpa only [map_ofNat] using isAlgebraic_algebraMap (A:=K) (4:F)
  have b : IsAlgebraic F (3:K) := by simpa only [map_ofNat] using isAlgebraic_algebraMap (A:=K) (3:F)
  apply of_axis
  apply IsAlgebraic.of_pow (show 0< (2:ℕ) by decide)
  rw [show (2*A.w+1)^2=4*A.D-3 from eq_sub_of_add_eq A.identity]
  exact (a.mul p).sub b

lemma reciprocal (h : A.b≠0) (p : Transcendental ℚ⟮A.b⟯ A.w) :
    Transcendental ℚ A.X := by
  intro e
  have r : IsAlgebraic ℚ⟮A.b⟯ A.b :=
    isAlgebraic_algebraMap (A:=K) (⟨A.b,mem_adjoin_simple_self _ _⟩ : ℚ⟮A.b⟯)
  have w := r.inv.mul (e.tower_top ℚ⟮A.b⟯).inv
  unfold Row.X Row.U at w
  rw [inv_inv,← mul_assoc,inv_mul_cancel₀ h,one_mul] at w
  exact p (of_norm (A:=A) (IsAlgebraic.of_pow (by decide : 0< (2:ℕ)) w))

#print axioms of_axis
#print axioms of_norm
#print axioms reciprocal

end
end SigmaQuarticUniform

/- Every chart and its inverse determinant are defined and nonzero in the transcendental case. -/

namespace SigmaQuarticUniform
noncomputable section
open Polynomial IntermediateField SigmaQuarticLocal SigmaQuarticPlace
variable {K : Type*} [Field K] [CharZero K] {A : Row K}

lemma axis_ne (p : Transcendental ℚ⟮A.b⟯ A.w) : A.Z≠0 := by
  intro e
  apply p
  apply of_axis
  change IsAlgebraic ℚ⟮A.b⟯ A.Z
  rw [e]
  simpa using isAlgebraic_algebraMap (A:=K) (0:ℚ⟮A.b⟯)

lemma away (p : Transcendental ℚ⟮A.b⟯ A.w) : A.w-1≠0 := by
  intro e
  apply p
  rw [sub_eq_zero.mp e]
  simpa using isAlgebraic_algebraMap (A:=K) (1:ℚ⟮A.b⟯)

theorem chart_ne (b : Basic A) (p : Transcendental ℚ⟮A.b⟯ A.w) (c : Chart) :
    c.value A≠0 ∧ c.inverse A≠0 := by
  have u : A.w≠0 := fun e => p (by rw [e];exact isAlgebraic_zero)
  have z := axis_ne p
  have k := away p
  have t : (2:K)≠0 := by norm_num
  cases c with
  | left => exact ⟨u,div_ne_zero u b.d⟩
  | right => exact ⟨k,div_ne_zero k b.d⟩
  | axis => exact ⟨z,div_ne_zero z (mul_ne_zero t b.d)⟩
  | norm => exact ⟨b.d,inv_ne_zero z⟩
  | poly P h =>
    have x := reciprocal b.b p
    have f : ∀ R : Polynomial ℚ, R≠0 → aeval A.X R≠0 :=
      fun R a e => a (transcendental_iff.mp x R e)
    have g : aeval A.X P≠0 := f P (fun e => h (by rw [e,map_zero]))
    exact ⟨g,div_ne_zero g (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr t) z)
      (inv_ne_zero b.mass)) (f _ h))⟩

#print axioms axis_ne
#print axioms away
#print axioms chart_ne

end
end SigmaQuarticUniform

/- Eventual alternatives with finite witnesses and ordinary prime orders throughout the conclusion. -/

namespace SigmaQuarticUniform
noncomputable section
open Filter SigmaQuarticPlace
variable {u : Ultrafilter ℕ} {M : ℕ → ℚ} {p : Pr} {a d : Z u}
open SigmaQuarticLocal SigmaQuarticSpecialization
variable {Y : ℕ → ℕ → Row ℚ} {i k : ℕ}

open IntermediateField

def Free (A : Row (Q u)) := Transcendental ℚ⟮A.b⟯ A.w

def Funded (u : Ultrafilter ℕ) (M : ℕ → ℚ) (Y : ℕ → ℕ → Row ℚ) (i k : ℕ) :=
  ∃ n : ℕ, ∃ S : Finset (Chart × Chart), S.Nonempty ∧
    ∀ᶠ j in u, ∀ r : Nat.Primes, ∃ c ∈ S, -cost n (M j) r ≤
      paidPair r (Y (i+1) j) (Y (i+2) j) (Y (k+1) j) c

def Limited (u : Ultrafilter ℕ) (M : ℕ → ℚ) (Y : ℕ → ℕ → Row ℚ) (i k : ℕ) :=
  Bounded u M (fun j r => late (padicValRat r (Y (i+1) j).U) (padicValRat r (Y (k+1) j).b))

lemma Free.safe {A : Row (Q u)} (h : Free A) (b : Basic A) : Safe A :=
  fun c => (chart_ne b h c).2

theorem fork (w : SigmaParula.Within SigmaParula.Base) (h : Supply u M Y)
    (hu : Tendsto id (u : Filter ℕ) atTop) (b : ∀ i, Basic (rows u Y i)) :
    (∃ s : ℕ, ∀ i≥ s, Free (rows u Y (i+1)) ∧ ∀ k, i+1< k → Funded u M Y i k) ∨
      ∃ s : ℕ, ∀ i≥ s, ∀ k, i≤ k → Limited u M Y i k := by
  rcases dichotomy.{0,0,0} w b with ⟨s,t⟩|⟨s,t⟩
  · left
    refine ⟨s,fun i a => ⟨t _ a,fun k z => ?_⟩⟩
    exact independent h hu (Free.safe (t _ a) (b _))
      (Free.safe (t (i+1) (by omega)) (b _)) z
  exact Or.inr ⟨s,fun i a _ l => dependent_tail h hu (t i a) l⟩

#print axioms Free.safe
#print axioms fork

end
end SigmaQuarticUniform
