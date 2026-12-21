import SigmaIbisPaper
import SigmaExcludeCost

/-! Strict growth above exponent five and the exact reduction to the single upper-growth condition. -/

/-! Every fixed recurrence order needs only a subpower prefix at a subpower stride. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

lemma cost (l : Tendsto V u atTop) (s : Dash u V h) (d : ℕ) :
    Dash u V (fun i => need d (h i) (V i^5)) := by
  let r := d+1
  have c := SigmaRange.const l
  have p := (c (period r)).mul s
  have w : Dash u V (fun i => SigmaRecurrence.width r (V i^5)) :=
    (c (2*r)).mul (SigmaRange.fromSlow l (SigmaReach.logs 4))
  have y : Dash u V (fun i => length d (h i)) :=
    (((p.mul (c 32)).succ l).add (c (32*(2*r))) l)
  have t : Dash u V (fun i => window d (h i) (V i^5)) :=
    ((c r).add ((c (period r)).mul (y.succ l)) l).add ((c (tests r)).mul w) l
  exact (p.add ((t.add (c d) l).mul s) l).add (((p.mul (c 32)).succ l).succ l) l

lemma tail (s : Chain x) (p : ℕ) : Chain (fun j => x (p+j)) := by
  refine ⟨fun _ => s.gt _,?_,fun _ => s.allowed _,fun _ => s.np _,?_⟩
  · intro j
    rw [show p+(j+1)=p+j+1 by omega]
    exact s.edge _
  exact fun a b t => s.inc (by omega)

#print axioms cost
#print axioms tail
end
end SigmaCondor

/-! No mixed sample on a chain missing all squarefree terms. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

theorem contradiction (s : Chain x) (l : Tendsto V u atTop) (v : Dash u V h)
    (e : ∀ᶠ i in u,0< h i) (y : Many I u V x p h) : False := by
  obtain ⟨m,r,g⟩ := SigmaRange.dominate l (cost l v)
  let S := range (Module.finrank ℚ (Vec I)+1)
  have b : ∀ᶠ i in u,∀ d∈S,
      Room d (h i) (V i^5) (window d (h i) (V i^5)) (m i) (m i) (length d (h i)) := by
    rw [eventually_all_finset]
    intro d _
    filter_upwards [SigmaExclude.fit l d,e,g d] with i f t q
    exact SigmaIbis.room t f q
  obtain ⟨i,w,A,R,C,z,t⟩ := (b.and (y m r m r)).exists
  obtain ⟨d,c,a⟩ := SigmaIbis.relation C z
  exact SigmaIbis.exclude t (w d c) a (tail s _)

theorem impossible (s : SigmaSail.Sample u x V H K p) (miss : ∀ i,¬Squarefree (x i)) : False := by
  obtain ⟨I,t,h,v,e,y⟩ := SigmaEgret.pattern s miss
  exact contradiction s.chain (SigmaRoute.top (by decide : 0<2) s.top) v e y

theorem growth (s : Chain x) (miss : ∀ i,¬Squarefree (x i)) :
    ∃ d : ℕ,0< d ∧ ∃ T : ℕ,∀ j≥ T,j^(5*d+1)< x j^d := by
  by_contra! h
  obtain ⟨u,V,H,K,p,y⟩ := SigmaSail.sample s h
  exact impossible y miss

#print axioms contradiction
#print axioms impossible
#print axioms growth
end
end SigmaCondor

/-! Strict superquintic growth for a counterexample to the unitary squarefree problem. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

def orbit (n : ℕ) := fun j => (fun m : ℕ => σ 1 m - 1)^[j] n

def Unitary (n : ℕ) :=
  ∀ i a b : ℕ,orbit n i=a*b → a.Coprime b → a%12∈({0,1,4,9} : Finset ℕ)

lemma chain (hn : 1< n) (allowed : Unitary n) (miss : ∀ i,¬Squarefree (orbit n i)) :
    Chain (orbit n) := by
  let x (i : ℕ) := (fun m : ℕ => σ 1 m - 1)^[i] n
  have step (i : ℕ) : x (i+1)=σ 1 (x i)-1 := Function.iterate_succ_apply' _ _ _
  have ns (i : ℕ) : ¬Squarefree (x i) := miss i
  have comp (i : ℕ) : ¬(x i).Prime := fun p => ns i p.squarefree
  have pos (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [step]; exact ih.trans (strict_step ih (comp i))
  have mono : StrictMono x := strictMono_nat_of_lt_succ fun i => by
    rw [step]
    exact strict_step (pos i) (comp i)
  have st (i : ℕ) : x (i+1)+1=σ 1 (x i) := by
    rw [step,Nat.sub_add_cancel (sigma_pos 1 _ (by have := pos i; omega : x i≠0))]
  exact ⟨pos,st,allowed,comp,mono⟩

theorem strict_growth (hn : 1< n) (w : Unitary n) :
    (∃ i : ℕ,Squarefree (orbit n i)) ∨
    ∃ d : ℕ,0< d ∧ ∃ T : ℕ,∀ j≥ T,j^(5*d+1)< orbit n j^d := by
  apply or_iff_not_imp_left.mpr
  intro e
  push Not at e
  exact growth (chain hn w e) e

theorem above_five (hn : 1< n) (w : Unitary n) (miss : ∀ i,¬Squarefree (orbit n i))
    (C : ℕ) : ∃ T : ℕ,∀ j≥ T,C*j^5< orbit n j := by
  obtain ⟨d,v,T,s⟩ := growth (chain hn w miss) miss
  refine ⟨max T (C^d),fun j t => ?_⟩
  apply (Nat.pow_lt_pow_iff_left v.ne').mp
  rw [mul_pow,←pow_mul]
  have y := s j (le_of_max_le_left t)
  rw [pow_succ'] at y
  exact (Nat.mul_le_mul_right _ (le_of_max_le_right t)).trans_lt y

#print axioms chain
#print axioms strict_growth
#print axioms above_five
end
end SigmaCondor

/-! For an orbit satisfying the unitary restriction a squarefree hit forces a prime hit. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

lemma no_squarefree (s : Chain x) (j : ℕ) : ¬Squarefree (x j) := by
  obtain ⟨c,p,e,⟨hc,_,_,eq⟩,⟨y,v⟩,_,_⟩ := s.row j
  intro g
  have k : y*y∣x j := by rw [eq,←v];exact dvd_mul_right _ _
  have t := Nat.isUnit_iff.mp (g y k)
  rw [t,mul_one] at v
  exact hc.ne' v

def Admissible (x : ℕ → ℕ) :=
  1< x 0 ∧ (∀ i,x (i+1)+1=σ 1 (x i)) ∧ ∀ i,Allowed (x i)

lemma proper (h : Admissible x) (c : ∀ i,¬(x i).Prime) : Chain x := by
  have a (i : ℕ) : x (i+1)=σ 1 (x i)-1 := by rw [←h.2.1 i,Nat.add_sub_cancel]
  have g (i : ℕ) : 1< x i := by
    induction i with
    | zero => exact h.1
    | succ i ih => rw [a];exact ih.trans (strict_step ih (c i))
  refine ⟨g,h.2.1,h.2.2,c,strictMono_nat_of_lt_succ fun i => ?_⟩
  rw [a]
  exact strict_step (g i) (c i)

lemma prime (h : Admissible x) (g : ∃ i,Squarefree (x i)) : ∃ i,(x i).Prime := by
  by_contra! c
  obtain ⟨i,b⟩ := g
  exact no_squarefree (proper h c) i b

lemma fixed (h : Admissible x) {i : ℕ} (g : (x i).Prime) : ∀ j≥ i,x j=x i := by
  intro j t
  induction j,t using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have w := h.2.1 j
    rw [ih] at w
    exact Nat.succ.inj (w.trans (by
      simpa [Finset.sum_range_succ,Nat.add_comm] using sigma_one_apply_prime_pow (i:=1) g))

#print axioms no_squarefree
#print axioms proper
#print axioms prime
#print axioms fixed
end
end SigmaCondor

/-! The upper condition in R2.H2.R3 is now equivalent to hitting a squarefree term. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

def Upper (x : ℕ → ℕ) := ∀ C : ℕ,∃ j : ℕ,C*x j< j^5

lemma floor (s : Chain x) : ∃ C : ℕ,∀ j,j^5≤ C*x j := by
  obtain ⟨d,a,T,g⟩ := growth s (no_squarefree s)
  refine ⟨T^5+1,fun j => ?_⟩
  by_cases t : j< T
  · exact (Nat.pow_le_pow_left t.le 5).trans ((Nat.le_succ _).trans
      (Nat.le_mul_of_pos_right _ (zero_lt_one.trans (s.gt j))))
  have e : j^5< x j := by
    apply (Nat.pow_lt_pow_iff_left a.ne').mp
    rw [←pow_mul]
    have b : j^(5*d)≤ j^(5*d+1) := by
      by_cases v : 0< j
      · exact Nat.pow_le_pow_right v (Nat.le_succ _)
      rw [show j=0 by omega,zero_pow (Nat.mul_ne_zero (by decide : 5≠0) a.ne')]
      exact Nat.zero_le _
    exact b.trans_lt (g j (by omega))
  exact e.le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem upper_iff (h : Admissible x) : Upper x ↔ ∃ i,Squarefree (x i) := by
  constructor
  · intro t
    by_contra! r
    obtain ⟨C,v⟩ := floor (proper h fun i p => r i p.squarefree)
    obtain ⟨j,y⟩ := t C
    exact y.not_ge (v j)
  intro t C
  obtain ⟨i,g⟩ := prime h t
  let j := max i (C*x i+1)
  have k : C*x i< j := Nat.lt_of_succ_le (le_max_right i _)
  refine ⟨j,?_⟩
  rw [fixed h g j (le_max_left _ _)]
  exact k.trans_le (Nat.le_self_pow (by decide : 5≠0) _)

theorem returns_iff (s : Admissible x) :
    SigmaSail.Returns x ↔ ∃ i,Squarefree (x i) := by
  constructor
  · intro t
    by_contra! r
    obtain ⟨u,V,H,K,p,z⟩ := SigmaSail.sample (proper s fun i p => r i p.squarefree) t
    exact impossible z r
  intro t d _ L
  obtain ⟨i,g⟩ := prime s t
  let j := max L (max i (x i^d))
  refine ⟨j,le_max_left _ _,?_⟩
  rw [fixed s g j ((le_max_left _ _).trans (le_max_right _ _))]
  exact ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_self_pow (Nat.succ_ne_zero _) _)

#print axioms floor
#print axioms upper_iff
#print axioms returns_iff
end
end SigmaCondor

/-! The exact unitary target is equivalent to R2.H2.R3.H1 alone and also to a weaker-looking upper criterion. -/

namespace SigmaCondor
noncomputable section
open Filter Finset
open scoped Classical
open SigmaForecast (Vec)
open SigmaEgret (Pattern Many)
open SigmaIbis (length window need Room)
open SigmaRecurrence (period tests)
open SigmaRange (Dash)
open SigmaVojta.Orbit (Chain strict_step Allowed)
open ArithmeticFunction
open scoped ArithmeticFunction.sigma
variable {u : Ultrafilter ℕ} {V H K p x h : ℕ → ℕ}
variable {l : Tendsto V u atTop} {n d : ℕ} {I : Type} [Fintype I]

lemma first (y : Admissible x) : orbit (x 0)=x := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    have t : orbit (x 0) (i+1)=σ 1 (orbit (x 0) i)-1 := Function.iterate_succ_apply' _ _ _
    rw [t,ih,←y.2.1 i,Nat.add_sub_cancel]

theorem criterion {P : (ℕ → ℕ) → Prop}
    (e : ∀ {x},Admissible x → (P x ↔ ∃ i,Squarefree (x i))) :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔ ∀ x,Admissible x → P x := by
  constructor
  · intro r x y
    apply (e y).mpr
    rw [←first y]
    apply r _ y.1
    show ∀ i,Allowed (orbit (x 0) i)
    rw [first y]
    exact y.2.2
  intro r n h w
  by_contra! t
  have v := chain h w t
  have y : Admissible (orbit n) := ⟨h,v.edge,w⟩
  obtain ⟨i,q⟩ := (e y).mp (r _ y)
  exact t i q

theorem target_iff_upper :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔
    (∀ x : ℕ → ℕ,1< x 0 → (∀ i,x (i+1)+1=σ 1 (x i)) →
      (∀ i a b : ℕ,x i=a*b → a.Coprime b → a%12∈({0,1,4,9} : Finset ℕ)) →
      ∀ C : ℕ,∃ j : ℕ,C*x j< j^5) := by
  rw [criterion (P:=Upper) upper_iff]
  exact ⟨fun h x a c e => h x ⟨a,c,e⟩,fun h x t => h x t.1 t.2.1 t.2.2⟩

theorem target_iff_returns :
    (∀ n : ℕ,1< n →
      (∀ i a b : ℕ,(fun m : ℕ => σ 1 m - 1)^[i] n=a*b → a.Coprime b →
        a%12∈({0,1,4,9} : Finset ℕ)) →
      ∃ i : ℕ,Squarefree ((fun m : ℕ => σ 1 m - 1)^[i] n)) ↔
    (∀ x : ℕ → ℕ,1< x 0 → (∀ i,x (i+1)+1=σ 1 (x i)) →
      (∀ i a b : ℕ,x i=a*b → a.Coprime b → a%12∈({0,1,4,9} : Finset ℕ)) →
      ∀ d : ℕ,0< d → ∀ L : ℕ,∃ j≥ L,x j^d≤ j^(5*d+1)) := by
  rw [criterion (P:=SigmaSail.Returns) returns_iff]
  exact ⟨fun h x a c e => h x ⟨a,c,e⟩,fun h x t => h x t.1 t.2.1 t.2.2⟩

#print axioms first
#print axioms criterion
#print axioms target_iff_upper
#print axioms target_iff_returns
end
end SigmaCondor
