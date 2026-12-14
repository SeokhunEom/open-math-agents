import SigmaBracketBoundAll

/-! Sets occupying o(m) places at level m form an ideal, even without a priori finite fibres. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

def AtLevel (N : ℕ → ℕ) (X : Set ℕ) (m : ℕ) (T : Finset ℕ) :=
  ∀ i∈T,i∈X ∧ N i=m

def Thin (N : ℕ → ℕ) (X : Set ℕ) :=
  ∀ k : ℕ,∀ᶠ m in atTop,∀ T : Finset ℕ, AtLevel N X m T → k*T.card< m

lemma thin_empty (N : ℕ → ℕ) : Thin N ∅ := by
  intro k
  filter_upwards [eventually_gt_atTop 0] with m hm
  intro T h
  have : T=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => (h i hi).1)
  simpa [this] using hm

lemma Thin.mono (e : Thin N X) (s : Y ⊆ X) : Thin N Y := by
  intro k
  filter_upwards [e k] with m hm
  exact fun t h => hm t (fun i hi => ⟨s (h _ hi).1,(h _ hi).2⟩)

lemma Thin.union (e : Thin N X) (f : Thin N Y) : Thin N (X ∪ Y) := by
  intro k
  filter_upwards [e (2*k),f (2*k)] with m hm hn
  intro t h
  let p := fun i => i∈X
  have x := hm (t.filter p) (fun i a => ⟨(mem_filter.mp a).2,(h i (mem_filter.mp a).1).2⟩)
  have y := hn (t.filter (fun i => ¬p i)) (fun i a =>
    ⟨(h i (mem_filter.mp a).1).1.resolve_left (mem_filter.mp a).2,(h i (mem_filter.mp a).1).2⟩)
  have r := card_filter_add_card_filter_not p (s := t)
  nlinarith only [x,y,congrArg (fun t => 2*k*t) r]

#print axioms thin_empty
#print axioms Thin.mono
#print axioms Thin.union
end
end SigmaDense

/-! An ultrafilter supported on the chosen samples and avoiding every thin set. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

def largeFilter (N : ℕ → ℕ) (X : Set ℕ) : Filter ℕ where
  sets := {Y | Thin N (X \ Y)}
  univ_sets := by simpa using thin_empty N
  sets_of_superset := by
    intro A B e s
    exact Thin.mono e (fun i hi => ⟨hi.1,fun a => hi.2 (s a)⟩)
  inter_sets := by
    intro A B e f
    apply Thin.mono (Thin.union e f)
    intro i h
    by_cases y : i∈A
    · exact Or.inr ⟨h.1,fun z => h.2 ⟨y,z⟩⟩
    exact Or.inl ⟨h.1,y⟩

def Full (u : Ultrafilter ℕ) (N : ℕ → ℕ) := ∀ X : Set ℕ, X∈u → ¬Thin N X

lemma thin_low (N : ℕ → ℕ) (k : ℕ) : Thin N {i | ¬ k≤ N i} := by
  intro t
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with m h p
  intro T e
  have a : T=∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    (e _ hi).1 ((e _ hi).2.symm ▸ h)
  simpa [a] using p

theorem sample (h : ¬Thin N X) :
    ∃ u : Ultrafilter ℕ, X∈u ∧ Tendsto N u atTop ∧ Full u N := by
  have : (largeFilter N X).NeBot := by
    rw [Filter.neBot_iff,ne_eq,←Filter.empty_mem_iff_bot]
    change ¬Thin N (X \ ∅)
    simpa using h
  let u := Ultrafilter.of (largeFilter N X)
  have get (Y : Set ℕ) (e : Thin N (X \ Y)) : Y∈u :=
    Ultrafilter.mem_coe.mp (Ultrafilter.of_le _ (show Y∈largeFilter N X from e))
  refine ⟨u,get X (by simpa using thin_empty N),tendsto_atTop.mpr ?_,?_⟩
  · intro k
    exact get {i | k≤ N i} ((thin_low N k).mono (fun _ hx => hx.2))
  intro Y m e
  have n := get Yᶜ (e.mono (fun _ h => not_not.mp h.2))
  exact (show (Y ∩ Yᶜ).Nonempty from Filter.nonempty_of_mem
    (inter_mem (Ultrafilter.mem_coe.mpr m) (Ultrafilter.mem_coe.mpr n))).elim
    fun _ t => t.2 t.1

#print axioms largeFilter
#print axioms thin_low
#print axioms sample
end
end SigmaDense

/-! Distinct states in a linear-sized sample escape any list with the saving required by the two-step curve estimate. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

def DistinctOn (N q a : ℕ → ℕ) (X : Set ℕ) :=
  ∀ i∈X,∀ j∈X,N i=N j → q i=q j → a i=a j → i=j

def Distinct (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) :=
  ∃ X∈u,DistinctOn N q a X

lemma power_save {t : ℕ} (b : t^50≤ m^49) (p : k^50< m) : k*t< m := by
  have pos : 0< m := lt_of_le_of_lt (Nat.zero_le _) p
  by_contra! h
  have u := Nat.pow_le_pow_left h 50
  rw [mul_pow] at u
  have w := (u.trans (Nat.mul_le_mul_left _ b)).trans_lt
    (Nat.mul_lt_mul_of_pos_right p (pow_pos pos 49))
  rw [←pow_succ'] at w
  exact lt_irrefl _ w

lemma Full.excludes (h : Full u N) (e : Thin N X) : Xᶜ∈u :=
  (u.mem_or_compl_mem X).resolve_left (fun g => h _ g e)

theorem Full.diffuse (h : Full u N) (e : Distinct u N q a) : Diffuse u N q a := by
  obtain ⟨X,m,ne⟩ := e
  intro A b
  let Y := {i | i∈X ∧ (q i,a i)∈A (N i)}
  have y : Thin N Y := by
    intro k
    filter_upwards [b,eventually_gt_atTop (k^50)] with v l p
    intro T s
    have f : T.card ≤ (A v).card := by
      apply card_le_card_of_injOn (fun i => (q i,a i))
      · intro i hi
        exact (s i hi).2 ▸ (s i hi).1.2
      intro i hi j hj g
      exact ne i (s i hi).1.1 j (s j hj).1.1 ((s i hi).2.trans (s j hj).2.symm)
        (congrArg Prod.fst g) (congrArg Prod.snd g)
    exact power_save ((Nat.pow_le_pow_left f 50).trans l) p
  filter_upwards [Ultrafilter.mem_coe.mpr m,Ultrafilter.mem_coe.mpr (h.excludes y)]
    with i hi hy using fun z => hy ⟨hi,z⟩

#print axioms power_save
#print axioms Full.excludes
#print axioms Full.diffuse
end
end SigmaDense

/-! For each fixed positive scale factor the prime labels take sublinearly many values. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

open Real (log)

lemma primes (k C : ℕ) (pc : 0< C) :
    ∀ᶠ m in atTop,k*Nat.primeCounting (C*m)< m := by
  have g : Tendsto (fun m : ℕ => ((C*m:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left i pc) tendsto_id
  let d : ℝ := log 4+1
  filter_upwards [g.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos),
      (Real.tendsto_log_atTop.comp g).eventually (eventually_gt_atTop (max 0 (k*d*C))),
      eventually_gt_atTop 0] with n h e p
  rw [Nat.floor_natCast] at h
  have y : max 0 ((k:ℝ)*d*C) < log ((C*n:ℕ):ℝ) := e
  have z : 0 < log ((C*n:ℕ):ℝ) := (le_max_left ..).trans_lt y
  suffices (k:ℝ)*(Nat.primeCounting (C*n):ℝ)<(n:ℝ) by exact_mod_cast this
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k))
  rw [←mul_div_assoc,div_lt_iff₀ z]
  have u := mul_lt_mul_of_pos_left ((le_max_right ..).trans_lt y)
    (show 0<(n:ℝ) by exact_mod_cast p)
  rw [Nat.cast_mul] at u ⊢
  unfold d at u
  linarith

def primeList (n : ℕ) := (range (n+1)).filter Nat.Prime

lemma primeList_card (n : ℕ) : (primeList n).card=n.primeCounting :=
  (Nat.count_eq_card_filter_range Nat.Prime (n+1)).symm

#print axioms primes
#print axioms primeList_card
end
end SigmaDense

/-! Large fibres remain available inside every set in the selected ultrafilter. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

def Rich (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) :=
  ∀ X∈u,∀ k : ℕ,∃ (m w : ℕ) (T : Finset ℕ),k< T.card ∧ AtLevel N X m T ∧
    (∀ i∈T,q i=w) ∧ Set.InjOn a (T : Set ℕ)

lemma cap {T : Finset ℕ} (q : ℕ → ℕ) (l : ∀ i∈T,q i∈primeList m)
    (h : ∀ w,(T.filter fun i => q i=w).card≤ k) :
    T.card≤ m.primeCounting*k := by
  have s : T ⊆ (primeList m).biUnion (fun w => T.filter fun i => q i=w) :=
    fun i hi => mem_biUnion.mpr ⟨_,l i hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  rw [←primeList_card]
  exact (card_le_card s).trans (card_biUnion_le_card_mul _ _ _ (fun w _ => h w))

theorem Full.rich (d : Full u N) (p : 0< C)
    (g : ∀ᶠ i in u, (q i).Prime ∧ q i≤ C*N i) (r : Distinct u N q a) : Rich u N q a := by
  obtain ⟨A,f,e⟩ := r
  intro X hx k
  by_contra! no
  let G := {i | (q i).Prime ∧ q i≤ C*N i}
  apply d (X ∩ (A ∩ G)) (inter_mem hx (inter_mem f (Ultrafilter.mem_coe.mp g)))
  intro b
  filter_upwards [primes (b*k) C p] with m pm
  intro t ht
  have l : ∀ i∈t,q i∈primeList (C*m) := by
    intro i a
    have v : (q i).Prime ∧ q i≤ C*N i := (ht i a).1.2.2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((ht i a).2 ▸ v.2)),v.1⟩
  have small (w : ℕ) : (t.filter fun i => q i=w).card≤ k := by
    by_contra! h
    have z (i) (hi : i∈t.filter fun i => q i=w) := ht i (mem_filter.mp hi).1
    refine no m w _ h (fun i hi => ⟨(z i hi).1.1,(z i hi).2⟩)
      (fun i hi => (mem_filter.mp hi).2) ?_
    intro i hi j hj b
    exact e i (z i hi).1.2.1 j (z j hj).1.2.1 ((z i hi).2.trans (z j hj).2.symm)
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) b
  exact (Nat.mul_le_mul_left b (cap q l small)).trans_lt
    (by rw [mul_comm _ k,←mul_assoc];exact pm)

#print axioms cap
#print axioms Full.rich
end
end SigmaDense

/-! Simultaneous largeness conclusions for both projections of the same sample. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

lemma Distinct.swap (r : Distinct u N q a) : Distinct u N a q := by
  obtain ⟨X,m,h⟩ := r
  exact ⟨X,m,fun i hi j hj s t e => h i hi j hj s e t⟩

structure Sample (u : Ultrafilter ℕ) (N q a : ℕ → ℕ) : Prop where
  diffuse : Diffuse u N q a
  first : Rich u N q a
  second : Rich u N a q

theorem Full.both (d : Full u N) (p : 0< C)
    (g : ∀ᶠ i in u, (q i).Prime ∧ q i≤ C*N i ∧ (a i).Prime ∧ a i≤ C*N i)
    (r : Distinct u N q a) : Sample u N q a :=
  ⟨d.diffuse r, d.rich p (g.mono fun _ e => ⟨e.1,e.2.1⟩) r,
    d.rich p (g.mono fun _ e => e.2.2) r.swap⟩

lemma many {T : ℕ → Finset ℕ} (e : ∃ᶠ m in atTop,m≤ k*(T m).card)
    (t : ∀ m,AtLevel N X m (T m)) : ¬Thin N X := by
  intro h
  obtain ⟨m,p,q⟩ := (e.and_eventually (h k)).exists
  exact (not_lt_of_ge p) (q _ (t m))

def level (i : ℕ) := i.unpair.1

def pull (q : ℕ → ℕ → ℕ) (i : ℕ) := q i.unpair.1 i.unpair.2

def support (T : ℕ → Finset ℕ) := {i : ℕ | i.unpair.2 ∈ T i.unpair.1}

theorem at_positions {T : ℕ → Finset ℕ} (e : ∃ᶠ m in atTop,m≤ k*(T m).card) :
    ∃ u : Ultrafilter ℕ,support T∈u ∧ Tendsto level u atTop ∧ Full u level := by
  apply sample
  let A (m : ℕ) := (T m).image (Nat.pair m)
  have w (m) : (A m).card=(T m).card := by
    apply card_image_of_injective
    intro i j h
    simpa using congrArg Nat.unpair h
  refine many (T := A) (k := k) (e.mono fun m hm => by rwa [w]) ?_
  intro m i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  simp [support,level,hj]

#print axioms Distinct.swap
#print axioms Full.both
#print axioms many
#print axioms at_positions
end
end SigmaDense

/-! Distinct rows at each scale give diffuse pairs and large fibres under a common ultrafilter. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

variable {T : ℕ → Finset ℕ} {Q A R B : ℕ → ℕ → ℕ}

def Unique (T : ℕ → Finset ℕ) (Q A : ℕ → ℕ → ℕ) :=
  ∀ m,Set.InjOn (fun j => (Q m j,A m j)) (T m : Set ℕ)

theorem Unique.at (r : Unique T Q A) (h : support T∈u) :
    Distinct u level (pull Q) (pull A) := by
  refine ⟨support T,h,?_⟩
  rintro i hi j hj m e f
  apply (show Function.Injective Nat.unpair from (show Function.LeftInverse (fun z : ℕ × ℕ => Nat.pair z.1 z.2) Nat.unpair from fun x => Nat.pair_unpair x).injective)
  apply Prod.ext m
  change i.unpair.1=j.unpair.1 at m
  change i.unpair.2∈T i.unpair.1 at hi
  change j.unpair.2∈T j.unpair.1 at hj
  unfold pull at e f
  rw [←m] at hj e f
  exact r _ hi hj (Prod.ext e f)

theorem doubles (d : Full u N) (p : 0< C)
    (h : ∀ᶠ i in u,Window C (N i) (q i) (a i) (r i) (b i))
    (w : Distinct u N q a) (y : Distinct u N r b) :
    Sample u N q a ∧ Sample u N r b := by
  constructor
  · apply d.both p _ w
    exact h.mono fun _ e =>
      ⟨e.edge.src.qp,e.upper.1,e.edge.src.ap,e.upper.2.1⟩
  apply d.both p _ y
  exact h.mono fun _ e =>
    ⟨e.edge.dst.qp,e.upper.2.2.1,e.edge.dst.ap,e.upper.2.2.2⟩

theorem select (p : 0< C) (mass : ∃ᶠ m in atTop,m≤ k*(T m).card)
    (d : Unique T Q A) (e : Unique T R B)
    (w : ∀ m,∀ i∈T m, Window C m (Q m i) (A m i) (R m i) (B m i)) :
    ∃ u : Ultrafilter ℕ, Tendsto level u atTop ∧ Full u level ∧ support T∈u ∧
      (∀ᶠ i in u, Window C (level i) (pull Q i) (pull A i) (pull R i) (pull B i)) ∧
      Sample u level (pull Q) (pull A) ∧ Sample u level (pull R) (pull B) := by
  obtain ⟨u,v,l,m⟩ := at_positions mass
  have t : ∀ᶠ i in u, Window C (level i) (pull Q i) (pull A i) (pull R i) (pull B i) :=
    (show ∀ᶠ i in u,i∈support T from v).mono fun i hi => w _ _ hi
  exact ⟨u,l,m,v,t,doubles m p t (d.at v) (e.at v)⟩

#print axioms Unique.at
#print axioms doubles
#print axioms select
end
end SigmaDense

/-! Consecutive prime rows have strictly increasing values and hence no repeated pair at any fixed offset. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

open SigmaSieve (Chain)

lemma grows {i j L : ℕ} (h : Chain m L a q) (e : i< j) (v : j≤ L) :
    a i*q i^2 < a j*q j^2 := by
  have step (s : ℕ) (t : s< L) : a s*q s^2< a (s+1)*q (s+1)^2 := by
    have x := (h.1 s t.le).1.pos
    have y := h.2 s t
    nlinarith
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (show i≤ j by omega).eq_or_lt with rfl|u
    · exact step i v
    exact lt_trans (ih u (by omega)) (step j v)

lemma unique_chain {T : ℕ → Finset ℕ} {Q A : ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    (h : ∀ m, (T m).Nonempty → Chain m (L m) (A m) (Q m))
    (s : ℕ) (b : ∀ m,∀ i∈T m,i+s≤ L m) :
    Unique T (fun m i => Q m (i+s)) (fun m i => A m (i+s)) := by
  intro m i hi j hj e
  have w : A m (i+s)*Q m (i+s)^2=A m (j+s)*Q m (j+s)^2 :=
    congrArg (fun z : ℕ × ℕ => z.2*z.1^2) e
  rcases lt_trichotomy i j with l|l|l
  · exact ((grows (h m ⟨i,hi⟩) (Nat.add_lt_add_right l s) (b m j hj)).ne w).elim
  · exact l
  exact ((grows (h m ⟨i,hi⟩) (Nat.add_lt_add_right l s) (b m i hi)).ne w.symm).elim

#print axioms grows
#print axioms unique_chain
end
end SigmaDense

/-! Linear-sized sets of marked positions in prime chains yield samples rich in each of the four coordinates. -/

namespace SigmaDense
noncomputable section
open Filter Finset
open scoped Classical
open SigmaGenericPair SigmaBracketBound

variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {X Y : Set ℕ}
variable {k m C : ℕ} {q a r b : ℕ → ℕ}

open SigmaSieve (Chain)

theorem positions {T : ℕ → Finset ℕ} {Q A : ℕ → ℕ → ℕ} {L : ℕ → ℕ}
    (p : 0< C) (mass : ∃ᶠ m in atTop,m≤ k*(T m).card)
    (h : ∀ m,(T m).Nonempty → Chain m (L m) (A m) (Q m))
    (b : ∀ m,∀ i∈T m,i+1< L m ∧ Q m i≤ C*m ∧ A m i≤ C*m ∧
      Q m (i+1)≤ C*m ∧ A m (i+1)≤ C*m) :
    ∃ (u : Ultrafilter ℕ) (N q a r t : ℕ → ℕ),
      Tendsto N u atTop ∧ Full u N ∧
      (∀ᶠ i in u, Window C (N i) (q i) (a i) (r i) (t i)) ∧
      Sample u N q a ∧ Sample u N r t := by
  let R := fun m i => Q m (i+1)
  let B := fun m i => A m (i+1)
  have uq : Unique T Q A :=
    unique_chain h 0 (fun m i hi => by have := (b m i hi).1;omega)
  have ur : Unique T R B :=
    unique_chain h 1 (fun m i hi => (b m i hi).1.le)
  have w (m) (i) (hi : i∈T m) : Window C m (Q m i) (A m i) (R m i) (B m i) := by
    have g := h m ⟨i,hi⟩
    obtain ⟨l,v⟩ := b m i hi
    have e := (g.1 (i+1) l.le).2.2.2.2.1
    exact ⟨g.edge (by omega : i< L m),⟨_,_,g.edge l⟩,
      fun u => by have := Nat.mod_eq_zero_of_dvd u;unfold R at this;omega,v⟩
  obtain ⟨u,l,d,_,z,k⟩ := select p mass uq ur w
  exact ⟨u,_,_,_,_,_,l,d,z,k⟩

#print axioms positions
end
end SigmaDense
