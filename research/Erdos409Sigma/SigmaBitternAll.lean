import Mathlib

/-! An expanding affine recurrence, residue readout and avoidance of zero modulo large primes force disconnected extension graphs or an eventually periodic word under bounded gaps. -/

/- Blocks that recur with bounded gaps after a length-dependent cutoff, and disconnected extension graphs. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

def Same (c : ℕ → ℕ) (i j n : ℕ) := ∀ t< n,c (i+t)=c (j+t)

lemma Same.refl (c : ℕ → ℕ) (i n : ℕ) : Same c i i n := fun _ _ => rfl
lemma Same.symm (e : Same c i j n) : Same c j i n := fun _ k => (e _ k).symm
lemma Same.trans (e : Same c i j n) (f : Same c j k n) : Same c i k n :=
  fun _ h => (e _ h).trans (f _ h)
lemma Same.weaken (e : Same c i j n) (h : m≤ n) : Same c i j m := fun _ k => e _ (by omega)
lemma Same.shift (e : Same c i j n) (h : k+m≤ n) : Same c (i+k) (j+k) m := by
  intro t v
  rw [Nat.add_assoc,Nat.add_assoc]
  exact e _ (by omega)
lemma Same.last (e : Same c i j n) (h : c (i+n)=c (j+n)) : Same c i j (n+1) := by
  intro t a
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with u|rfl
  · exact e _ u
  exact h
lemma Same.first (e : Same c (i+1) (j+1) n) (h : c i=c j) : Same c i j (n+1) := by
  rintro (_|t) a
  · simpa only [add_zero] using h
  simpa only [Nat.add_assoc,Nat.add_comm 1] using e t (by omega)

def Gaps (c : ℕ → ℕ) := ∀ n : ℕ,∃ A L : ℕ,
  ∀ i≥ A,∀ j≥ A,∃ k,j≤ k ∧ k≤ j+L ∧ Same c i k n

def Often (c : ℕ → ℕ) (i n : ℕ) := ∀ A : ℕ,∃ j≥ A,Same c i j n

lemma Gaps.late (h : Gaps c) (n : ℕ) : ∃ B : ℕ,∀ i≥ B,Often c i n := by
  obtain ⟨A,L,u⟩ := h n
  refine ⟨A,fun i v K => ?_⟩
  obtain ⟨j,w,_,e⟩ := u i v (A+K) (by omega)
  exact ⟨j,by omega,e⟩

def Split (c : ℕ → ℕ) (n : ℕ) :=
  ∃ w A : ℕ,∃ left right : ℕ → Prop,
  (∀ i≥ A,Same c w (i+1) n → (left (c i) ↔ right (c (i+1+n)))) ∧
  (∀ K : ℕ,∃ i≥ K,∃ j≥ K,Same c w (i+1) n ∧ Same c w (j+1) n ∧
    right (c (i+1+n)) ∧ ¬right (c (j+1+n)))

#print axioms Same
#print axioms Gaps
#print axioms Often
#print axioms Gaps.late
#print axioms Split
end
end SigmaBittern

/- Failure to shorten a finite observation rule gives a disconnected extension graph. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {α : Type} {f : ℕ → α}

def Code (c : ℕ → ℕ) (f : ℕ → α) (n : ℕ) :=
  ∃ A : ℕ, ∀ i≥ A,∀ j≥ A,Same c i j n → f i=f j

def Forward (c : ℕ → ℕ) (f : ℕ → α) :=
  ∃ A : ℕ,∀ i≥ A,∀ j≥ A,c i=c j → f i=f j → f (i+1)=f (j+1)

theorem shorter (h : Gaps c) (d : Forward c f) (e : Code c f (n+1))
    (v : ¬Code c f n) : Split c n := by
  obtain ⟨A,u⟩ := d
  obtain ⟨B,w⟩ := e
  obtain ⟨C,z⟩ := h.late (n+1)
  unfold Code at v
  push Not at v
  obtain ⟨i,a,j,b,m,g⟩ := v (A+B+C+1)
  let left (l : ℕ) := ∃ k≥ A+B,Same c i (k+1) n ∧ c k=l ∧ f (k+1)=f i
  let right (r : ℕ) := ∃ k≥ A+B,Same c i k n ∧ c (k+n)=r ∧ f k=f i
  have read (k : ℕ) (y : A+B≤ k) (t : Same c i k n) :
      right (c (k+n)) ↔ f k=f i := by
    refine ⟨?_,fun x => ⟨k,y,t,rfl,x⟩⟩
    rintro ⟨l,h',r,p,x⟩
    exact (w k (by omega) l (by omega) ((t.symm.trans r).last p.symm)).trans x
  refine ⟨i,A+B,left,right,?_,?_⟩
  · intro k y t
    rw [read _ (by omega) t]
    refine ⟨?_,fun x => ⟨k,y,t,rfl,x⟩⟩
    rintro ⟨l,h',r,p,x⟩
    have a' := w k (by omega) l (by omega) ((t.symm.trans r).first p.symm)
    exact (u k (by omega) l (by omega) p.symm a').trans x
  intro K
  obtain ⟨k,y,t⟩ := z i (by omega) (K+A+B+1)
  obtain ⟨l,o,r⟩ := z j (by omega) (K+A+B+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l≠0)
  have e' := t.weaken (Nat.le_succ _)
  have e'' := m.trans (r.weaken (Nat.le_succ _))
  refine ⟨k,by omega,l,by omega,e',e'',(read _ (by omega) e').mpr
    (w i (by omega) _ (by omega) t).symm,?_⟩
  intro H
  exact g (((read _ (by omega) e'').mp H).symm.trans (w j (by omega) _ (by omega) r).symm)

theorem decode (h : Gaps c) (d : Forward c f) (l : ∀ j≥ m,¬Split c j) (e : Code c f n) :
    Code c f m := by
  induction n with
  | zero =>
    obtain ⟨A,w⟩ := e
    exact ⟨A,fun i a j b t => w i a j b (t.weaken (Nat.zero_le _))⟩
  | succ n ih =>
    by_cases a : m≤ n
    · exact ih (by_contra fun y => (l n a) (shorter h d e y))
    obtain ⟨A,w⟩ := e
    exact ⟨A,fun i r j s t => w i r j s (t.weaken (by omega))⟩

#print axioms Code
#print axioms Forward
#print axioms shorter
#print axioms decode
end
end SigmaBittern

/- Moving a fixed block forward cannot decrease the number of its possible states under a permutation walk. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {α : Type} {f : ℕ → α}
variable [Fintype α] {T : ℕ → α → α}

def states (c : ℕ → ℕ) (f : ℕ → α) (A i n : ℕ) : Finset α :=
  univ.filter fun z => ∃ j≥ A,Same c i j n ∧ f j=z

lemma mem {z : α} : z∈states c f A i n ↔ ∃ j≥ A,Same c i j n ∧ f j=z := by
  simp [states]

lemma present (e : Often c i n) (A : ℕ) (f : ℕ → α) : (states c f A i n).Nonempty := by
  obtain ⟨j,v,t⟩ := e A
  exact ⟨f j,mem.mpr ⟨j,v,t,rfl⟩⟩

lemma subset (f : ℕ → α) (z : Same c i j m) (l : m≤ n) (A : ℕ) :
    states c f A i n ⊆ states c f A j m := by
  intro a h
  obtain ⟨k,b,r,y⟩ := mem.mp h
  exact mem.mpr ⟨k,b,z.symm.trans (r.weaken l),y⟩

lemma same_states (f : ℕ → α) (z : Same c i j n) (A : ℕ) :
    states c f A i n=states c f A j n :=
  Subset.antisymm (subset f z le_rfl A) (subset f z.symm le_rfl A)

structure Permutes (c : ℕ → ℕ) (f : ℕ → α) (T : ℕ → α → α) : Prop where
  walk : ∀ i,f (i+1)=T (c i) (f i)
  inj : ∀ i, Injective (T (c i))

lemma Permutes.shift (w : Permutes c f T) (A i n : ℕ) :
    (states c f A i (n+1)).image (T (c i)) ⊆ states c f A (i+1) n := by
  intro z h
  obtain ⟨u,v,rfl⟩ := mem_image.mp h
  obtain ⟨j,l,e,rfl⟩ := mem.mp v
  refine mem.mpr ⟨j+1,by omega,e.shift (by omega),?_⟩
  have m : c i=c j := by simpa using e 0 (by omega)
  rw [w.walk,m]

lemma Permutes.forward (w : Permutes c f T) (A i k n : ℕ) :
    (states c f A i (k+n)).card ≤ (states c f A (i+k) n).card := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have j := card_le_card (w.shift A i (k+n))
    rw [card_image_of_injective _ (w.inj i)] at j
    rw [show k.succ+n=k+n+1 by omega,show i+k.succ=i+1+k by omega]
    exact j.trans (ih _)

#print axioms states
#print axioms mem
#print axioms present
#print axioms subset
#print axioms same_states
#print axioms Permutes.shift
#print axioms Permutes.forward
end
end SigmaBittern

/- Reach a recurrent block of minimal state count from any sufficiently long word. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {α : Type} {f : ℕ → α}
variable [Fintype α] {T : ℕ → α → α}

lemma least (h : Gaps c) (A : ℕ) (f : ℕ → α) :
    ∃ i n, Often c i n ∧ ∀ j m,Often c j m →
      (states c f A i n).card ≤ (states c f A j m).card := by
  let P (k : ℕ) := ∃ i n,Often c i n ∧ (states c f A i n).card=k
  obtain ⟨B,w⟩ := h.late 1
  have e : ∃ k,P k := ⟨_,B,1,w B le_rfl,rfl⟩
  obtain ⟨i,n,u,g⟩ := Nat.find_spec e
  exact ⟨i,n,u,fun j m t => g.le.trans (Nat.find_min' e ⟨j,m,t,rfl⟩)⟩

lemma ceiling (h : Gaps c) (w : Permutes c f T) (t : Often c i n) (A : ℕ) :
    ∃ B N,∀ j≥ B,∀ m≥ N,(states c f A j m).card ≤ (states c f A i n).card := by
  obtain ⟨B,L,r⟩ := h n
  obtain ⟨k,z,b⟩ := t B
  refine ⟨B,L+n,fun j g m a => ?_⟩
  obtain ⟨l,v,s,q⟩ := r k z j g
  let d := l-j
  have u : j+d=l := by unfold d;omega
  have x := w.forward A j d n
  rw [u,same_states f (b.trans q).symm A] at x
  exact (card_le_card (subset f (Same.refl c j (d+n)) (by omega) A)).trans x

theorem fixed_size (h : Gaps c) (w : Permutes c f T) (A : ℕ) :
    ∃ N B t,∀ i≥ B,(states c f A i N).card=t ∧ (states c f A i (N+1)).card=t := by
  obtain ⟨k,l,v,g⟩ := least h A f
  obtain ⟨B,N,s⟩ := ceiling h w v A
  obtain ⟨M,u⟩ := h.late N
  obtain ⟨L,z⟩ := h.late (N+1)
  exact ⟨N,B+M+L,_,fun i a =>
    ⟨le_antisymm (s i (by omega) N le_rfl) (g i N (u i (by omega))),
      le_antisymm (s i (by omega) (N+1) (by omega)) (g i (N+1) (z i (by omega)))⟩⟩

#print axioms least
#print axioms ceiling
#print axioms fixed_size
end
end SigmaBittern

/- A common rule for moving nonempty proper state sets, independent of the position. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {α : Type} {f : ℕ → α}
variable [Fintype α] {T : ℕ → α → α}

theorem carry (h : Gaps c) (w : Permutes c f T) (o : α) (A : ℕ)
    (avoid : ∀ i≥ A,f i≠o) :
    ∃ N B,∀ i≥ B, (states c f A i N).Nonempty ∧ o∉states c f A i N ∧
      (states c f A i N).image (T (c i))=states c f A (i+1) N := by
  obtain ⟨N,B,t,u⟩ := fixed_size h w A
  refine ⟨N,A+B,fun i a => ⟨⟨f i,mem.mpr ⟨i,by omega,Same.refl c i N,rfl⟩⟩,?_,?_⟩⟩
  · intro z
    obtain ⟨j,b,_,e⟩ := mem.mp z
    exact avoid j b e
  obtain ⟨s,r⟩ := u i (by omega)
  have p := (u (i+1) (by omega)).1
  have e := eq_of_subset_of_card_le
    (subset (n:=N+1) f (Same.refl c i N) (by omega) A) (by omega)
  rw [←e]
  apply eq_of_subset_of_card_le (w.shift A i N)
  rw [card_image_of_injective _ (w.inj i),r,p]

omit [Fintype α] in
lemma fixed_start (a : ∀ i≥ A,Often c i (m+1)) (s : Code c f m)
    (u : ∀ i≥ B,f (i+1)=T (c i) (f i)) :
    ∃ y : ℕ → α,(∀ i≥ A,∀ j≥ A,Same c i j m → y i=y j) ∧
      ∀ i≥ A,y (i+1)=T (c i) (y i) := by
  obtain ⟨K,w⟩ := s
  have z (i : ℕ) : ∃ j,j≥ K+B ∧ (A≤ i → Same c i j (m+1)) := by
    by_cases p : A≤ i
    · obtain ⟨j,h,e⟩ := a i p (K+B)
      exact ⟨j,h,fun _ => e⟩
    exact ⟨K+B,le_rfl,fun q => (p q).elim⟩
  choose r h e using z
  refine ⟨fun i => f (r i),?_,?_⟩
  · intro i b j d g
    exact w (r i) (by have := h i;omega) (r j) (by have := h j;omega)
      (((e i b).weaken (Nat.le_succ m)).symm.trans (g.trans ((e j d).weaken (Nat.le_succ m))))
  intro i b
  have k : c i=c (r i) := by simpa using e i b 0 (Nat.succ_pos _)
  have l := h i
  have d := h (i+1)
  rw [k,←u (r i) (by omega)]
  exact w _ (by omega) _ (by omega) (((e (i+1) (by omega)).weaken (Nat.le_succ _)).symm.trans
    ((e i b).shift (by omega)))

#print axioms carry
#print axioms fixed_start
end
end SigmaBittern

/- The mean of a proper nonempty state set is defined in a field of prime order and follows the same affine step. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable [Fact p.Prime]

def lin (a b g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ZMod p) : ZMod p :=
  ((a k:ZMod p)*z+(b k:ZMod p))/(g k:ZMod p)

def avg (S : Finset (ZMod p)) : ZMod p := (∑ z∈S,z)/(S.card : ZMod p)

lemma units (S : Finset (ZMod p)) (h : S.Nonempty) (e : 0∉S) :
    (S.card : ZMod p)≠0 := by
  have k : S ⊂ univ := ssubset_iff_of_subset (subset_univ S) |>.mpr ⟨0,mem_univ _,e⟩
  have l := card_lt_card k
  rw [card_univ,ZMod.card] at l
  exact (ZMod.natCast_eq_zero_iff S.card p).not.mpr (Nat.not_dvd_of_pos_of_lt (card_pos.mpr h) l)

lemma inject (u : a k < p) (v : g k < p) (a' : 0 < a k) (g' : 0 < g k) :
    Injective (lin a b g p k) := by
  have l : (a k : ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt a' u)
  have h : (g k : ZMod p)≠0 :=
    (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt g' v)
  intro x y t
  exact mul_left_cancel₀ l (add_right_cancel ((div_left_inj' h).mp t))

lemma mean (S : Finset (ZMod p)) (h : S.Nonempty) (e : 0∉S)
    (u : Injective (lin a b g p k)) :
    avg (S.image (lin a b g p k)) = lin a b g p k (avg S) := by
  have j := units S h e
  rw [avg,avg,card_image_of_injective S u, sum_image u.injOn]
  simp only [lin,← Finset.sum_div,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [div_right_comm]
  congr 1
  rw [add_div,mul_div_cancel_left₀ _ j,←mul_div_assoc,Finset.mul_sum]

#print axioms lin
#print axioms avg
#print axioms units
#print axioms inject
#print axioms mean
end
end SigmaBittern

/- Reducing the observation length gives a coded solution of the affine equations for each large prime. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

structure Bounds (c a b g : ℕ → ℕ) (B : ℕ) : Prop where
  pos : ∀ i,0 < g (c i)
  up : ∀ i,g (c i)< a (c i)
  mul : ∀ i,a (c i)≤ B
  add : ∀ i,b (c i)≤ B

def Law (c x a b g : ℕ → ℕ) :=
  ∀ i,g (c i)*x (i+1)=a (c i)*x i+b (c i)

def Avoid (x : ℕ → ℕ) (B : ℕ) :=
  ∀ p : ℕ,p.Prime → B< p → ∃ A,∀ i≥ A,¬p∣x i

def Shadow (c a b g : ℕ → ℕ) (A m p : ℕ) :=
  ∃ y : ℕ → ZMod p,(∀ i≥ A,∀ j≥ A,Same c i j m → y i=y j) ∧
    ∀ i≥ A,(g (c i):ZMod p)*y (i+1)= (a (c i):ZMod p)*y i+(b (c i):ZMod p)

lemma motion [Fact p.Prime] (k : Bounds c a b g B) (s : Law c x a b g) (l : B< p) :
    Permutes c (fun i => (x i:ZMod p)) (lin a b g p) := by
  have g₀ (i : ℕ) : (g (c i):ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (k.pos i) ((k.up i).trans ((k.mul i).trans_lt l)))
  constructor
  · intro i
    rw [lin,eq_div_iff (g₀ i),mul_comm]
    simpa only [Nat.cast_mul,Nat.cast_add] using congrArg (Nat.cast : ℕ → ZMod p) (s i)
  intro i
  exact inject ((k.mul i).trans_lt l) ((k.up i).trans ((k.mul i).trans_lt l))
    ((k.pos i).trans (k.up i)) (k.pos i)

lemma project [Fact p.Prime] (k : Bounds c a b g B) (s : Law c x a b g)
    (o : Avoid x B) (h : Gaps c) (z : ∀ j≥ m,¬Split c j)
    (e : ∀ i≥ A,Often c i (m+1)) (l : B< p) : Shadow c a b g A m p := by
  obtain ⟨J,u⟩ := o p (Fact.out) l
  have w := motion k s l
  obtain ⟨N,D,v⟩ := carry h w 0 J (fun i t => (ZMod.natCast_eq_zero_iff _ _).not.mpr (u i t))
  let f (i : ℕ) := avg (states c (fun j => (x j:ZMod p)) J i N)
  have d (i : ℕ) (t : D≤ i) : f (i+1)=lin a b g p (c i) (f i) := by
    obtain ⟨x',y',z'⟩ := v i t
    unfold f
    rw [←z']
    convert mean _ x' y' (w.inj i) using 2
    congr 1
    exact Subsingleton.elim _ _
  have j : Forward c f := by
    refine ⟨D,fun i r k' q u' b' => ?_⟩
    rw [d i r,d k' q,b',u']
  have r : Code c f N :=
    ⟨0,fun _ _ _ _ eq => congrArg avg (same_states _ eq J)⟩
  obtain ⟨y,a',v'⟩ := fixed_start e (decode h j z r) d
  refine ⟨y,a',fun i t => ?_⟩
  have g₀ : (g (c i):ZMod p)≠0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt (k.pos i) ((k.up i).trans ((k.mul i).trans_lt l)))
  rw [v' i t,lin,mul_div_cancel₀ _ g₀]

#print axioms Bounds
#print axioms Law
#print axioms Avoid
#print axioms Shadow
#print axioms motion
#print axioms project
end
end SigmaBittern

/- Bounds for the numerator and denominator of a fixed point forced by a return of length at most L. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

def Step (c a b g : ℕ → ℕ) (A : ℕ) (y : ℕ → ZMod p) :=
  ∀ i≥ A, (g (c i):ZMod p)*y (i+1)=(a (c i):ZMod p)*y i+(b (c i):ZMod p)

lemma evaluate (h : Bounds c a b g B) (l : A≤ i) (n : ℕ) :
    ∃ u v w : ℕ, 0< v ∧ v≤ u ∧ (0< n → v< u) ∧ u≤(2*B)^n ∧ w≤(2*B)^n ∧
      ∀ p : ℕ,∀ y : ℕ → ZMod p,Step c a b g A y →
        (v:ZMod p)*y (i+n)=(u:ZMod p)*y i+(w:ZMod p) := by
  induction n with
  | zero => exact ⟨1,1,0,by decide,le_rfl,by omega,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,v,w,k,t,_,x,z,f⟩ := ih
    have j := h.pos (i+n)
    have e := h.up (i+n)
    have r := h.mul (i+n)
    have q := h.add (i+n)
    have s := (Nat.mul_lt_mul_of_pos_right e k).trans_le
      (Nat.mul_le_mul_left (a (c (i+n))) t)
    refine ⟨a (c (i+n))*u,g (c (i+n))*v,a (c (i+n))*w+v*b (c (i+n)),
      mul_pos j k,s.le,fun _ => s,?_,?_,?_⟩
    · rw [pow_succ']
      exact Nat.mul_le_mul (by omega) x
    · rw [pow_succ',show 2*B*((2*B)^n)=B*((2*B)^n)+B*((2*B)^n) by ring,mul_comm v]
      exact Nat.add_le_add (Nat.mul_le_mul r z) (Nat.mul_le_mul q (t.trans x))
    intro p y a'
    have d := a' (i+n) (by omega)
    rw [←Nat.add_assoc]
    push_cast
    linear_combination (v:ZMod p)*d+(a (c (i+n)):ZMod p)*(f p y a')

def amount (B L : ℕ) := ((2*B)^L).factorial

lemma center (h : Bounds c a b g B) (l : A≤ i) (v : 0< n) (s : n≤ L) :
    ∃ H : ℕ,H≤ amount B L*(2*B)^L ∧
    ∀ p : ℕ,∀ y : ℕ → ZMod p,Step c a b g A y → y i=y (i+n) →
        (amount B L:ZMod p)*y i+(H:ZMod p)=0 := by
  obtain ⟨u,d,w,k,g',t,x,z,f⟩ := evaluate h l n
  have r : (2*B)^n≤(2*B)^L := Nat.pow_le_pow_right
    (by have := h.pos i; have := h.up i; have := h.mul i;omega) s
  have c' := t v
  have j : u-d ∣ amount B L := Nat.dvd_factorial (by omega) (by omega)
  let E := amount B L/(u-d)
  refine ⟨E*w,Nat.mul_le_mul (Nat.div_le_self ..) (z.trans r),?_⟩
  intro p y a' o
  have h' := f p y a'
  rw [←o] at h'
  have e : (amount B L:ZMod p)=(E:ZMod p)*((u:ZMod p)-(d:ZMod p)) := by
    rw [←Nat.cast_sub g',←Nat.cast_mul]
    exact congrArg _ (Nat.div_mul_cancel j).symm
  rw [e,Nat.cast_mul]
  linear_combination -(E:ZMod p)*h'

#print axioms Step
#print axioms evaluate
#print axioms amount
#print axioms center
end
end SigmaBittern

/- A single bounded rational particular solution works at all sufficiently late positions. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

def Centered (c a b g : ℕ → ℕ) :=
  ∃ A D K : ℕ,0< D ∧ ∃ H : ℕ → ℕ,(∀ i,H i ≤ K) ∧
    ∀ i≥ A,g (c i)*H (i+1)+D*b (c i)=a (c i)*H i

lemma length (h : Gaps c) (m : ℕ) :
    ∃ A L,∀ i≥ A,∃ n,0< n ∧ n≤ L ∧ Same c i (i+n) m := by
  obtain ⟨A,L,s⟩ := h m
  refine ⟨A,L+1,?_⟩
  intro i t
  obtain ⟨j,u,v,k⟩ := s i t (i+1) (by omega)
  exact ⟨j-i,by omega,by omega,by rwa [Nat.add_sub_of_le (by omega : i≤ j)]⟩

lemma recover (h : Bounds c a b g B) (d : Gaps c)
    (l : ∀ p : ℕ,p.Prime → B< p → Shadow c a b g A m p) : Centered c a b g := by
  obtain ⟨J,L,u⟩ := length d m
  let D := amount B L
  let K := D*(2*B)^L
  have t (i : ℕ) : ∃ H : ℕ,H≤ K ∧
      ∀ p : ℕ,∀ y : ℕ → ZMod p,Step c a b g A y →
      (∀ i≥ A,∀ j≥ A, Same c i j m → y i=y j) → A+J≤ i →
        (D:ZMod p)*y i+(H:ZMod p)=0 := by
    by_cases v : A+J≤ i
    · obtain ⟨n,r,s,z⟩ := u i (by omega)
      obtain ⟨H,k,w⟩ := center h (by omega : A≤ i) r s
      exact ⟨H,k,fun p y f e _ => w p y f (e _ (by omega) _ (by omega) z)⟩
    exact ⟨0,Nat.zero_le _,fun _ _ _ _ y => (v y).elim⟩
  choose H s k using t
  refine ⟨A+J,D,K,Nat.factorial_pos _,H,s,?_⟩
  intro i v
  let X := g (c i)*H (i+1)+D*b (c i)
  let Y := a (c i)*H i
  obtain ⟨p,r,q⟩ := Nat.exists_infinite_primes (B+X+Y+1)
  obtain ⟨y,f,e⟩ := l p q (by omega)
  have b₀ : (X:ZMod p)=(Y:ZMod p) := by
    unfold X Y
    push_cast
    linear_combination (g (c i):ZMod p)*(k (i+1) p y e f (by omega)) -
      (a (c i):ZMod p)*(k i p y e f v) - (D:ZMod p)*(e i (by omega))
  have h₀ : X%p=Y%p := (ZMod.natCast_eq_natCast_iff ..).mp b₀
  rw [Nat.mod_eq_of_lt (by omega : X< p),Nat.mod_eq_of_lt (by omega : Y< p)] at h₀
  exact h₀

theorem centered (k : Bounds c a b g B) (s : Law c x a b g)
    (o : Avoid x B) (h : Gaps c) (z : ∀ j≥ m,¬Split c j) : Centered c a b g := by
  obtain ⟨A,e⟩ := h.late (m+1)
  apply recover (A:=A) (m:=m) k h
  intro p q t
  let _ : Fact p.Prime := ⟨q⟩
  exact project k s o h z e t

#print axioms Centered
#print axioms length
#print axioms recover
#print axioms centered
end
end SigmaBittern

/- A maximal set of prime orders can be made large simultaneously. The remaining orders stay bounded whenever those orders are large. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

def Deep (y : ℕ → ℕ) (T : Finset ℕ) :=
  ∀ n : ℕ,∃ i≥ n, ∀ p∈T,n ≤ (y i).factorization p

lemma maximal (y : ℕ → ℕ) (S : Finset ℕ) :
    ∃ T : Finset ℕ, T⊆S ∧ Deep y T ∧ ∃ K : ℕ, ∀ i≥ K,
      (∀ p∈T,K≤(y i).factorization p) → ∀ p∈S,p∉T → (y i).factorization p < K := by
  let L := S.powerset.filter (Deep y)
  have r : (∅ : Finset ℕ)∈L :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun n => ⟨n,le_rfl,by simp⟩⟩
  obtain ⟨T,t,w⟩ := exists_max_image L Finset.card ⟨_,r⟩
  obtain ⟨u,h⟩ := mem_filter.mp t
  have q := mem_powerset.mp u
  have g (p : ℕ) : ∃ n,∀ i≥ n,(∀ r∈T,n≤(y i).factorization r) →
      p∈S → p∉T → (y i).factorization p< n := by
    by_contra! e
    obtain ⟨_,_,_,p₀,p₁,_⟩ := e 0
    have z : insert p T ∈ L := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset p₀ q),?_⟩
      intro n
      obtain ⟨i,a,b,_,_,d⟩ := e n
      refine ⟨i,a,?_⟩
      intro k j
      rcases mem_insert.mp j with rfl|l
      · exact d
      exact b k l
    have m := w _ z
    rw [card_insert_of_notMem p₁] at m
    omega
  choose N z using g
  obtain ⟨K,v⟩ := (S.image N).exists_le
  refine ⟨T,q,h,K,fun i a b p s l => ?_⟩
  have k := v (N p) (mem_image_of_mem N s)
  exact (z p i (k.trans a) (fun r e => k.trans (b r e)) s l).trans_le k

def Slope (c y a g : ℕ → ℕ) (A : ℕ) :=
  ∀ i≥ A,g (c i)*y (i+1)=a (c i)*y i

lemma orders (k : Bounds c a b g B) (w : Slope c y a g A) (v : ∀ i,0< y i)
    (i n p : ℕ) (l : A≤ i) :
    (y i).factorization p ≤ n*B+(y (i+n)).factorization p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have j := k.pos (i+n)
    have r := ((k.up (i+n)).trans_le (k.mul (i+n))).le
    have s := Nat.factorization_lt p j.ne'
    have f := congrArg (fun z : ℕ => z.factorization p) (w (i+n) (by omega))
    simp only [Nat.factorization_mul j.ne' (v _).ne',
      Nat.factorization_mul (j.trans (k.up (i+n))).ne' (v _).ne',Finsupp.add_apply] at f
    rw [Nat.succ_mul,←Nat.add_assoc i n 1]
    omega

#print axioms Deep
#print axioms maximal
#print axioms Slope
#print axioms orders
end
end SigmaBittern

/- Common scaling preserves congruence on intervals with controlled prime orders. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {T : Finset ℕ} {X Y U V : ℕ}

def Ready (M K : ℕ) (T : Finset ℕ) (X : ℕ) :=
  (∀ p∈T,M≤ X.factorization p) ∧
  ∀ p∈M.primeFactors,p∉T → X.factorization p< K

lemma propagate (m : 0< M) (x : 0< X) (d : Ready M K T X)
    (a : Ready M K T U) (b : Ready M K T V)
    (l : U≤ V) (e : X*U ≡ X*V [MOD M^(K+M)]) : U ≡ V [MOD M] := by
  rcases l.eq_or_lt with rfl|t
  · exact Nat.ModEq.refl _
  have z : 0< V-U := by omega
  have j := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left X t.le)).mp e
  rw [←Nat.mul_sub] at j
  apply (Nat.modEq_iff_dvd' t.le).mpr
  apply (Nat.factorization_prime_le_iff_dvd m.ne' z.ne').mp
  intro p pr
  by_cases o : p∣M
  · have v := Nat.factorization_lt p m.ne'
    by_cases h : p∈T
    · apply (pr.pow_dvd_iff_le_factorization z.ne').mp
      apply Nat.dvd_sub
      · exact (pow_dvd_pow p (v.le.trans (b.1 p h))).trans (Nat.ordProj_dvd _ _)
      · exact (pow_dvd_pow p (v.le.trans (a.1 p h))).trans (Nat.ordProj_dvd _ _)
    have w := d.2 p (Nat.mem_primeFactors.mpr ⟨pr,o,m.ne'⟩) h
    have k : p^(K+M) ∣ X*(V-U) := (pow_dvd_pow_of_dvd o _).trans j
    have r := (pr.pow_dvd_iff_le_factorization (mul_pos x z).ne').mp k
    rw [Nat.factorization_mul x.ne' z.ne',Finsupp.add_apply] at r
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd o]
  exact Nat.zero_le _

lemma relation (m : 0< M) (x : 0< X) (d : Ready M K T X)
    (a : Ready M K T U) (b : Ready M K T V)
    (f : X≡Y [MOD M^(K+M)]) (q : X*V=Y*U) : U ≡ V [MOD M] := by
  have z := f.mul_right U
  rw [←q] at z
  rcases le_total U V with l|l
  · exact propagate m x d a b l z
  exact (propagate m x d b a l z.symm).symm

#print axioms Ready
#print axioms propagate
#print axioms relation
end
end SigmaBittern

/- Arbitrarily long intervals on which the same modulus controls all ratio comparisons. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {T : Finset ℕ} {X Y U V : ℕ}

theorem windows (k : Bounds c a b g B) (w : Slope c y a g A) (v : ∀ i,0< y i)
    (M : ℕ) : ∃ T K, ∀ L J : ℕ,∃ j≥ J,∀ i,j≤ i → i≤ j+L → Ready M K T (y i) := by
  obtain ⟨T,_,z,K,d⟩ := maximal y M.primeFactors
  refine ⟨T,K,?_⟩
  intro L J
  obtain ⟨j,h,f⟩ := z (A+J+K+M+L*B)
  refine ⟨j,by omega,?_⟩
  intro i l r
  have b (p : ℕ) (e : p∈T) : K+M≤(y i).factorization p := by
    have u := orders k w v j (i-j) p (by omega)
    rw [Nat.add_sub_of_le l] at u
    have t := Nat.mul_le_mul_right B (show i-j≤ L by omega)
    have := f p e
    omega
  exact ⟨fun p e => (Nat.le_add_left M K).trans (b p e),
    d i (by omega) (fun p e => (Nat.le_add_right K M).trans (b p e))⟩

lemma cross (k : Bounds c a b g B) (w : Slope c y a g A) (u : A≤ i) (v : A≤ j)
    (e : Same c i j n) : y i*y (j+n)=y j*y (i+n) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have t := ih (e.weaken (Nat.le_succ _))
    have s := w (j+n) (by omega)
    rw [←e n (by omega)] at s
    apply mul_left_cancel₀ (k.pos (i+n)).ne'
    rw [←Nat.add_assoc j n 1,←Nat.add_assoc i n 1,mul_left_comm _ (y i),s,
      mul_left_comm _ (y j),w (i+n) (by omega),mul_left_comm (y i),
      mul_left_comm (y j),t]

def Reads (x c : ℕ → ℕ) (M : ℕ) :=
  ∀ i j,x i ≡ x j [MOD M] → c i=c j

def Offset (c a b g H : ℕ → ℕ) (A D : ℕ) :=
  ∀ i≥ A,g (c i)*H (i+1)+D*b (c i)=a (c i)*H i

lemma adjusted {H : ℕ → ℕ} (w : Law c x a b g) (e : Offset c a b g H A D) :
    Slope c (fun i => D*x i+H i) a g A := by
  intro i v
  dsimp
  rw [mul_add,mul_left_comm,w,mul_add,mul_left_comm D,add_assoc,
    add_comm (D*b (c i)),e i v,mul_add]

#print axioms windows
#print axioms cross
#print axioms Reads
#print axioms Offset
#print axioms adjusted
end
end SigmaBittern

/- A collisioned pair of bounded offset and residue forces identical letters up to the end of a controlled interval. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}
variable {T : Finset ℕ} {X Y U V : ℕ}
variable {H : ℕ → ℕ} {Q : ℕ}

lemma follow (k : Bounds c a b g B) (s : Slope c y a g A) (v : ∀ i,0< y i)
    (r : Reads x c M) (w : Offset c a b g H A D) (e : ∀ i,y i=D*x i+H i)
    (m : 0< M) (d : 0< D) (l : A≤ i) (t : A≤ j) (f : H i=H j)
    (q : y i≡y j [MOD (D*M)^(K+D*M)]) (u : i≤ j)
    (z : ∀ k,i≤ k → k≤ j+n → Ready (D*M) K T (y k)) :
    Same c i j n ∧ H (i+n)=H (j+n) := by
  induction n with
  | zero => exact ⟨fun _ h => by omega,by simpa using f⟩
  | succ n ih =>
    obtain ⟨b',h⟩ := ih (fun k o a' => z _ o (by omega))
    have g' := relation (mul_pos d m) (v i) (z i le_rfl (by omega))
      (z (i+n) (by omega) (by omega)) (z (j+n) (by omega) (by omega))
      q (cross k s l t b')
    rw [e (i+n),e (j+n),h] at g'
    have j' := r _ _ (Nat.ModEq.mul_left_cancel' d.ne' ((Nat.ModEq.refl (H (j+n))).add_right_cancel g'))
    refine ⟨b'.last j',?_⟩
    have a' := w (i+n) (by omega)
    rw [j',h] at a'
    rw [←Nat.add_assoc i n 1,←Nat.add_assoc j n 1]
    exact mul_left_cancel₀ (k.pos (j+n)).ne' (Nat.add_right_cancel
      (a'.trans (w (j+n) (by omega)).symm))

lemma collision (y : ℕ → ℕ) (h : ∀ i,H i≤ K) (m : 0< M) (j : ℕ) :
    ∃ i≥ j,∃ l> i,l≤ j+(K+1)*M ∧ H i=H l ∧ y i≡y l [MOD M] := by
  let f (i : Fin ((K+1)*M+1)) : Fin (K+1) × Fin M :=
    (⟨H (j+i),Nat.lt_succ_of_le (h _)⟩,⟨y (j+i)%M,Nat.mod_lt _ m⟩)
  obtain ⟨a,b,e,v⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have r : H (j+a)=H (j+b) := congrArg (fun z => z.1.val) v
  have s : y (j+a)%M=y (j+b)%M := congrArg (fun z : Fin (K+1) × Fin M => z.2.val) v
  rcases lt_or_gt_of_ne e with l|l
  · exact ⟨j+a,by omega,j+b,by omega,by omega,r,s⟩
  exact ⟨j+b,by omega,j+a,by omega,by omega,r.symm,s.symm⟩

#print axioms follow
#print axioms collision
end
end SigmaBittern

/- Arbitrarily long repeats with bounded period imply a periodic tail under the bounded gaps hypothesis. -/

namespace SigmaBittern
noncomputable section
open Function Finset
open scoped Classical
variable {c x y a b g : ℕ → ℕ} {i j k l m n r s t u v A B C D K L M N p : ℕ}

def Powers (c : ℕ → ℕ) :=
  ∃ P : ℕ,∀ n J : ℕ,∃ i≥ J,∃ d : ℕ,0< d ∧ d≤ P ∧ Same c i (i+d) n

def Periodic (c : ℕ → ℕ) :=
  ∃ J d : ℕ, 0< d ∧ ∀ i≥ J,c i=c (i+d)

theorem powers (k : Bounds c a b g B) (s : Law c x a b g) (v : ∀ i,0< x i)
    (r : Reads x c M) (m : 0< M) (t : Centered c a b g) : Powers c := by
  obtain ⟨A,D,K,d,H,h,f⟩ := t
  let y (i : ℕ) := D*x i+H i
  have e : Slope c y a g A := adjusted s f
  have u (i : ℕ) : 0< y i := Nat.add_pos_left (mul_pos d (v i)) _
  obtain ⟨T,C,z⟩ := windows k e u (D*M)
  let V := (D*M)^(C+D*M)
  have j : 0< V := pow_pos (mul_pos d m) _
  let P := (K+1)*V
  refine ⟨P,?_⟩
  intro n J
  obtain ⟨a',l,b'⟩ := z (P+n) (A+J)
  obtain ⟨i,p,l',w,g',i',j'⟩ := collision y h j a'
  change l'≤ a'+P at g'
  refine ⟨i,by omega,l'-i,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le w.le]
  exact (follow k e u r f (fun _ => rfl) m d (by omega) (by omega) i' j' w.le
    (n:=n) (T:=T) (fun t l₀ l₁ => b' t (by omega) (by omega))).1

theorem periodic (h : Gaps c) (s : Powers c) : Periodic c := by
  obtain ⟨P,b⟩ := s
  obtain ⟨A,L,w⟩ := h (P+1)
  obtain ⟨i,v,d,t,r,k⟩ := b (L+1) A
  refine ⟨A,d,t,fun j l => ?_⟩
  obtain ⟨u,g,e,z⟩ := w j l i v
  have a := k (u-i) (by omega)
  have b₀ : c j=c u := by simpa using z 0 (Nat.succ_pos _)
  rw [Nat.add_sub_of_le g,show i+d+(u-i)=u+d by omega] at a
  exact b₀.trans (a.trans (z d (by omega)).symm)

theorem dichotomy (k : Bounds c a b g B) (s : Law c x a b g) (v : ∀ i,0< x i)
    (r : Reads x c M) (m : 0< M) (o : Avoid x B) (h : Gaps c) :
    Periodic c ∨ ∀ N,∃ n≥ N,Split c n := by
  refine or_iff_not_imp_right.mpr fun f => ?_
  push Not at f
  obtain ⟨N,z⟩ := f
  exact periodic h (powers k s v r m (centered k s o h z))

#print axioms Powers
#print axioms Periodic
#print axioms powers
#print axioms periodic
#print axioms dichotomy
end
end SigmaBittern
