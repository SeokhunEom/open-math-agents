import SigmaIndexBudget
import SigmaTreeEncode

/-! A bounded list for every rich run with arbitrary causal queries and composite rough companions. -/

/-! A square-root companion can be any integer all of whose prime factors exceed the cutoff. -/

namespace SigmaCrane
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}
open SigmaIndex hiding top View Feasible alternatives budget split

def Clear (L A : ℕ) := ∀ r : ℚ,Safe L r → r.num.natAbs.Coprime A

lemma prime (a : A.Prime) (t : L< A) : Clear L A :=
  fun _ h => (h.prime a t).1

lemma Clear.mul {D : ℕ} (a : Clear L A) (b : Clear L D) : Clear L (A*D) :=
  fun r h => (a r h).mul_right (b r h)

lemma Clear.square (a : Clear L A) : Clear L (A^2) :=
  fun r h => (a r h).pow_right 2

lemma top (h : Safe L r) (q : Clear L Q)
    (v : ∀ z,T z → S z) (s : Rich B S) (u : Bounded B y) (o : S y)
    (m : Integral x T) (z : r^2*form x y=Q) :
    r.num.natAbs ∣ index B T / index B S := by
  have a : (r.num^2).natAbs.Coprime ((r.den:ℤ)^2*Q).natAbs := by
    simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    exact ((r.reduced.pow_right 2).mul_right (q r h)).pow_left 2
  apply dvd_trans _ (gain v s u o m a (by
    rw [Int.cast_pow,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_natCast,
      ←clear_ratio r,mul_pow,mul_assoc,z]))
  rw [Int.natAbs_pow]
  exact dvd_pow_self _ (by decide : 2≠0)

def View (L : ℕ) (f : Duo I) (x : I → ℚ) :=
  ∃ a q : ℕ,Clear L a ∧ q.Prime ∧ L< q ∧ form f.1 x=a ∧ form f.2 x=q

def Feasible (B L : ℕ) (S : (I → ℚ) → Prop) (f : Duo I) :=
  ∃ x,Bounded B x ∧ S x ∧ View L f x

lemma divides (h : Ratio L e f r)
    (s : Rich B S) (v : ∀ x,T x → S x) (m : Both e T) (w : Feasible B L S f) :
    r.num.natAbs ∣ index B T/index B S ∧ r.den ∣ index B T/index B S := by
  obtain ⟨x,b,o,a,q,y,z,d,r₁,r₂⟩ := w
  exact ⟨top h.good y v s b o m.1 ((h.eval x).2.symm.trans r₁),
    bottom h.good z d v s b o m.2 (by rw [(h.eval x).1,r₂])⟩

#print axioms prime
#print axioms Clear.mul
#print axioms Clear.square
#print axioms top
#print axioms divides
end
end SigmaCrane

/-! Branch budgets for square divisors with composite companions. -/

namespace SigmaCrane
noncomputable section
open Filter Finset Module Matrix SigmaProbes SigmaMinor
open scoped Classical Matrix
variable {p m n k B : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
variable {x y a : I → ℚ} {M : Matrix I I ℚ} {H : Matrix I I ℤ}
variable {S T : (I → ℚ) → Prop} {u v : I → ℤ} {d g : ℕ} {r t : ℚ}

open SigmaForecast (Duo)
variable {e f b c : Duo I} {L A Q : ℕ}
open SigmaIndex hiding top View Feasible alternatives budget split

theorem alternatives {U : Finset (Duo I)}
    (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (a : ∀ f∈U,Mark x f ∧ Feasible B L S f ∧ Shared k e f ∧ ∃ r,Ratio L e f r) :
    U.card ≤ (options k (index B T/index B S)).card^2 := by
  have y : index B T/index B S ≠0 := by
    rw [ne_eq]
    apply Nat.ne_of_gt
    exact Nat.div_pos (Nat.le_of_dvd (limits t).1 (mono B v)) (limits s).1
  choose! r g using fun f h => (a f h).2.2.2
  rw [sq,←Finset.card_product]
  apply card_le_card_of_injOn (fun f => key (r f))
  · intro f h
    obtain ⟨_,w,c,_⟩ := a f h
    have i := divides (g f h) s v m w
    have b := (g f h).rough c
    exact mem_product.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨i.1,y⟩,b.1⟩,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨i.2,y⟩,b.2⟩⟩
  exact fun i h j w => same (g i h) (g j w) (a i h).1 (a j w).1

theorem budget {U : Finset (Duo I)}
    (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (a : ∀ f∈U,Mark x f ∧ Feasible B L S f ∧ Shared (2*k) e f ∧ ∃ r,Ratio L e f r) :
    U.card^k * index B S ≤ index B T := by
  apply (Nat.le_div_iff_mul_le (limits s).1).mp
  have y := Nat.div_pos (Nat.le_of_dvd (limits t).1 (mono B v)) (limits s).1
  apply (Nat.pow_le_pow_left (alternatives s t v m a) k).trans
  rw [←pow_mul]
  exact count _ y.ne'

theorem split (s : Rich B S) (t : Rich B T) (v : ∀ z,T z → S z) (m : Both e T)
    (w : Mark x e) (h : Mark x f) (g : Feasible B L S e) (u : Feasible B L S f)
    (j : ∃ r,Ratio L e f r) (r : e≠f) :
    2 * index B S ≤ index B T := by
  have d := alternatives (k:=0) (U:={e,f}) s t v m (x:=x) (L:=L) (by
    intro a b
    rcases mem_insert.mp b with y|y
    · subst a; exact ⟨w,g,empty _ _,_,Ratio.refl _ _⟩
    rw [mem_singleton.mp y]
    exact ⟨h,u,empty _ _,j⟩)
  rw [card_pair r] at d
  apply (Nat.le_div_iff_mul_le (limits s).1).mp
  have q : (options 0 (index B T/index B S)).card≤ index B T/index B S :=
    (card_filter_le _ _).trans (Nat.card_divisors_le_self _)
  by_contra! no
  have z := Nat.pow_le_pow_left (show (options 0 (index B T/index B S)).card≤1 by omega) 2
  exact (by decide : ¬(2:ℕ) ≤ 1^2) (d.trans z)

#print axioms alternatives
#print axioms budget
#print axioms split
end
end SigmaCrane

/-! Record just the common transition rules and integer witnesses for each prefix. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}


structure Model (I : Type) where
  box : ℕ
  low : ℕ
  mark : I → ℚ
  decideAt : (ℕ → Duo I) → ℕ → Duo I

def cut (D : ℕ → Duo I) (n j : ℕ) := if j<n then D j else 0

def Model.ask (M : Model I) (D : ℕ → Duo I) (n : ℕ) := M.decideAt (cut D n) n

def Same (D E : ℕ → Duo I) (n : ℕ) := ∀ i< n,D i=E i

variable {D E F : ℕ → Duo I} {M : Model I}
lemma Same.refl (D : ℕ → Duo I) (n : ℕ) : Same D D n := fun _ _ => rfl
lemma Same.symm (v : Same D E n) : Same E D n := fun _ i => (v _ i).symm
lemma Same.trans (v : Same D E n) (w : Same E F n) : Same D F n :=
  fun _ i => (v _ i).trans (w _ i)
lemma Same.shrink (v : Same D E n) (t : j≤ n) : Same D E j :=
  fun i a => v i (a.trans_le t)
lemma Same.succ (v : Same D E n) (u : D n=E n) : Same D E (n+1) := by
  intro j h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with a|a
  · rwa [a]
  exact v _ a
lemma Same.ask (v : Same D E n) (M : Model I) : M.ask D n=M.ask E n := by
  have h : cut D n=cut E n := by
    funext j
    unfold cut
    split
    · exact v _ ‹_›
    · rfl
  rw [Model.ask,Model.ask,h]

variable [Fintype I]

def Fits (e : Duo I) (x : I → ℚ) :=
  (∃ z : ℤ,form e.1 x=z) ∧ ∃ z : ℤ,form e.2 x=z

def keep (D : ℕ → Duo I) (n : ℕ) (x : I → ℚ) := ∀ i< n,Fits (D i) x

def Model.weight (M : Model I) (D : ℕ → Duo I) (n : ℕ) := index M.box (keep D n)

structure Path (M : Model I) (D : ℕ → Duo I) (n : ℕ) : Prop where
  rich : Rich M.box (keep D n)
  good : ∀ j< n, Feasible M.box M.low (keep D j) (D j)
  mark : ∀ j< n,Mark M.mark (D j)
  ask : ∀ j< n,∃ r,Ratio M.low (D j) (M.ask D j) r

#print axioms Same.refl
#print axioms Same.symm
#print axioms Same.trans
#print axioms Same.shrink
#print axioms Same.succ
#print axioms Same.ask
end
end SigmaCrane

/-! Preserve feasibility and monotone indices on shorter prefixes. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

lemma Same.keep_eq (v : Same D E n) : keep D n=keep E n := by
  funext x
  exact propext (forall_congr' fun i => forall_congr' fun h => by rw [v i h])

lemma Same.weight (v : Same D E n) (M : Model I) : M.weight D n=M.weight E n := by
  rw [Model.weight,Model.weight,v.keep_eq]

lemma trunc (D : ℕ → Duo I) (v : j≤ n) (x : I → ℚ) (g : keep D n x) : keep D j x :=
  fun i h => g i (h.trans_le v)

lemma Path.take (v : Path M D n) (h : j≤ n) : Path M D j where
  rich := by
    obtain ⟨H,t,b,a⟩ := v.rich
    exact ⟨H,t,b,fun i => trunc D h _ (a i)⟩
  good i t := v.good i (t.trans_le h)
  mark i t := v.mark i (t.trans_le h)
  ask i t := v.ask i (t.trans_le h)

lemma Path.limit (v : Path M D n) :
    0< M.weight D n ∧ M.weight D n ≤ cap I M.box := limits v.rich

lemma Path.inc (v : Path M D n) (h : j≤ n) : M.weight D j≤ M.weight D n :=
  Nat.le_of_dvd v.limit.1 (SigmaIndex.mono _ (trunc D h))

lemma both (D : ℕ → Duo I) (j : ℕ) : Both (D j) (keep D (j+1)) :=
  ⟨fun _ t => (t j (Nat.lt_succ_self _)).1,fun _ t => (t j (Nat.lt_succ_self _)).2⟩

lemma pair (v : Path M D n) (w : Path M E m) (h : Same D E j) (s : j< n) (t : j< m) :
    ∃ r,Ratio M.low (D j) (E j) r := by
  obtain ⟨r,a⟩ := v.ask j s
  obtain ⟨b,k⟩ := w.ask j t
  rw [h.ask M] at a
  exact ⟨_,a.trans k.inv⟩

#print axioms Same.keep_eq
#print axioms Same.weight
#print axioms trunc
#print axioms Path.take
#print axioms Path.limit
#print axioms Path.inc
#print axioms both
#print axioms pair
end
end SigmaCrane

/-! A divergence doubles the index, making continuations within a dyadic class unique. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

def Model.score (M : Model I) (D : ℕ → Duo I) (n : ℕ) := Nat.log 2 (M.weight D n)

lemma branch (v : Path M D n) (w : Path M E m) (h : Same D E j)
    (s : j< n) (t : j< m) (d : D j≠E j) : 2*M.weight D j ≤ M.weight D (j+1) := by
  have y := w.good j t
  rw [←h.keep_eq] at y
  exact SigmaCrane.split (v.take s.le).rich (v.take s).rich (trunc D (Nat.le_succ _)) (both D j)
    (v.mark _ s) (w.mark _ t) (v.good _ s) y (pair v w h s t) d

lemma Path.agree (v : Path M D n) (w : Path M E m)
    (h : Same D E j) (s : j≤ n) (t : M.score D n≤ M.score D j)
    (a : i≤ n) (b : i≤ m) : Same D E i := by
  induction i with
  | zero => exact fun k u => (Nat.not_lt_zero _ u).elim
  | succ k ih =>
    have r := ih (Nat.le_of_succ_le a) (Nat.le_of_succ_le b)
    apply r.succ
    by_cases q : k< j
    · exact h k q
    by_contra no
    have f := (branch v w r a b no).trans (v.inc a)
    have g := Nat.mul_le_mul_left 2 ((v.take (show k≤ n by omega)).inc (not_lt.mp q))
    have y : 2^(Nat.log 2 (M.weight D j)+1) ≤ M.weight D n := by
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2
        (v.take s).limit.1.ne')).trans (g.trans f)
    exact (Nat.not_succ_le_self (M.score D j))
      ((Nat.le_log_of_pow_le (by decide : 1<2) y).trans t)

#print axioms branch
#print axioms Path.agree
end
end SigmaCrane

/-! Remove the stopping length by choosing a compatible representative in each dyadic class. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]

def Link (M : Model I) (D : ℕ → Duo I) (n : ℕ) (E : ℕ → Duo I) (m : ℕ) :=
  M.score D n=M.score E m ∧ Same D E (min n m)

lemma Link.symm (h : Link M D n E m) : Link M E m D n :=
  ⟨h.1.symm,by rw [min_comm];exact h.2.symm⟩

theorem Link.trans (v : Path M D n) (w : Path M F j)
    (p : Link M D n E m) (q : Link M E m F j) : Link M D n F j := by
  refine ⟨p.1.trans q.1,?_⟩
  by_cases s : min n j ≤ m
  · exact (p.2.shrink (by omega)).trans (q.2.shrink (by omega))
  have a : Same D E m := p.2.shrink (by omega)
  have b : Same E F m := q.2.shrink (by omega)
  apply v.agree w (a.trans b) (by omega) _ (min_le_left _ _) (min_le_right _ _)
  rw [p.1,Model.score,Model.score,a.weight M]

def Pool (M : Model I) (D : ℕ → Duo I) (n i : ℕ) (a : Duo I) :=
  ∃ E m,Path M E m ∧ Link M D n E m ∧ i< m ∧ a=E i

def select (P : Duo I → Prop) := if h : ∃ a,P a then h.choose else 0

def recordRow (M : Model I) (D : ℕ → Duo I) (n i : ℕ) := select (Pool M D n i)

theorem recordRowed (h : Path M D n) (v : i< n) : recordRow M D n i=D i := by
  have a : ∃ e,Pool M D n i e := ⟨_,D,n,h,⟨rfl,by rw [min_self];exact Same.refl _ _⟩,v,rfl⟩
  rw [recordRow,select,dite_eq_left a]
  obtain ⟨E,m,_,p,b,z⟩ := a.choose_spec
  exact z.trans (p.2 i (lt_min v b)).symm

theorem Link.recordRow_eq (v : Path M D n) (w : Path M E m)
    (p : Link M D n E m) : recordRow M D n=recordRow M E m := by
  funext i
  unfold recordRow
  apply congrArg select
  ext a
  constructor
  · rintro ⟨F,j,g,q,b,r⟩
    exact ⟨F,j,g,p.symm.trans w g q,b,r⟩
  rintro ⟨F,j,g,q,b,r⟩
  exact ⟨F,j,g,p.trans v g q,b,r⟩

#print axioms Link.symm
#print axioms Link.trans
#print axioms recordRowed
#print axioms Link.recordRow_eq
end
end SigmaCrane

/-! Partition a finite antichain by its next coefficient pair. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

lemma popular (t : S.Nonempty) (f : α → β) :
    ∃ x∈S,∃ U : Finset α,x∈U ∧ U⊆S ∧ (∀ y∈U,f y=f x) ∧
      S.card≤ U.card*(S.image f).card := by
  let g (y : β) := S.filter (fun x => f x=y)
  obtain ⟨a,b,c⟩ := (S.image f).exists_max_image (fun y => (g y).card) (t.image f)
  obtain ⟨x,h,rfl⟩ := mem_image.mp b
  refine ⟨x,h,g (f x),mem_filter.mpr ⟨h,rfl⟩,filter_subset _ _,
    fun _ m => (mem_filter.mp m).2,?_⟩
  apply card_le_mul_card_image_of_maps_to (fun y v => mem_image_of_mem f (s:=S) v)
  exact c

structure Family (M : Model I) (k : ℕ) (S : Finset α)
    (z : α → ℕ → Duo I) (len : α → ℕ) : Prop where
  path : ∀ x∈S,Path M (z x) (len x)
  diff : ∀ x∈S,∀ y∈S,Same (z x) (z y) (min (len x) (len y)) → x=y
  shared : ∀ x∈S,∀ y∈S,∀ i,i< len x → i< len y → Shared (2*k) (z x i) (z y i)

def Block (j : ℕ) (S : Finset α) (z : α → ℕ → Duo I) (len : α → ℕ) :=
  (∀ x∈S,j≤ len x) ∧ ∀ x∈S,∀ y∈S,Same (z x) (z y) j

lemma Family.sub (w : Family M k S z len) (h : U⊆S) : Family M k U z len :=
  ⟨fun _ t => w.path _ (h t),fun _ t _ u => w.diff _ (h t) _ (h u),
    fun _ t _ u => w.shared _ (h t) _ (h u)⟩

omit [Fintype I] in
lemma Block.next (w : Block j S z len) (v : ∀ x∈S,j< len x)
    (h : U⊆S) (e : ∀ y∈U,z y j=z x j) : Block (j+1) U z len :=
  ⟨fun _ t => v _ (h t),fun _ t _ u =>
    (w.2 _ (h t) _ (h u)).succ ((e _ t).trans (e _ u).symm)⟩

#print axioms popular
#print axioms Family.sub
#print axioms Block.next
end
end SigmaCrane

/-! Bound every sibling set by the index jump of each child. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

theorem Family.grow (w : Family M k S z len) (g : Block j S z len)
    (v : ∀ x∈S,j< len x) (b : x∈S) :
    (S.image (fun a => z a j)).card^k * M.weight (z x) j≤ M.weight (z x) (j+1) := by
  have t := w.path x b
  apply SigmaCrane.budget (L:=M.low) (x:=M.mark) (t.take (g.1 _ b)).rich
    (t.take (v _ b)).rich (trunc _ (Nat.le_succ _)) (both (z x) j)
  intro f h
  obtain ⟨y,r,rfl⟩ := mem_image.mp h
  have a := w.path y r
  have m := g.2 x b y r
  have e := a.good j (v _ r)
  rw [←m.keep_eq] at e
  exact ⟨a.mark j (v _ r),e,w.shared _ b _ r _ (v _ b) (v _ r),
    pair t a m (v _ b) (v _ r)⟩

lemma Family.stop (w : Family M k S z len) (g : Block j S z len)
    (b : x∈S) (h : len x≤ j) : S={x} := by
  apply eq_singleton_iff_unique_mem.mpr
  refine ⟨b,?_⟩
  intro y a
  exact w.diff y a x b ((g.2 y a x b).shrink ((min_le_right _ _).trans h))

#print axioms Family.grow
#print axioms Family.stop
end
end SigmaCrane

/-! Bound the weighted size of any guarded antichain by a single determinant. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

theorem Family.pack (w : Family M k S z len) (g : Block j S z len)
    (b : x∈S) (v : ∀ y∈S,len y≤ j+n) :
    S.card^k * M.weight (z x) j ≤ cap I M.box := by
  induction n generalizing S j x with
  | zero =>
    rw [w.stop g b (v _ b),card_singleton,one_pow,one_mul]
    exact ((w.path _ b).take (g.1 _ b)).limit.2
  | succ n ih =>
    by_cases a : ∀ y∈S,j< len y
    · obtain ⟨y,h,U,e,t,m,q⟩ := popular ⟨x,b⟩ (fun u => z u j)
      have r := ih (w.sub t) (g.next a t m) e
        (fun u d => by have := v u (t d);omega)
      rw [(g.2 _ b _ h).weight M]
      apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left q k)).trans
      rw [mul_pow,mul_assoc]
      convert! (Nat.mul_le_mul_left _ (w.grow g a h)).trans r using 1
      congr 5
      exact Subsingleton.elim _ _
    push Not at a
    obtain ⟨y,h,t⟩ := a
    rw [w.stop g h t,card_singleton,one_pow,one_mul]
    exact ((w.path _ b).take (g.1 _ b)).limit.2

theorem Family.bound (w : Family M k S z len) (b : x∈S) :
    S.card^k ≤ cap I M.box := by
  have g : Block 0 S z len :=
    ⟨fun _ _ => Nat.zero_le _,fun _ _ _ _ _ a => (Nat.not_lt_zero _ a).elim⟩
  have e := w.pack g b (n:=S.sup len) (by
    intro y t
    rw [zero_add]
    exact le_sup t)
  exact (Nat.le_mul_of_pos_right _ ((w.path _ b).take (Nat.zero_le _)).limit.1).trans e

#print axioms Family.pack
#print axioms Family.bound
end
end SigmaCrane

/-! All coded paths at one score form a list of subpower size. -/

namespace SigmaCrane
noncomputable section
open Filter Finset SigmaProbes SigmaMinor
open SigmaIndex hiding Feasible View
open SigmaForecast (Duo)
open scoped Classical
variable {p n m j k i a b h : ℕ} {I : Type}
variable {D E F : ℕ → Duo I} {M : Model I}
variable [Fintype I]
variable {α β : Type} {S U : Finset α} {x y : α}
variable {z : α → ℕ → Duo I} {len : α → ℕ}

abbrev Code (I : Type) (k : ℕ) := Fin (2^(2*k)) → I → ℚ

def Checks (C : Code I k) (D : ℕ → Duo I) (n : ℕ) :=
  ∀ p : Fin (2^(2*k)),p.val.Prime → ∀ j< n,padicNorm p.val (form (D j).2 (C p))=1

def box (M : Model I) (C : Code I k) (a : ℕ) : Set (ℕ → Duo I) :=
  {f | ∃ D n,Path M D n ∧ Checks C D n ∧ M.score D n=a ∧ recordRow M D n=f}

theorem bound {C : Code I k} {s : Finset (ℕ → Duo I)} (h : (s:Set _) ⊆ box M C a)
    (t : s.Nonempty) : s.card^k ≤ cap I M.box := by
  choose! z l w v e q using fun f (m : f∈s) => (show ∃ D n,Path M D n ∧ Checks C D n ∧
    M.score D n=a ∧ recordRow M D n=f from h m)
  obtain ⟨f,u⟩ := t
  apply Family.bound (z:=z) (len:=l) _ u
  refine ⟨w,?_,?_⟩
  · intro x b y g n
    have r : Link M (z x) (l x) (z y) (l y) := ⟨(e x b).trans (e y g).symm,n⟩
    exact (q x b).symm.trans ((r.recordRow_eq (w x b) (w y g)).trans (q y g))
  intro x b y g i m d p r c
  exact ⟨C ⟨p,c⟩,v x b ⟨p,c⟩ r i m,v y g ⟨p,c⟩ r i d⟩

theorem finite (M : Model I) (C : Code I k) (a : ℕ) (t : 0< k) :
    ∃ s : Finset (ℕ → Duo I),s.card^k ≤ cap I M.box ∧ ∀ f∈box M C a,f∈s := by
  have q : (box M C a).Finite := by
    by_contra y
    obtain ⟨s,m,e⟩ := Set.Infinite.exists_subset_card_eq y (cap I M.box+1)
    have v := bound m (card_pos.mp (by omega))
    exact (Nat.not_succ_le_self _) (by
      rw [e] at v
      exact (Nat.le_self_pow t.ne' _).trans v)
  refine ⟨q.toFinset,?_,fun _ m => q.mem_toFinset.mpr m⟩
  rcases q.toFinset.eq_empty_or_nonempty with h|h
  · simp [h,zero_pow t.ne']
  exact bound (M:=M) (C:=C) (a:=a) (by simp) h

#print axioms bound
#print axioms finite
end
end SigmaCrane

/-! The dyadic index and all fixed amounts of discrete data fit short lists. -/

namespace SigmaCrane
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Safe)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo)
open SigmaProbes (lift sample form Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}

lemma size (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5) :
    ∀ᶠ i in u,cap I (M i).box ≤ N i^(5*Fintype.card I+1) := by
  filter_upwards [b,l.eventually (eventually_ge_atTop (Fintype.card I).factorial)] with i a h
  rw [SigmaMinor.cap,pow_succ',pow_mul]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left a _)

theorem score (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5)
    (v : ∀ᶠ i in u,Path (M i) (D i) (n i)) :
    Small u N plain (fun i => (M i).score (D i) (n i)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply Dash.small _ l
  apply SigmaShift.low_exponent l (p:=2) (d:=5*Fintype.card I+1)
  filter_upwards [v,size l b] with i t q
  exact (Nat.pow_log_le_self 2 t.limit.1.ne').trans (t.limit.2.trans q)

lemma enumerate {α : Type} [Inhabited α] (s : Finset α) :
    ∃ f : ℕ → α,∀ x∈s,∃ j< s.card,x=f j := by
  obtain ⟨w,h⟩ := SigmaWidePath.list s le_rfl
  refine ⟨fun j => if e : j< s.card then w ⟨j,e⟩ else default,?_⟩
  intro x q
  obtain ⟨j,t⟩ := h x q
  exact ⟨j,j.isLt,by simpa only [dite_eq_left j.isLt] using t.symm⟩

#print axioms size
#print axioms score
#print axioms enumerate
end
end SigmaCrane

/-! A guarded prefix of arbitrary length has a single listed continuation code. -/

namespace SigmaCrane
noncomputable section
open Filter Finset OAI.NumberTheory.Vojta.Geometry Ultrafield
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Unbounded SigmaUltralog
open scoped Classical
open Module KaehlerDifferential SigmaVojta IntermediateField
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open Real (log)
open OAI.NumberTheory.Transcendence.FieldDerivation
open SigmaVolumeTest SigmaLookup SigmaDenominators
open SigmaVolumeModel
open SigmaRelativeBudget
open SigmaIntersection SigmaTripleCharts SigmaDense
open SigmaGenericPair (variableAt)
open SigmaCopies (pull pull_at)
open SigmaTables (Broad constants plain atIndex)
open SigmaWidePath (Tables)
open SigmaRange (Dash)
open SigmaProbes (form)

open SigmaMinor (Bounded Rich cap)
open SigmaIndex (Mark Ratio Safe)
open SigmaPad (Guard Anchor)
open SigmaForecast (Duo)
open SigmaProbes (lift sample form Relations tensor equation)
variable {u : Ultrafilter ℕ} {N : ℕ → ℕ} {l : Tendsto N u atTop} {p : ℕ} [Fact p.Prime]
variable {I : Type} [Fintype I] {Z : I → U u}
variable {M : ℕ → Model I} {D : ℕ → ℕ → Duo I} {n : ℕ → ℕ}
variable {A Q : ℕ → ℕ → ℕ} {d k : ℕ}

def Guarded (u : Ultrafilter ℕ) (N : ℕ → ℕ) (D : ℕ → ℕ → Duo I) (n : ℕ → ℕ) :=
  ∀ p : ℕ,p.Prime → ∃ E : ℕ → I → ℚ,Small u N plain E ∧
    ∀ᶠ i in u,∀ j< n i,padicNorm p (form (D i j).2 (E i))=1

lemma Guarded.checks (h : Guarded u N D n) (k : ℕ) :
    ∃ C : ℕ → Code I k,Small u N plain C ∧ ∀ᶠ i in u, Checks (C i) (D i) (n i) := by
  have e (p : Fin (2^(2*k))) : ∃ E : ℕ → I → ℚ,Small u N plain E ∧
      ∀ᶠ i in u,p.val.Prime → ∀ j< n i,padicNorm p.val (form (D i j).2 (E i))=1 := by
    by_cases a : p.val.Prime
    · obtain ⟨E,t,b⟩ := h p a
      exact ⟨E,t,b.mono fun _ g _ => g⟩
    exact ⟨_,table u N plain (fun _ _ => 0),.of_forall fun _ c => (a c).elim⟩
  choose E t g using e
  exact ⟨fun i p => E p i,SigmaLookup.tuple t,eventually_all.mpr g⟩

theorem encode (l : Tendsto N u atTop) (b : ∀ᶠ i in u,(M i).box≤ N i^5)
    (t : Small u N plain M) (v : ∀ᶠ i in u,Path (M i) (D i) (n i))
    (h : Guarded u N D n) :
    Small u N plain (fun i => recordRow (M i) (D i) (n i)) := by
  apply SigmaCoarse.name
  intro k p
  let d := 5*Fintype.card I+1
  have y : 0< k*d := Nat.mul_pos p (Nat.succ_pos _)
  obtain ⟨C,r,m⟩ := h.checks (k*d)
  choose s a f using fun z : Model I × ℕ × Code I (k*d) => finite z.1 z.2.2 z.2.1 y
  choose g e using fun z => enumerate (s z)
  refine ⟨_,(t.pair ((score l b v).pair r)).map g,?_⟩
  filter_upwards [v,size l b,m] with i u₁ t₁ q
  let z := (M i,(M i).score (D i) (n i),C i)
  obtain ⟨j,j₁,w⟩ := e z _ (f z _ ⟨D i,n i,u₁,q,rfl,rfl⟩)
  refine ⟨j,?_,w⟩
  apply (Nat.pow_le_pow_iff_left (show d≠0 from (Nat.succ_pos _).ne')).mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_left j₁ _).trans ((a z).trans t₁)

#print axioms Guarded.checks
#print axioms encode
end
end SigmaCrane
