import Mathlib

/-! A quantitative parsing lemma for words of low factor complexity and a finite table of affine centers. -/

/-! Factors at all positions from zero through M, with their right extensions. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

abbrev Word := ℕ → ℕ

def cut (k : ℕ) (w : Word) : Word := fun t => if t < k then w t else 0

def key (c : ℕ → ℕ) (k i : ℕ) := cut k (fun t => c (i+t))

def nodes (c : ℕ → ℕ) (M k : ℕ) := (range (M+1)).image (key c k)

def fiber (c : ℕ → ℕ) (M k : ℕ) (w : Word) :=
  (nodes c M (k+1)).filter fun z => cut k z=w

def special (c : ℕ → ℕ) (M k : ℕ) :=
  (nodes c M k).filter fun w => 2 ≤ (fiber c M k w).card

lemma equal : key c k i=key c k j ↔ ∀ t < k,c (i+t)=c (j+t) := by
  constructor
  · intro h t ht
    simpa [key,cut,ht] using congrFun h t
  intro h
  funext t
  by_cases e : t < k
  · simp [key,cut,e,h _ e]
  simp [key,cut,e]

lemma shorter (h : s ≤ k) : cut s (key c k i)=key c s i := by
  funext t
  by_cases e : t < s
  · simp [key,cut,e,e.trans_le h]
  simp [key,cut,e]

lemma node (h : i ≤ M) (c : ℕ → ℕ) (k : ℕ) : key c k i ∈ nodes c M k :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma came {w : Word} (h : w ∈ nodes c M k) : ∃ i ≤ M,key c k i=w := by
  obtain ⟨i,h,e⟩ := mem_image.mp h
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp h),e⟩

lemma extension (h : i ≤ M) (c : ℕ → ℕ) (k : ℕ) :
    key c (k+1) i ∈ fiber c M k (key c k i) :=
  mem_filter.mpr ⟨node h _ _,shorter (Nat.le_succ _)⟩

#print axioms equal
#print axioms shorter
#print axioms node
#print axioms came
#print axioms extension
end
end SigmaWagtail

/-! A linear bound at one length provides a shorter length with few right-special factors. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

lemma jump (c : ℕ → ℕ) (M k : ℕ) :
    (nodes c M k).card+(special c M k).card ≤ (nodes c M (k+1)).card := by
  have m : Set.MapsTo (cut k) (nodes c M (k+1) : Set Word) (nodes c M k) := by
    intro w h
    obtain ⟨i,b,rfl⟩ := came h
    rw [shorter (Nat.le_succ _)]
    exact node b _ _
  rw [card_eq_sum_card_fiberwise m,special,card_filter,card_eq_sum_ones,←sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  obtain ⟨i,b,rfl⟩ := came hw
  have e := card_pos.mpr (show (fiber c M k (key c k i)).Nonempty from ⟨_,extension b _ _⟩)
  change 1 + (if 2 ≤ (fiber c M k (key c k i)).card then 1 else 0) ≤
    (fiber c M k (key c k i)).card
  split <;> omega

lemma mono (c : ℕ → ℕ) (M : ℕ) : Monotone (fun k => (nodes c M k).card) :=
  monotone_nat_of_le_succ fun k => (Nat.le_add_right ..).trans (jump c M k)

theorem choose_width (p : 0 < n) (h : (nodes c M (3*n)).card ≤ K*n) :
    ∃ k,2*n ≤ k ∧ k < 3*n ∧ (special c M k).card ≤ K ∧
      (nodes c M k).card ≤ K*n := by
  by_contra! a
  have b (i : ℕ) (e : i ≤ n) : (K+1)*i ≤ (nodes c M (2*n+i)).card := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ]
      have u := (mono c M (show 2*n+i ≤ 3*n by omega)).trans h
      have t : K < (special c M (2*n+i)).card :=
        lt_of_not_ge fun l => (a _ (by omega) (by omega) l).not_ge u
      exact (Nat.add_le_add (ih (by omega)) t).trans (jump c M (2*n+i))
  have t := b n le_rfl
  rw [show 2*n+n=3*n by omega,Nat.add_mul,one_mul] at t
  omega

#print axioms jump
#print axioms mono
#print axioms choose_width
end
end SigmaWagtail

/-! Mark the two endpoint words and those with at least two possible continuations. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

def marks (c : ℕ → ℕ) (M k : ℕ) :=
  insert (key c k 0) (insert (key c k M) (special c M k))

def Mark (c : ℕ → ℕ) (M k i : ℕ) := key c k i ∈ marks c M k

lemma start (c : ℕ → ℕ) (M k : ℕ) : Mark c M k 0 := mem_insert_self ..

lemma terminal (c : ℕ → ℕ) (M k : ℕ) : Mark c M k M :=
  mem_insert_of_mem (mem_insert_self ..)

lemma count (c : ℕ → ℕ) (M k : ℕ) : (marks c M k).card ≤ (special c M k).card+2 :=
  (card_insert_le ..).trans (Nat.succ_le_succ (card_insert_le ..))

lemma shift (h : key c (k+1) i=key c (k+1) j) : key c k (i+1)=key c k (j+1) := by
  apply equal.mpr
  intro t ht
  simpa only [add_assoc] using equal.mp h (1+t) (by omega)

lemma branch (h : key c k i=key c k j) (g : c (i+k)=c (j+k)) :
    key c k (i+1)=key c k (j+1) := by
  apply shift
  apply equal.mpr
  intro t ht
  obtain l|r := lt_or_eq_of_le (Nat.le_of_lt_succ ht)
  · exact equal.mp h t l
  exact r.symm ▸ g

lemma forced (hi : i ≤ M) (hj : j ≤ M) (h : key c k i=key c k j)
    (u : ¬ Mark c M k i) : key c k (i+1)=key c k (j+1) := by
  have a : (fiber c M k (key c k i)).card ≤ 1 := by
    by_contra! e
    apply u
    exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨node hi _ _,e⟩))
  apply shift
  exact card_le_one_iff.mp a (extension hi c k) (by rw [h];exact extension hj c k)

#print axioms start
#print axioms terminal
#print axioms count
#print axioms shift
#print axioms branch
#print axioms forced
end
end SigmaWagtail

/-! An unmarked factor uniquely determines the path to the next marker, including its length. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

structure Leg (c : ℕ → ℕ) (M k i j : ℕ) : Prop where
  le : i ≤ j
  last : j ≤ M
  stop : Mark c M k j
  free : ∀ t,i ≤ t → t < j → ¬ Mark c M k t

lemma Leg.progress (h : Leg c M k i j) (p : Leg c M k a b)
    (u : key c k i=key c k a) (v : i+t ≤ j) (w : a+t ≤ b) :
    key c k (i+t)=key c k (a+t) := by
  induction t with
  | zero => exact u
  | succ t ih =>
    rw [←add_assoc,←add_assoc]
    exact forced ((Nat.le_of_lt v).trans h.last) ((Nat.le_of_lt w).trans p.last)
      (ih (by omega) (by omega)) (h.free _ (Nat.le_add_right ..) v)

lemma Leg.dist (h : Leg c M k i j) (p : Leg c M k a b)
    (u : key c k i=key c k a) : j-i=b-a := by
  have x := h.le
  have y := p.le
  rcases lt_trichotomy (j-i) (b-a) with e|e|e
  · have g := h.progress (t:=j-i) p u (by omega) (by omega)
    rw [Nat.add_sub_of_le x] at g
    exact (p.free _ (Nat.le_add_right ..) (by omega : a+(j-i) < b)
      (show key c k (a+(j-i)) ∈ marks c M k from g ▸ h.stop)).elim
  · exact e
  have g := h.progress (t:=b-a) p u (by omega) (by omega)
  rw [Nat.add_sub_of_le y] at g
  exact (h.free _ (Nat.le_add_right ..) (by omega : i+(b-a) < j)
    (show key c k (i+(b-a)) ∈ marks c M k from g.symm ▸ p.stop)).elim

lemma Leg.tail (h : Leg c M k i j) (p : i ≤ a) (q : a ≤ j) :
    Leg c M k a j :=
  ⟨q,h.last,h.stop,fun t e => h.free t (p.trans e)⟩

lemma Leg.bound (h : Leg c M k i j) : j-i+1 ≤ (nodes c M k).card := by
  rw [←card_range (j-i+1)]
  refine card_le_card_of_injOn (fun t => key c k (i+t)) ?_ ?_
  · intro t e
    have a := mem_range.mp e
    have b := h.le
    exact node (le_trans (by omega : i+t ≤ j) h.last) _ _
  intro s hs t ht e
  have a := mem_range.mp hs
  have b := mem_range.mp ht
  have y := h.le
  have u := (h.tail (a:=i+s) (by omega) (by omega)).dist
    (h.tail (a:=i+t) (by omega) (by omega)) e
  omega

#print axioms Leg.progress
#print axioms Leg.dist
#print axioms Leg.tail
#print axioms Leg.bound
end
end SigmaWagtail

/-! Read an edge from its initial key and one more symbol. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

structure Gap (c : ℕ → ℕ) (M k i j : ℕ) : Prop where
  head : Mark c M k i
  path : Leg c M k (i+1) j

lemma Gap.size (h : Gap c M k i j) :
    i < j ∧ j ≤ M ∧ j-i ≤ (nodes c M k).card := by
  have u := h.path.le
  exact ⟨u,h.path.last,by have := h.path.bound;omega⟩

lemma Gap.same (h : Gap c M k i j) (p : Gap c M k a b)
    (v : 0 < k) (e : key c k i=key c k a) (w : c (i+k)=c (a+k)) :
    j-i=b-a ∧ ∀ t < j-i,c (i+t)=c (a+t) := by
  have g := branch e w
  have m := h.path.dist p.path g
  have y := h.size.1
  have z := p.size.1
  refine ⟨by omega,?_⟩
  rintro (_|t) ht
  · exact equal.mp e 0 v
  have d := h.path.progress (t:=t) p.path g (by omega) (by omega)
  simpa only [add_zero,show i+1+t=i+t.succ by omega,show a+1+t=a+t.succ by omega]
    using equal.mp d 0 v

lemma next_gap (m : Mark c M k i) (u : i < M) : ∃ j,Gap c M k i j := by
  let s := (range (M+1)).filter fun j => i < j ∧ Mark c M k j
  have e : s.Nonempty := ⟨M,mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_self _),u,terminal ..⟩⟩
  have b := mem_filter.mp (s.min'_mem e)
  refine ⟨s.min' e,m,b.2.1,Nat.le_of_lt_succ (mem_range.mp b.1),b.2.2,?_⟩
  intro t h g w
  have a := Nat.le_of_lt_succ (mem_range.mp b.1)
  exact g.not_ge (s.min'_le t (mem_filter.mpr ⟨mem_range.mpr (by omega),h,w⟩))

#print axioms Gap.size
#print axioms Gap.same
#print axioms next_gap
end
end SigmaWagtail

/-! Jump to the last local return of the current marker before following the next edge. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}

structure Step (c : ℕ → ℕ) (M k n i y j : ℕ) : Prop where
  entry : Mark c M k i
  left : i ≤ y
  right : y ≤ i+n
  same : key c k i=key c k y
  skip : ∀ t,y < t → t ≤ i+n → t ≤ M → key c k t ≠ key c k i
  edge : (y=M ∧ j=M) ∨ Gap c M k y j

structure Walk (c f g : ℕ → ℕ) (M k n : ℕ) : Prop where
  start : f 0=0
  step : ∀ i,Step c M k n (f i) (g i) (f (i+1))

lemma move (n : ℕ) (z : i ≤ M) (h : Mark c M k i) :
    ∃ y j,Step c M k n i y j ∧ j ≤ M ∧ Mark c M k j := by
  let s := (range (M+1)).filter fun t => i ≤ t ∧ t ≤ i+n ∧ key c k t=key c k i
  have e : s.Nonempty := ⟨i,mem_filter.mpr
    ⟨mem_range.mpr (by omega),le_rfl,Nat.le_add_right ..,rfl⟩⟩
  let y := s.max' e
  have u : y ∈ s := s.max'_mem e
  obtain ⟨p,a,b,d⟩ := mem_filter.mp u
  have m := Nat.le_of_lt_succ (mem_range.mp p)
  have w : Mark c M k y := by unfold Mark;rw [d];exact h
  have q (t) (r : y < t) (l : t ≤ i+n) (g : t ≤ M) (v : key c k t=key c k i) :
      False := r.not_ge (s.le_max' t (mem_filter.mpr ⟨mem_range.mpr (by omega),a.trans r.le,l,v⟩))
  obtain l|l := lt_or_eq_of_le m
  · obtain ⟨j,jg⟩ := next_gap w l
    exact ⟨y,j,⟨h,a,b,d.symm,q,Or.inr jg⟩,jg.path.last,jg.path.stop⟩
  exact ⟨y,M,⟨h,a,b,d.symm,q,Or.inl ⟨l,rfl⟩⟩,le_rfl,terminal ..⟩

theorem walk (c : ℕ → ℕ) (M k n : ℕ) : ∃ f g,Walk c f g M k n := by
  let T := {i // i ≤ M ∧ Mark c M k i}
  have t : ∀ i : T,∃ y,∃ j : T,Step c M k n i.val y j.val := by
    intro i
    obtain ⟨y,j,a,b,d⟩ := move n i.property.1 i.property.2
    exact ⟨y,⟨j,b,d⟩,a⟩
  choose Y J u using t
  let p := fun i : ℕ => J^[i] (⟨0,Nat.zero_le _,SigmaWagtail.start ..⟩ : T)
  refine ⟨fun i => (p i).val,fun i => Y (p i),rfl,?_⟩
  intro i
  rw [show p (i+1)=J (p i) from Function.iterate_succ_apply' ..]
  exact u _

#print axioms move
#print axioms walk
end
end SigmaWagtail

/-! Within as many jumps as there are marked words the path advances by at least n positions or finishes. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}

variable (h : Walk c f g M k n)
include h

lemma Walk.bounds (i : ℕ) : f i ≤ g i ∧ g i ≤ f (i+1) ∧ f (i+1) ≤ M ∧
    f (i+1) ≤ g i+(nodes c M k).card := by
  refine ⟨(h.step i).left,?_⟩
  rcases (h.step i).edge with ⟨a,b⟩|e
  · omega
  obtain ⟨a,b,t⟩ := e.size
  omega

lemma Walk.ordered : Monotone f := monotone_nat_of_le_succ fun i =>
  (h.bounds i).1.trans (h.bounds i).2.1

lemma Walk.new_key (e : a < b) (p : f b < M) (u : f b ≤ f a+n) :
    key c k (f b) ≠ key c k (f a) := by
  have y := h.ordered (show a+1 ≤ b from e)
  have w : g a < f b := by
    rcases (h.step a).edge with ⟨_,r⟩|t
    · omega
    exact t.size.1.trans_le y
  exact (h.step a).skip _ w u p.le

lemma Walk.progress (d : (marks c M k).card ≤ L) (i : ℕ) :
    min M (f i+n) ≤ f (i+L) := by
  by_contra! e
  obtain ⟨p,q⟩ := lt_min_iff.mp e
  have g₀ (a b : ℕ) (w : a < b) (hb : b ∈ range (L+1)) :
      key c k (f (i+b)) ≠ key c k (f (i+a)) := by
    have v := h.ordered (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hb)) i)
    exact h.new_key (Nat.add_lt_add_left w _) (v.trans_lt p)
      ((v.trans q.le).trans (Nat.add_le_add_right (h.ordered (Nat.le_add_right ..)) _))
  have y : (range (L+1)).card ≤ (marks c M k).card := by
    refine card_le_card_of_injOn (fun a => key c k (f (i+a)))
      (fun a _ => (h.step (i+a)).entry) ?_
    intro a ha b hb y
    rcases lt_trichotomy a b with v|v|v
    · exact (g₀ a b v hb y.symm).elim
    · exact v
    exact (g₀ b a v ha y).elim
  rw [card_range] at y
  omega

#print axioms Walk.bounds
#print axioms Walk.ordered
#print axioms Walk.new_key
#print axioms Walk.progress
end
end SigmaWagtail

/-! Interleave the returns and edges to record all successive cuts. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}

def atCut (f g : ℕ → ℕ) (i : ℕ) := if i%2=0 then f (i/2) else g (i/2)

@[simp] lemma left (f g : ℕ → ℕ) (i : ℕ) : atCut f g (2*i)=f i := by
  unfold atCut
  simp [show 2*i%2=0 by omega,show 2*i/2=i by omega]

@[simp] lemma middle (f g : ℕ → ℕ) (i : ℕ) : atCut f g (2*i+1)=g i := by
  unfold atCut
  split
  · omega
  rw [show (2*i+1)/2=i by omega]

lemma right (f g : ℕ → ℕ) (i : ℕ) : atCut f g (2*i+1+1)=f (i+1) := by
  rw [show 2*i+1+1=2*(i+1) by omega,left]

variable (h : Walk c f g M k n)
include h

lemma Walk.first : atCut f g 0=0 := (left f g 0).trans h.start

lemma Walk.sub (i : ℕ) : atCut f g i ≤ atCut f g (i+1) ∧ atCut f g (i+1) ≤ M ∧
    atCut f g (i+1) ≤ atCut f g i+n+(nodes c M k).card := by
  obtain ⟨t,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [left,middle]
    obtain ⟨a,b,d,_⟩ := h.bounds t
    have e := (h.step t).right
    omega
  rw [middle,right]
  obtain ⟨_,b,d,a⟩ := h.bounds t
  omega

lemma Walk.inc : Monotone (atCut f g) := monotone_nat_of_le_succ fun i => (h.sub i).1

lemma Walk.last (i : ℕ) : atCut f g i ≤ M :=
  (h.sub i).1.trans (h.sub i).2.1

lemma Walk.upper (b : (nodes c M k).card ≤ K*n) (i : ℕ) :
    atCut f g i ≤ ((K+1)*i)*n := by
  induction i with
  | zero => simp only [h.first,mul_zero,zero_mul,le_refl]
  | succ i ih =>
    have a := (h.sub i).2.2
    rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul K 1 n,one_mul]
    omega

lemma Walk.advance (d : (marks c M k).card ≤ L) (t : ℕ) :
    min M (t*n) ≤ atCut f g (t*(2*L)) := by
  rw [show t*(2*L)=2*(t*L) by ring,left]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    have := h.progress d (t*L)
    omega

#print axioms left
#print axioms middle
#print axioms right
#print axioms Walk.first
#print axioms Walk.sub
#print axioms Walk.inc
#print axioms Walk.last
#print axioms Walk.upper
#print axioms Walk.advance
end
end SigmaWagtail

/-! Every nonempty part is either a short return at a marker or an edge specified by one extra letter. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}

abbrev Tag (L B : ℕ) := Option (Fin L × Option (Fin (B+1)))

lemma labels (W : Finset Word) (p : 0 < L) (h : W.card ≤ L) :
    ∃ μ : Word → Fin L,Set.InjOn μ W := by
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card W ≤ Fintype.card (Fin L) from by simpa using h)
  let μ := fun w => if a : w ∈ W then v ⟨w,a⟩ else (⟨0,p⟩ : Fin L)
  refine ⟨μ,?_⟩
  intro x hx y hy e
  change x ∈ W at hx
  change y ∈ W at hy
  rw [show μ x=v ⟨x,hx⟩ from by simp [μ,hx],
    show μ y=v ⟨y,hy⟩ from by simp [μ,hy]] at e
  exact congrArg Subtype.val (v.injective e)

def Read (c : ℕ → ℕ) (M k n : ℕ) (μ : Word → Fin L) (i j : ℕ) : Tag L B → Prop
  | none => i=j
  | some (w,none) => Mark c M k i ∧ μ (key c k i)=w ∧ i < j ∧ j ≤ i+n ∧ key c k i=key c k j
  | some (w,some z) => Gap c M k i j ∧ μ (key c k i)=w ∧ c (i+k)=z.val

theorem Walk.encode (h : Walk c f g M k n) (b : ∀ i,c i ≤ B)
    (μ : Word → Fin L) :
    ∃ u : ℕ → Tag L B,∀ i,Read c M k n μ (atCut f g i) (atCut f g (i+1)) (u i) := by
  apply Classical.axiomOfChoice
  intro i
  obtain ⟨a,rfl|rfl⟩ := Nat.even_or_odd' i
  · rw [left,middle]
    obtain t|t := lt_or_eq_of_le (h.step a).left
    · exact ⟨some (_,none),(h.step a).entry,rfl,t,(h.step a).right,(h.step a).same⟩
    exact ⟨none,t⟩
  rw [middle,right]
  rcases (h.step a).edge with ⟨t,w⟩|e
  · exact ⟨none,t.trans w.symm⟩
  exact ⟨some (_,some ⟨_,Nat.lt_succ_of_le (b _)⟩),e,rfl,rfl⟩

#print axioms labels
#print axioms Walk.encode
end
end SigmaWagtail

/-! A quantity depending only on the word and unchanged on overlapping returns takes finitely many values at the cuts. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}
variable {α : Type} [Zero α] {F : ℕ → ℕ → α} {μ : Word → Fin L}

structure Rule (c : ℕ → ℕ) (F : ℕ → ℕ → α) : Prop where
  idle : ∀ i,F i 0=0
  word : ∀ i j r,(∀ t < r,c (i+t)=c (j+t)) → F i r=F j r
  loop : ∀ i j r s k,0 < r → 0 < s → r+s ≤ k →
    key c k i=key c k j → key c k i=key c k (i+r) →
    key c k j=key c k (j+s) → F i r=F j s

lemma Rule.unique (h : Rule c F) (v : 2*n ≤ k) (p : 0 < k)
    (u : Set.InjOn μ (marks c M k)) {z : Tag L B}
    (e : Read c M k n μ i j z) (t : Read c M k n μ a b z) :
    F i (j-i)=F a (b-a) := by
  rcases z with _|⟨w,_|x⟩
  · change i=j at e
    change a=b at t
    rw [e,t,Nat.sub_self,Nat.sub_self,h.idle,h.idle]
  · obtain ⟨m,l,r,s,f⟩ := e
    obtain ⟨d,g,q,y,z⟩ := t
    apply h.loop i a _ _ k (by omega) (by omega) (by omega) (u m d (l.trans g.symm))
    · rwa [Nat.add_sub_of_le r.le]
    rwa [Nat.add_sub_of_le q.le]
  obtain ⟨m,l,r⟩ := e
  obtain ⟨d,g,q⟩ := t
  obtain ⟨a₀,f⟩ := m.same d p (u m.head d.head (l.trans g.symm)) (r.trans q.symm)
  exact (h.word i a _ f).trans (congrArg (F a) a₀)

lemma Rule.table (h : Rule c F) (v : 2*n ≤ k) (p : 0 < k)
    (w : Walk c f g M k n) (d : (marks c M k).card ≤ L) (l : 0 < L)
    (b : ∀ i,c i ≤ B) :
    ∃ (u : ℕ → Tag L B) (C : Tag L B → α),
      (∀ i,C (u i)=F (atCut f g i) (atCut f g (i+1)-atCut f g i)) ∧
      (∀ z,C z=0 ∨ ∃ i,C z=C (u i)) := by
  obtain ⟨μ,a⟩ := labels _ l d
  obtain ⟨u,e⟩ := w.encode b μ
  let f₀ i := F (atCut f g i) (atCut f g (i+1)-atCut f g i)
  have q (z : Tag L B) : ∃ y : α,(∀ i,u i=z → y=f₀ i) ∧ (y=0 ∨ ∃ i,u i=z) := by
    by_cases m : ∃ i,u i=z
    · obtain ⟨j,rfl⟩ := m
      refine ⟨f₀ j,?_,Or.inr ⟨j,rfl⟩⟩
      intro i hi
      exact h.unique v p a (e j) (hi ▸ e i)
    exact ⟨0,fun i t => (m ⟨i,t⟩).elim,Or.inl rfl⟩
  choose C g₀ r using q
  refine ⟨u,C,fun i => g₀ _ i rfl,fun z => (r z).imp_right ?_⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,rfl⟩

#print axioms Rule.unique
#print axioms Rule.table
end
end SigmaWagtail

/-! A single linear factor-count bound gives an ordered table of bounded size with quantitative progress. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}
variable {f g : ℕ → ℕ}
variable {α : Type} [Zero α] {F : ℕ → ℕ → α} {μ : Word → Fin L}

structure Schedule (F : ℕ → ℕ → α) (f : ℕ → ℕ) (M n K B : ℕ)
    (u : ℕ → Tag (K+2) B) (C : Tag (K+2) B → α) : Prop where
  first : f 0=0
  inc : Monotone f
  last : ∀ i,f i ≤ M
  upper : ∀ i,f i ≤ ((K+1)*i)*n
  advance : ∀ t,min M (t*n) ≤ f (t*(2*(K+2)))
  score : ∀ i,C (u i)=F (f i) (f (i+1)-f i)
  data : ∀ z,C z=0 ∨ ∃ i r,0 < r ∧ r ≤ (K+1)*n ∧ C z=F i r

theorem parse (h : Rule c F) (p : 0 < n) (b : ∀ i,c i ≤ B)
    (a : (nodes c M (3*n)).card ≤ K*n) :
    ∃ f u C,Schedule F f M n K B u C := by
  obtain ⟨k,v,_,s,m⟩ := choose_width p a
  obtain ⟨f,g,w⟩ := walk c M k n
  have d := (count c M k).trans (Nat.add_le_add_right s 2)
  obtain ⟨u,C,t,y⟩ := h.table v (by omega) w d (by omega) b
  refine ⟨atCut f g,u,C,w.first,w.inc,w.last,w.upper m,w.advance d,t,?_⟩
  intro z
  rcases y z with e|⟨i,e⟩
  · exact Or.inl e
  rw [e,t]
  have q := (w.sub i).2.2
  by_cases r : atCut f g (i+1)-atCut f g i=0
  · rw [r,h.idle];exact Or.inl rfl
  exact Or.inr ⟨_,_,Nat.pos_of_ne_zero r,by rw [Nat.add_mul,one_mul];omega,rfl⟩

lemma Schedule.lower {u : ℕ → Tag (K+2) B} {C : Tag (K+2) B → α}
    (h : Schedule F f M n K B u C) (a : t*(2*(K+2)) ≤ i) (e : t*n ≤ M) :
    t*n ≤ f i := by
  have y := (h.advance t).trans (h.inc a)
  rwa [min_eq_right e] at y

#print axioms parse
#print axioms Schedule.lower
end
end SigmaWagtail

/-! When two short returns start at the same key, the affine maps commute and their centers agree. -/

namespace SigmaWagtail
noncomputable section
open Finset
open scoped Classical
variable {c : ℕ → ℕ} {M n k i j a b d e r s t B K L : ℕ}

variable {D A Y : ℕ → ℕ → ℕ}

def center (D A Y : ℕ → ℕ → ℕ) (i r : ℕ) :=
  (Y i r:ℚ)/((A i r:ℚ)-(D i r:ℚ))

theorem centers
    (z : ∀ i,Y i 0=0)
    (w : ∀ i j r,(∀ t < r,c (i+t)=c (j+t)) →
      D i r=D j r ∧ A i r=A j r ∧ Y i r=Y j r)
    (m : ∀ i r s,Y i (r+s)=A (i+r) s*Y i r+D i r*Y (i+r) s)
    (a : ∀ i r,0 < r → D i r < A i r) :
    Rule c (center D A Y) := by
  refine ⟨fun i => by simp [center,z],?_,?_⟩
  · intro i j r e
    obtain ⟨p,q,y⟩ := w _ _ _ e
    rw [center,center,p,q,y]
  intro i j r s k p q e h g u
  have eq (i j t : ℕ) (l : t ≤ k) (f : key c k i=key c k j) :=
    w i j t fun b hb => equal.mp f b (hb.trans_le l)
  have d := (eq i j _ e h).2.2
  obtain ⟨_,b,v⟩ := eq (i+r) j s (by omega) (g.symm.trans h)
  obtain ⟨_,b',v'⟩ := eq (j+s) i r (by omega) (u.symm.trans h.symm)
  rw [m i r s,add_comm r s,m j s r,b,b',v,v'] at d
  have t : (A j s:ℚ)*Y i r+(D i r:ℚ)*Y j s=(A i r:ℚ)*Y j s+(D j s:ℚ)*Y i r :=
    by exact_mod_cast d
  rw [center,center,div_eq_div_iff
    (sub_ne_zero.mpr (by exact_mod_cast (a i r p).ne'))
    (sub_ne_zero.mpr (by exact_mod_cast (a j s q).ne'))]
  linear_combination t

#print axioms centers
end
end SigmaWagtail
