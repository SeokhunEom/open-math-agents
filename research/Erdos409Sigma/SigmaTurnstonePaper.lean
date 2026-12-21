import Mathlib

/-! A bounded partition of a finite directed walk by multiplicative divisibility. -/

/-! A uniform bound on one nonzero subsolution of a fixed system from Dickson's lemma. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}

theorem small {P : Type} [PartialOrder P] [WellQuasiOrderedLE P]
    (T : P → Prop) (f : P → ℕ) :
    ∃ K : ℕ,∀ x, T x → ∃ y ≤ x,T y ∧ f y ≤ K := by
  have a : IsAntichain (· ≤ ·) {x | Minimal T x} := by
    intro x hx y hy n h
    exact n (hy.eq_of_le hx.1 h)
  obtain ⟨K,k⟩ := ((WellQuasiOrderedLE.finite_of_isAntichain a).image f).bddAbove
  refine ⟨K,fun x t => ?_⟩
  let S := {y | y ≤ x ∧ T y}
  have e : S.Nonempty := ⟨x,le_rfl,t⟩
  let y := wellFounded_lt.min S e
  have h : y ≤ x ∧ T y := wellFounded_lt.min_mem S e
  have m : Minimal T y := by
    refine ⟨h.2,fun z tz l => ?_⟩
    by_contra n
    exact (wellFounded_lt.not_lt_min S (show z ∈ S from ⟨l.trans h.1,tz⟩)) (lt_of_le_not_ge l n)
  exact ⟨y,h.1,h.2,k (Set.mem_image_of_mem f m)⟩

#print axioms small
end
end SigmaTurnstone

/-! Bookkeeping for removing a bounded part of an exact equality with slack variables. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}

def mass (v : E → ℕ) := ∑ e, v e

def load (q : E → ℕ) (v : E → ℕ) := ∑ e, v e*q e

def Balanced (Q R : I → E → ℕ) (v : E → ℕ) := ∀ i, load (Q i) v ≤ load (R i) v

def Exact (Q R : I → E → ℕ) (v : E → ℕ) (b s : I → ℕ) :=
  ∀ i, load (Q i) v + s i = load (R i) v + b i

lemma mass_add (u v : E → ℕ) : mass (u+v)=mass u+mass v := by
  simp only [mass,Pi.add_apply,sum_add_distrib]

lemma load_add (q u v : E → ℕ) : load q (u+v)=load q u+load q v := by
  simp only [load,Pi.add_apply,add_mul,sum_add_distrib]

lemma mass_le (h : v ≤ w) : mass v ≤ mass w := sum_le_sum fun e _ => h e

lemma amount (v : E → ℕ) (e : E) : v e ≤ mass v :=
  single_le_sum (f:=v) (fun _ _ => Nat.zero_le _) (mem_univ e)

omit [Fintype I] in
lemma Exact.rest {d t : I → ℕ} (h : Exact Q R v b s)
    (a : Exact Q R u d t) (e : u ≤ v) (k : d ≤ b) (l : t ≤ s) :
    Exact Q R (v-u) (b-d) (s-t) := by
  intro i
  have y := h i
  rw [← tsub_add_cancel_of_le e,load_add,load_add] at y
  have y₁ := a i
  have y₂ : d i ≤ b i := k i
  have y₃ : t i ≤ s i := l i
  rw [Pi.sub_apply,Pi.sub_apply]
  omega

theorem step (Q R : I → E → ℕ) :
    ∃ K,∀ v b s,0 < mass v → Exact Q R v b s →
      ∃ u ≤ v,∃ d ≤ b,∃ t ≤ s, 0 < mass u ∧ mass u ≤ K ∧ Exact Q R u d t := by
  let T : ((E → ℕ) × (I → ℕ) × (I → ℕ)) → Prop :=
    fun x => 0 < mass x.1 ∧ Exact Q R x.1 x.2.1 x.2.2
  obtain ⟨K,h⟩ := small T (fun x => mass x.1)
  refine ⟨K,fun v b s p a => ?_⟩
  obtain ⟨⟨u,d,t⟩,e,⟨l,r⟩,k⟩ := h (v,b,s) ⟨p,a⟩
  exact ⟨u,e.1,d,e.2.1,t,e.2.2,l,k,r⟩

#print axioms mass
#print axioms load
#print axioms Balanced
#print axioms Exact
#print axioms mass_add
#print axioms load_add
#print axioms mass_le
#print axioms amount
#print axioms Exact.rest
#print axioms step
end
end SigmaTurnstone

/-! Partition an almost balanced vector into bounded balanced vectors and a remainder controlled by the total error. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}

theorem split_exact (Q R : I → E → ℕ) :
    ∃ K,∀ v b s,Exact Q R v b s →
      ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=v ∧ mass z ≤ K*mass b ∧
        ∀ u ∈ l,0 < mass u ∧ mass u ≤ K ∧ Balanced Q R u := by
  obtain ⟨K,a⟩ := step Q R
  refine ⟨K,fun v b s h => ?_⟩
  generalize e : mass v = n
  induction n using Nat.strong_induction_on generalizing v b s with
  | h n ih =>
    rcases n.eq_zero_or_pos with r|r
    · exact ⟨[],v,by simp,by omega,by simp⟩
    obtain ⟨u,c,d,y,t,g,w,k,f⟩ := a _ _ _ (e.symm ▸ r) h
    have m : mass (v-u)+mass u=n := by
      rw [← mass_add,tsub_add_cancel_of_le c,e]
    obtain ⟨l,z,hz,o,p⟩ := ih (mass (v-u)) (by omega) _ _ _ (h.rest f c y g) rfl
    have q : mass (b-d)+mass d=mass b := by
      rw [← mass_add,tsub_add_cancel_of_le y]
    have j := congrArg (fun t => t+u) hz
    rw [tsub_add_cancel_of_le c] at j
    by_cases t₀ : mass d=0
    · refine ⟨u::l,z,?_,by rw [← q,t₀,add_zero];exact o,?_⟩
      · rw [List.sum_cons,add_assoc,add_comm u]
        exact j
      intro x hx
      rcases List.mem_cons.mp hx with rfl|r
      · refine ⟨w,k,fun i => ?_⟩
        have e₁ := f i
        have e₂ := amount d i
        omega
      exact p x r
    refine ⟨l,z+u,by rw [← add_assoc];exact j,?_,p⟩
    rw [mass_add,← q,Nat.mul_add]
    exact Nat.add_le_add o (k.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero t₀)))

#print axioms split_exact
end
end SigmaTurnstone

/-! An integer packing theorem for finitely many linear inequalities with nonnegative variables. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}

theorem packing (Q R : I → E → ℕ) :
    ∃ K,∀ v b,(∀ i,load (Q i) v ≤ load (R i) v+b i) →
      ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=v ∧ mass z ≤ K*mass b ∧
        ∀ u ∈ l,0 < mass u ∧ mass u ≤ K ∧ Balanced Q R u := by
  obtain ⟨K,h⟩ := split_exact Q R
  refine ⟨K,fun v b a => h v b (fun i => load (R i) v+b i-load (Q i) v) ?_⟩
  exact fun i => Nat.add_sub_of_le (a i)

theorem uniform (Q R : I → E → ℕ) :
    ∃ K,∀ v (B : ℕ),(∀ i,load (Q i) v ≤ load (R i) v+B) →
      ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=v ∧ mass z ≤ K*B ∧
        ∀ u ∈ l,0 < mass u ∧ mass u ≤ K ∧ Balanced Q R u := by
  obtain ⟨K,h⟩ := packing Q R
  refine ⟨K+K*Fintype.card I,fun v B a => ?_⟩
  obtain ⟨l,z,b,e,g⟩ := h v (fun _ => B) a
  refine ⟨l,z,b,e.trans ?_,fun u t => ⟨(g u t).1,(g u t).2.1.trans
    (Nat.le_add_right ..),(g u t).2.2⟩⟩
  simp only [mass,sum_const,card_univ,smul_eq_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)

#print axioms packing
#print axioms uniform
end
end SigmaTurnstone

/-! Prime exponents for a product are linear in the vector of multiplicities. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}
variable {D A : E → ℕ} {m n r p B : ℕ}

def product (D v : E → ℕ) := ∏ e, D e ^ v e

def cost (D : E → ℕ) (p : ℕ) (e : E) := (D e).factorization p

lemma product_pos (d : ∀ e,0 < D e) (v : E → ℕ) : 0 < product D v :=
  prod_pos fun e _ => pow_pos (d e) _

lemma compute (d : ∀ e,0 < D e) (v : E → ℕ) (p : ℕ) :
    (product D v).factorization p = load (cost D p) v := by
  unfold product
  rw [Nat.factorization_prod (fun e _ => pow_ne_zero (v e) (d e).ne')]
  simp only [Finsupp.finsetSum_apply,Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,load,cost]

lemma valuation (n₀ : 0 < n) (h : n ≤ 2^m) (p : ℕ) : n.factorization p ≤ m := by
  by_cases y : p.Prime
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left y.two_le _).trans ((Nat.le_of_dvd n₀
      (show p^n.factorization p ∣ n from Nat.ordProj_dvd n p)).trans h)
  rw [Nat.factorization_eq_zero_of_not_prime n y]
  exact Nat.zero_le _

lemma allowance (d : ∀ e,0 < D e) (a : ∀ e,0 < A e) (n₀ : 0 < n) (h : n ≤ 2^m)
    (b : product D v ∣ product A v*n) (p : ℕ) :
    load (cost D p) v ≤ load (cost A p) v+m := by
  have y := (Nat.factorization_le_iff_dvd (product_pos d v).ne'
    (Nat.mul_pos (product_pos a v) n₀).ne').mpr b
  have e := Finsupp.le_def.mp y p
  rw [Nat.factorization_mul (product_pos a v).ne' n₀.ne',Finsupp.add_apply,
    compute d,compute a] at e
  exact e.trans (Nat.add_le_add_left (valuation n₀ h p) _)

lemma full (d : ∀ e,0 < D e) (a : ∀ e,0 < A e) (h : ∀ e,D e ≤ B)
    (g : ∀ p ≤ B,load (cost D p) v ≤ load (cost A p) v) :
    product D v ∣ product A v := by
  apply (Nat.factorization_le_iff_dvd (product_pos d v).ne' (product_pos a v).ne').mp
  apply Finsupp.le_def.mpr
  intro p
  rw [compute d,compute a]
  rcases le_or_gt p B with t|t
  · exact g p t
  have y (e) : cost D p e = 0 := Nat.factorization_eq_zero_of_lt ((h e).trans_lt t)
  simp [load,y]

#print axioms product
#print axioms cost
#print axioms product_pos
#print axioms compute
#print axioms valuation
#print axioms allowance
#print axioms full
end
end SigmaTurnstone

/-! A bounded partition of edge multiplicities with exact flow balance and multiplicative divisibility. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}
variable {D A : E → ℕ} {m n r p B : ℕ}
variable {X Y : E → I}

def atVertex (X : E → I) (i : I) (e : E) : ℕ := if X e=i then 1 else 0

def Flow (X Y : E → I) (v : E → ℕ) :=
  ∀ i,load (atVertex X i) v=load (atVertex Y i) v

def Part (X Y : E → I) (D A : E → ℕ) (K : ℕ) (v : E → ℕ) :=
  0 < mass v ∧ mass v ≤ K ∧ Flow X Y v ∧ product D v ∣ product A v

def system (X Y : E → I) (D : E → ℕ) (B : ℕ) : I ⊕ I ⊕ Fin (B+1) → E → ℕ
  | .inl i => atVertex X i
  | .inr (.inl i) => atVertex Y i
  | .inr (.inr p) => cost D p

theorem graph (X Y : E → I) (d : ∀ e,0 < D e) (a : ∀ e,0 < A e)
    (h : ∀ e,D e ≤ B) :
    ∃ K,∀ v (n m : ℕ),0 < n → n ≤ 2^m → product D v ∣ product A v*n →
      (∀ i,load (atVertex X i) v ≤ load (atVertex Y i) v+1) →
      (∀ i,load (atVertex Y i) v ≤ load (atVertex X i) v+1) →
      ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=v ∧ mass z ≤ K*(m+1) ∧
        ∀ u ∈ l,Part X Y D A K u := by
  obtain ⟨K,g⟩ := uniform (system X Y D B) (system Y X A B)
  refine ⟨K,fun v n m p t b f r => ?_⟩
  have q : ∀ i,load (system X Y D B i) v ≤ load (system Y X A B i) v+(m+1) := by
    rintro (i|i|i)
    · exact (f i).trans (Nat.add_le_add_left (by omega : 1 ≤ m+1) _)
    · exact (r i).trans (Nat.add_le_add_left (by omega : 1 ≤ m+1) _)
    exact (allowance d a p t b i).trans (Nat.add_le_add_left (Nat.le_succ _) _)
  obtain ⟨l,z,e,u,w⟩ := g v (m+1) q
  refine ⟨l,z,e,u,?_⟩
  intro x hx
  obtain ⟨j,o,s⟩ := w x hx
  exact ⟨j,o,fun i => le_antisymm (s (.inl i)) (s (.inr (.inl i))),
    full d a h (fun y hy => s (.inr (.inr ⟨y,by omega⟩)))⟩

#print axioms atVertex
#print axioms Flow
#print axioms Part
#print axioms system
#print axioms graph
end
end SigmaTurnstone

/-! Occurrence counts transport sums and products from an ordered path to its edge multiplicities. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}
variable {D A : E → ℕ} {m n r p B : ℕ}
variable {X Y : E → I}
variable {f : ℕ → E}

def visits (f : ℕ → E) (n : ℕ) (e : E) :=
  ∑ i ∈ range n, if f i=e then 1 else (0:ℕ)

lemma visit_mass (f : ℕ → E) (n : ℕ) : mass (visits f n)=n := by
  rw [mass]
  unfold visits
  rw [sum_comm]
  simp

lemma visit_load (q : E → ℕ) (f : ℕ → E) (n : ℕ) :
    load q (visits f n)=∑ i ∈ range n,q (f i) := by
  simp only [load,visits,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

lemma visit_product (D : E → ℕ) (f : ℕ → E) (n : ℕ) :
    product D (visits f n)=∏ i ∈ range n,D (f i) := by
  simp only [product,visits,← prod_pow_eq_pow_sum,pow_ite,pow_one,pow_zero]
  rw [prod_comm]
  simp

omit [Fintype E] in
lemma visit_witness {e : E} (h : 0 < visits f n e) : ∃ i < n, f i=e := by
  by_contra! k
  have a : visits f n e=0 := sum_eq_zero fun i b => by simp [k i (mem_range.mp b)]
  exact h.ne' a

#print axioms visit_mass
#print axioms visit_load
#print axioms visit_product
#print axioms visit_witness
end
end SigmaTurnstone

/-! An arbitrary labeling by a finite graph gives bounded balanced parts of a walk. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}
variable {D A : E → ℕ} {m n r p B : ℕ}
variable {X Y : E → I}
variable {f : ℕ → E}

omit [Fintype I] in
lemma walk_identity (h : ∀ i,Y (f i)=X (f (i+1))) (i : I) (n : ℕ) :
    load (atVertex X i) (visits f n) + atVertex X i (f n) =
    load (atVertex Y i) (visits f n) + atVertex X i (f 0) := by
  rw [visit_load,visit_load,← sum_range_succ]
  rw [sum_range_succ']
  simp only [atVertex,h]

omit [Fintype I] in
lemma walk_orders (h : ∀ i,Y (f i)=X (f (i+1))) (i : I) (n : ℕ) :
    load (atVertex X i) (visits f n) ≤ load (atVertex Y i) (visits f n)+1 ∧
    load (atVertex Y i) (visits f n) ≤ load (atVertex X i) (visits f n)+1 := by
  have u := walk_identity h i n
  have z (e : E) : atVertex X i e ≤ 1 := by unfold atVertex;split <;> omega
  have := z (f 0)
  have := z (f n)
  omega

theorem walk (X Y : E → I) (d : ∀ e,0 < D e) (a : ∀ e,0 < A e)
    (h : ∀ e,D e ≤ B) :
    ∃ K,∀ f : ℕ → E,(∀ i,Y (f i)=X (f (i+1))) → ∀ r n m : ℕ,0 < n → n ≤ 2^m →
      (∏ i ∈ range r,D (f i)) ∣ (∏ i ∈ range r,A (f i))*n →
      ∃ (l : List (E → ℕ)) (z : E → ℕ),l.sum+z=visits f r ∧ mass z ≤ K*(m+1) ∧
        ∀ u ∈ l,Part X Y D A K u := by
  obtain ⟨K,g⟩ := graph X Y d a h
  refine ⟨K,fun f t r n m p x u => g (visits f r) n m p x ?_
    (fun i => (walk_orders t i r).1) (fun i => (walk_orders t i r).2)⟩
  rwa [visit_product,visit_product]

#print axioms walk_identity
#print axioms walk_orders
#print axioms walk
end
end SigmaTurnstone

/-! Every retained edge belongs to a bounded part using only labels that occur on the walk. -/

namespace SigmaTurnstone
noncomputable section
open Finset
open scoped Classical
variable {I E : Type} [Fintype E] [Fintype I]
variable {v w u : E → ℕ} {Q R : I → E → ℕ} {b s : I → ℕ} {K : ℕ}
variable {D A : E → ℕ} {m n r p B : ℕ}
variable {X Y : E → I}
variable {f : ℕ → E}

omit [Fintype E] in
lemma inside {l : List (E → ℕ)} {z : E → ℕ} (h : l.sum+z=v) (a : w ∈ l) :
    w ≤ v := by
  subst v
  have g : w ≤ l.sum := by
    induction l with
    | nil => simp at a
    | cons x l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp a with rfl|r
      · exact fun e => Nat.le_add_right _ _
      exact fun e => (ih r e).trans (Nat.le_add_left _ _)
  exact fun e => (g e).trans (Nat.le_add_right _ _)

omit [Fintype E] in
lemma covered {l : List (E → ℕ)} {z : E → ℕ} {e : E}
    (h : l.sum+z=v) (a : z e < v e) : ∃ u ∈ l,0 < u e := by
  subst v
  have b : 0 < l.sum e := by
    rw [Pi.add_apply] at a
    omega
  clear a
  induction l with
  | nil => simp at b
  | cons x l ih =>
    rw [List.sum_cons,Pi.add_apply] at b
    by_cases r : 0 < x e
    · exact ⟨x,List.mem_cons_self,r⟩
    obtain ⟨u,p,h⟩ := ih (by omega)
    exact ⟨u,List.mem_cons_of_mem _ p,h⟩

omit [Fintype E] in
lemma located {l : List (E → ℕ)} {z : E → ℕ} (h : l.sum+z=visits f n)
    (a : w ∈ l) {e : E} (q : 0 < w e) : ∃ i < n,f i=e :=
  visit_witness (q.trans_le (inside h a e))

#print axioms inside
#print axioms covered
#print axioms located
end
end SigmaTurnstone
